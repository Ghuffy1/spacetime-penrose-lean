import JSPPenrose.ExhaustionSecondHolder
import JSPPenrose.HigherLinearGain

/-! Finite-order control of the covariant Hessian, geometric source and coefficients of the second equation. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open MeasureTheory Metric Filter Set
open EllipticPdes.Sobolev EllipticPdes.Regularity JSPPenrose.NonlinearEvans
open scoped Topology ContDiff RealInnerProductSpace ENNReal NNReal Matrix.Norms.Elementwise

open Bundle Manifold CoupledWarp ProfileHomotopy SmoothCoordinateChart
open scoped Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M}

open OuterAtlas ManifoldMixedGraph FixedAxisFreezing ChartComparison
variable [T2Space M]
variable (P : ExhaustionData data)

open CompactFlatHessian IntrinsicFixedProfileSecondMap PreparedHolderProblem


variable {n : ℕ}
omit [T2Space M] in
theorem second_fields_higher (c : SmoothCoordinateChart M) (f z : SpatialPoint → ℝ)
    (h0 : (0 : SpatialPoint) ∈ c.chart.target)
    (hf : HigherHolder n (fderiv ℝ f)) (hz : HigherHolder n z) :
    HigherHolder n (P.secondMatrix c f z) ∧ HigherHolder n (P.secondDrift c f z) := by
  have arg : HigherHolder n (fieldFluxState f z) :=
    (HigherHolder.smooth n (u:=fun x => x) contDiffAt_id).pair (hz.pair hf)
  have reg : HigherHolder n (P.secondState c f z) := arg.comp
    (second_flux_state_contDiffAt c data P.n P.positive (fieldFluxState f z 0) h0)
  have cm : ContDiff ℝ (⊤:ℕ∞) (fun u : CovariantTensor × CartesianPoint => Elliptic.matrixCLM u.1) :=
    RegularizedNorm.matrixOperatorMap.contDiff.comp contDiff_fst
  have cb : ContDiff ℝ (⊤:ℕ∞) (fun u : CovariantTensor × CartesianPoint =>
      (WithLp.toLp 2 u.2 : SpatialPoint)) := PiLp.contDiff_toLp.comp contDiff_snd
  exact ⟨reg.comp cm.contDiffAt,reg.comp cb.contDiffAt⟩

theorem higherHolder_tensor {g : SpatialPoint → CovariantTensor}
    (h : ∀ i j, HigherHolder n (fun x => g x i j)) : HigherHolder n g := by
  exact higherHolder_pi (f:=fun x i j => g x i j) fun i => higherHolder_pi (h i)

omit [T2Space M] in
theorem higherHolder_covariant (c : SmoothCoordinateChart M) (h0 : (0:SpatialPoint) ∈ c.chart.target)
    {f : SpatialPoint → ℝ} (hf : HigherHolder (n+2) f) :
    HigherHolder n (coordinateHessian (c.metricInCoordinates data) f) := by
  have co (j k l : SpatialIndex) :
      HigherHolder n (fun x => coordinateChristoffel (c.metricInCoordinates data) x j k l) :=
    HigherHolder.smooth _ (contDiffAt_coordinateChristoffel (c.metricInCoordinates_contDiffAt data h0)
      (c.metricInCoordinates_posDef data h0).det_pos.ne' j k l)
  apply higherHolder_tensor
  intro k l
  have w : HigherHolder n (fun x j =>
      coordinateChristoffel (c.metricInCoordinates data) x j k l * partialDerivative j f x) := by
    apply higherHolder_pi
    intro j
    exact ((co j k l).pair (hf.lower.partial j)).comp (g:=fun t : ℝ × ℝ => t.1*t.2)
      (contDiffAt_fst.mul contDiffAt_snd)
  exact (((hf.partial l).partial k).pair w).comp (g:=fun t : ℝ × CartesianPoint =>
    t.1 - ∑ j, t.2 j) (by fun_prop)

variable {P}

theorem LocalLimit.bulk_higher (G : P.LocalLimit) (c : SmoothCoordinateChart M)
    (hp : ContDiff ℝ (⊤:ℕ∞) P.penalty) (h0 : (0:SpatialPoint) ∈ c.chart.target)
    (hf : HigherHolder (n+2) (G.F ∘ c.chart.symm))
    (hz : HigherHolder (n+1) (G.Z ∘ c.chart.symm)) :
    HigherHolder n (P.chartBulk c G.F G.Z) := by
  let jet := chartFirstJet c data G.F G.Z
  have hj : HigherHolder n jet := hz.lower.pair
    ((higherHolder_pi (f:=fun x k => partialDerivative k (G.Z ∘ c.chart.symm) x)
      (fun i => hz.partial i)).pair
    ((higherHolder_pi (f:=fun x k => partialDerivative k (G.F ∘ c.chart.symm) x)
      (fun i => hf.lower.partial i)).pair (higherHolder_covariant (data:=data) c h0 hf)))
  have arg := (HigherHolder.smooth n (u:=fun x => x) contDiffAt_id).pair hj
  apply (arg.comp (P.jetLoad_smooth c hp (0,jet 0) h0)).congr
  have b := (P.chartBulk_eq c (Subset.rfl : c.chart.target ⊆ c.chart.target)
    G.F G.Z (fun _ _ => G.first_equation.1 _) (fun _ _ => G.regular.2 _)).2
  filter_upwards [c.chart.open_target.mem_nhds h0] with x hx
  exact (b x hx).trans (P.weighted_eq_jetSource c hx G.F G.Z (G.first_equation.1 _) (G.regular.2 _))

end JSPPenrose.FixedProfileJet.ExhaustionData
