import JSPPenrose.DriftStateIdentification

/-! The divergence of the drift is bounded by the derivative of the conformal flux state. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
namespace JSPPenrose.FixedProfileJet.PreparedHolderProblem
open Bundle Set Filter MeasureTheory Manifold Metric OuterAtlas ManifoldMixedGraph IntrinsicH1
open ChartComparison ProfileHomotopy EllipticPdes.Sobolev
open scoped Topology Manifold ContDiff RealInnerProductSpace NNReal ENNReal
variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M}
local instance DriftDerivativeEstimateMeas : MeasurableSpace M := borel M
local instance DriftDerivativeEstimateBorel : BorelSpace M := ⟨rfl⟩
variable (A : PreparedHolderProblem data)

open NonlinearEvans
open scoped Matrix.Norms.Elementwise

theorem divergence_of_state_bound (P : SpatialPoint → CovariantTensor × CartesianPoint)
    (g : SpatialPoint → SpatialPoint) (b : ℝ) (hb : |b| ≤ 1) (y : SpatialPoint)
    (hp : DifferentiableAt ℝ P y)
    (eq : ∀ᶠ x in 𝓝 y, ∀ k : SpatialIndex, g x k = b * (P x).2 k) :
    |interiorDriftDivergence g y| ≤ 3 * ‖fderiv ℝ P y‖ := by
  let L := fderiv ℝ P y
  have row (k : SpatialIndex) : |partialD k (fun x => g x k) y| ≤ ‖L‖ := by
    let d := EuclideanSpace.single k (1:ℝ)
    have e : (fun x => g x k) =ᶠ[𝓝 y] (fun x => b * (P x).2 k) := eq.mono fun x hx => hx k
    have h := (((ContinuousLinearMap.proj k : CartesianPoint →L[ℝ] ℝ).hasFDerivAt.comp y
      hp.hasFDerivAt.snd).const_mul b).fderiv
    have hd : partialD k (fun x => g x k) y = b * (L d).2 k := by
      rw [partialD,e.fderiv_eq]
      exact congrArg (fun T : SpatialPoint →L[ℝ] ℝ => T d) h
    have hnorm : ‖L d‖ ≤ ‖L‖ := by simpa [d] using L.le_opNorm d
    have bn : |(L d).2 k| ≤ ‖L‖ :=
      (norm_le_pi_norm (L d).2 k).trans ((le_max_right _ _).trans hnorm)
    rw [hd,abs_mul]
    exact (mul_le_mul hb bn (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (fun k _ => row k)).trans_eq
    (by simp [L, SpatialIndex]))

omit [T2Space M] in
theorem response_state_regular (e : SmoothCoordinateChart M) (s : ℝ) (f z : SpatialPoint → ℝ)
    {y : SpatialPoint} (hy : y ∈ e.chart.target) (hf : ContDiffAt ℝ 2 f y)
    (hz : ContDiffAt ℝ 1 z y) :
    ContDiffAt ℝ 1 (secondFluxStateMaps e (dataAt data s) A.n A.positive ∘ fieldFluxState f z) y := by
  have h := second_flux_state_smooth e (dataAt data s) A.n A.positive (fieldFluxState f z y) hy
  exact h.comp y (contDiffAt_id.prodMk (hz.prodMk (hf.fderiv_right (m := 1) (by norm_num))))

variable [ConnectedSpace M]

theorem response_drift_state_eventually (e : SmoothCoordinateChart M) (s : ℝ) (Z : A.Input)
    {x : SpatialPoint} (hx : x ∈ e.chart.target) (hi : e.chart.symm x ∈ interior A.cut) :
    ∀ᶠ y in 𝓝 x, ∀ k : SpatialIndex, e.weightedDrift data (A.responseDrift s Z) y k =
      max (1-s) 0 * (secondFluxStateMaps e (dataAt data s) A.n A.positive
        (fieldFluxState ((A.scalar s Z).val ∘ e.chart.symm) (Z.val.val ∘ e.chart.symm) y)).2 k := by
  have ht := e.chart.open_target.mem_nhds hx
  have hc := e.chart.continuousOn_symm.continuousAt ht
  filter_upwards [ht,hc.preimage_mem_nhds (isOpen_interior.mem_nhds hi)] with y hy hcut
  exact A.response_drift_as_state e s Z hy hcut

theorem response_drift_regular (e : SmoothCoordinateChart M) (s : ℝ) (Z : A.Input)
    {x : SpatialPoint} (hx : x ∈ e.chart.target) (hi : e.chart.symm x ∈ interior A.cut) :
    ContDiffAt ℝ 1 (e.weightedDrift data (A.responseDrift s Z)) x := by
  have hn := mem_interior_iff_mem_nhds.mp hi
  have hf := e.scalar_contDiffAt_of_contMDiffAt_two _ hx
    ((A.solve_spec s (A.decode Z)).regular.contMDiffAt hn)
  have hz := e.scalar_contDiffAt_of_contMDiffAt_one _ hx (Z.val.regular.contMDiffAt hn)
  have hp := A.response_state_regular e s _ _ hx hf hz
  have ev := A.response_drift_state_eventually e s Z hx hi
  apply (contDiffAt_piLp 2).mpr
  intro k
  exact (contDiffAt_const.mul ((contDiffAt_pi.mp hp.snd) k)).congr_of_eventuallyEq
    (ev.mono fun _ h => h k)

end JSPPenrose.FixedProfileJet.PreparedHolderProblem
