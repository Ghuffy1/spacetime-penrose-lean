import JSPPenrose.PhysicalCutFirstC3

/-! The divergence and expanded nondivergence equations at every interior point of the moving finite cuts. -/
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

variable {P}

theorem Solution.classical_second (G : P.Solution) (hp : ContDiff ℝ (⊤:ℕ∞) P.penalty)
    (c : SmoothCoordinateChart M) {y : SpatialPoint} (hy : y ∈ c.chart.target)
    (hi : c.chart.symm y ∈ interior (P.cut G.r)) :
    spatialDivergence (fun x k => P.chartFlux c G.F G.Z k x) y = P.chartBulk c G.F G.Z y := by
  let f := G.F ∘ c.chart.symm
  let z := G.Z ∘ c.chart.symm
  obtain ⟨U,sub,hu,mem⟩ := _root_.mem_nhds_iff.mp (G.chart_neighborhood c hy hi)
  have target : U ⊆ c.chart.target := fun _ hx => (sub hx).1
  have inside : MapsTo c.chart.symm U (interior (P.cut G.r)) := fun _ hx => (sub hx).2
  have hf (x) (hx : x ∈ U) := c.scalar_contDiffAt_of_contMDiffAt_two G.F (target hx) (G.first_two (inside hx))
  have hz (x) (hx : x ∈ U) := c.scalar_contDiffAt_of_contMDiffAt_two G.Z (target hx) (G.second_C2 hp _ (inside hx))
  have hQ : ContDiffOn ℝ 1 (fun x k => P.chartFlux c G.F G.Z k x) U := by
    let D := P.secondState c f z
    let q : SpatialPoint → CartesianPoint :=
      fun x k => (∑ i, (D x).1 i k * partialDerivative i z x) + (D x).2 k
    have reg : ContDiffOn ℝ 1 q U := by
      intro x hx
      have d : ContDiffAt ℝ 1 D x :=
        (second_flux_state_smooth c data P.n P.positive (fieldFluxState f z x) (target hx)).comp x
          (contDiffAt_id.prodMk (((hz _ hx).of_le (by norm_num)).prodMk
            ((hf _ hx).fderiv_right (m:=1) (by norm_num))))
      apply ContDiffAt.contDiffWithinAt
      apply contDiffAt_pi.mpr
      intro k
      exact (ContDiffAt.sum (fun i _ => (contDiffAt_pi.mp (contDiffAt_pi.mp d.fst i) k).mul
        (((hz _ hx).fderiv_right (m:=1) (by norm_num)).clm_apply contDiffAt_const))).add
          (contDiffAt_pi.mp d.snd k)
    apply reg.congr
    intro x hx
    funext k
    rw [P.chartFlux_eq c _ _ k (target hx)]
    simp only [testFluxState,sub_zero,max_eq_left zero_le_one,one_mul]
    rfl
  have hS := (P.chartBulk_eq c target G.F G.Z
    (fun _ hx => G.first_two (inside hx)) (fun _ hx => G.second_one (inside hx))).1
  exact divergence_from_scalar_tests hu _ _ hQ hS
    (G.equations.interior_equation c (fun p _ => P.geom.interior p) U hu target
      (fun _ hx => ⟨inside hx,P.geom.interior _⟩)) y mem

theorem Solution.expanded_second (G : P.Solution) (hp : ContDiff ℝ (⊤:ℕ∞) P.penalty)
    (c : SmoothCoordinateChart M) {y : SpatialPoint} (hy : y ∈ c.chart.target)
    (hi : c.chart.symm y ∈ interior (P.cut G.r)) :
    let f := G.F ∘ c.chart.symm
    let z := G.Z ∘ c.chart.symm
    let D := P.secondState c f z
    let A : TensorField := fun x i k => chartHeightAxial c data P.n P.positive z f x i k
    (4 * chartFluxWeight c data P.n P.positive z f y) * principalValue A z y =
      (∑ k, ((∑ i, partialDerivative k (fun x => (D x).1 i k) y * partialDerivative i z y) +
        partialDerivative k (fun x => (D x).2 k) y)) - P.chartBulk c G.F G.Z y := by
  intro f z D A
  obtain ⟨U,sub,hu,mem⟩ := _root_.mem_nhds_iff.mp (G.chart_neighborhood c hy hi)
  have target : U ⊆ c.chart.target := fun _ hx => (sub hx).1
  have inside : MapsTo c.chart.symm U (interior (P.cut G.r)) := fun _ hx => (sub hx).2
  obtain ⟨a,b,e,_⟩ := P.weights
  have hit := c.chart.continuousOn_symm.mono target
  have h := original_classical_second_equation c data P.n 0 P.δ P.τ P.ε P.size P.positive
    hu target f z
    (fun _ hx => (c.scalar_contDiffAt_of_contMDiffAt_two G.F (target hx) (G.first_two (inside hx))).contDiffWithinAt)
    (fun _ hx => (c.scalar_contDiffAt_of_contMDiffAt_two G.Z (target hx) (G.second_C2 hp _ (inside hx))).contDiffWithinAt)
    _ _ _ P.penalty (a.comp_continuousOn hit) (b.comp_continuousOn hit) (e.comp_continuousOn hit) P.pen
    (G.equations.interior_equation c (fun p _ => P.geom.interior p) _ hu target
      (fun _ hx => ⟨inside hx,P.geom.interior _⟩)) y mem
  simpa only [sub_zero,max_eq_left zero_le_one,one_mul] using! h

end JSPPenrose.FixedProfileJet.ExhaustionData
