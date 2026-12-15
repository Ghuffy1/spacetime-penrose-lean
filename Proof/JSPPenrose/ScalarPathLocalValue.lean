import JSPPenrose.PreparedHolderSpace
import JSPPenrose.PreparedHolderPrescriptionContinuity
import JSPPenrose.PreparedHolderIntrinsicGradient

/-! The critical scalar solve is made with the actual Dirichlet input.
The estimates here are expressed in its intrinsic C¹ norm. -/
noncomputable section
namespace JSPPenrose.FixedProfileJet.PreparedHolderProblem
open Bundle Manifold Set OuterAtlas
open scoped Topology Manifold ContDiff
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M}

open ProfileHomotopy ChartComparison Metric
variable (A : PreparedHolderProblem data) [ConnectedSpace M]

theorem scalar_gradient_at_parameter (s : ℝ) (B : ℝ) (hB : 0 ≤ B) :
    ∃ L ≥ (0:ℝ), ∀ Z : A.Input, ‖Z‖ ≤ B →
      ∀ p ∈ A.cut, data.tangentNorm p ((A.scalar s Z).grad p) ≤ L := by
  obtain ⟨L,hL,est⟩ := prepared_holder_first_intrinsic_uniform_gradient data (dataAt data s)
    A.c A.b A.r₁ A.r₂ A.rate A.geom A.R A.T A.hR A.hT A.largeR A.largeT A.n A.τ B B
    A.hn A.hτ hB hB
  refine ⟨L,hL,?_⟩
  intro Z hz
  have bd := (Z.val.norm_le_iff hB).mp hz
  have sol := A.solve_spec s (A.decode Z)
  exact est Z.val.val Z.val.regular Z.property (fun p hp => (bd p hp).1)
    (fun p hp => (bd p hp).2) (A.scalar s Z).val sol.continuous sol.off sol.classicalFirst

theorem scalar_value_at_parameter (s : ℝ) (Z : A.Input) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ > (0:ℝ), ∀ Y : A.Input, dist Y Z < δ →
      ∀ q, |(A.scalar s Y).val q - (A.scalar s Z).val q| < ε := by
  let P := {f : M → ℝ // ContMDiffOn (𝓡∂ 3) 𝓘(ℝ,ℝ) 1 f A.cut ∧ CutChartGradientHolder A.cut f}
  let raw (Y : A.Input) : P := ⟨Y.val.val,Y.val.regular,Y.property⟩
  obtain ⟨Φ,solve,cont⟩ := prepared_holder_prescription_continuity data (dataAt data s)
    A.c A.b A.r₁ A.r₂ A.rate A.geom A.R A.T A.hR A.hT A.largeR A.largeT A.n A.τ A.hn A.hτ
  have same (Y : A.Input) : (A.scalar s Y).val = Φ (raw Y) := by
    have sol := A.solve_spec s (A.decode Y)
    exact (solve (raw Y)).2.2.2.2 _ sol.continuous sol.off sol.classicalFirst
  let B := ‖Z‖+1
  have hB : 0 ≤ B := by unfold B; positivity
  have bd := (Z.val.norm_le_iff hB).mp (le_of_lt (lt_add_one ‖Z‖))
  obtain ⟨δ,hδ,modulus⟩ := cont B B hB (raw Z) (fun p hp => (bd p hp).1)
    (fun p hp => (bd p hp).2) ε hε
  refine ⟨min δ 1,lt_min hδ zero_lt_one,?_⟩
  intro Y near
  rw [same Y,same Z]
  have size : ‖Y‖ ≤ B := by
    have h : ‖Y-Z‖ ≤ 1 := by
      rw [← dist_eq_norm]
      exact near.le.trans (min_le_right _ _)
    have u := (abs_le.mp ((abs_norm_sub_norm_le Y Z).trans h)).2
    unfold B
    linarith
  have by' := (Y.val.norm_le_iff hB).mp size
  exact modulus (raw Y) (fun p hp => (by' p hp).1) (fun p hp => (by' p hp).2)
    (fun p hp => lt_of_le_of_lt (Y.val.dist_bound Z.val hp).1 (show dist Y Z < δ from
      near.trans_le (min_le_left _ _)))

end JSPPenrose.FixedProfileJet.PreparedHolderProblem
