import JSPPenrose.PreparedHolderSpace
import JSPPenrose.CapillaryTensorFactor

/-! Dependence of the true scalar solve on the tensor coefficient, with
a Lipschitz constant independent of the input field. -/
noncomputable section
namespace JSPPenrose.FixedProfileJet.PreparedHolderProblem
open Bundle Manifold Set OuterAtlas
open scoped Topology Manifold ContDiff
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M}

open ProfileHomotopy CapillaryTrace
variable (A : PreparedHolderProblem data) [ConnectedSpace M]

theorem scalar_change_uniform :
    ∃ L > (0:ℝ), ∀ s t : ℝ, ∀ Z : A.Input, ∀ p,
      |(A.scalar s Z).val p - (A.scalar t Z).val p| ≤ |tensorFactor s - tensorFactor t| * L := by
  obtain ⟨C,hC,uniform⟩ := uniform_trace_tensor_modulus data A.cut A.compact
  refine ⟨C/A.τ,div_pos hC A.hτ,?_⟩
  intro s t Z
  let F (a : ℝ) := (A.scalar a Z).val
  let bound := |tensorFactor s - tensorFactor t| * (C/A.τ)
  have nonneg : 0 ≤ bound := mul_nonneg (abs_nonneg _) (div_pos hC A.hτ).le
  have sol (a : ℝ) : A.Response a Z.val.val (F a) (A.update a (A.decode Z)) :=
    A.solve_spec a (A.decode Z)
  have regular (a : ℝ) (p : M) (hp : p ∈ interior A.cut ∩ (𝓡∂ 3).interior M) :
      ContMDiffAt (𝓡∂ 3) 𝓘(ℝ,ℝ) 2 (F a) p :=
    ((sol a).regular p (interior_subset hp.1)).contMDiffAt (mem_interior_iff_mem_nhds.mp hp.1)
  have eq (a : ℝ) (p : M) (hp : p ∈ interior A.cut ∩ (𝓡∂ 3).interior M) :
      CapillaryTrace.traceValue (dataAt data a) Z.val.val (F a) A.n A.positive p = A.τ * F a p := by
    simpa only [zero_mul,add_zero] using ChartComparison.classical_capillary_intrinsic_equation
      (dataAt data a) A.positive (sol a).classicalFirst hp.1 (A.geom.interior p) (regular a p hp)
  have bd (p : M) (hp : p ∈ A.cut) (side : p ∉ interior A.cut ∨ (𝓡∂ 3).IsBoundaryPoint p) :
      |F s p - F t p| ≤ bound := by
    have outside := side.resolve_right
      (((𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint p).mp (A.geom.interior p))
    simpa only [(sol s).off p outside,(sol t).off p outside,sub_self,abs_zero] using nonneg
  have comp := profile_residual_stability_on_compact_domain (dataAt data t) A.cut A.compact
    (F s) (F t) Z.val.val A.n A.positive 0 A.τ le_rfl A.hτ bound nonneg
    (sol s).continuous.continuousOn (sol t).continuous.continuousOn (regular s) (regular t) bd
    (fun p hp => by
      rw [zero_mul,add_zero,← eq s p hp,abs_sub_comm]
      have same : |tensorFactor s - tensorFactor t| * C = A.τ * bound := by
        unfold bound
        field_simp [A.hτ.ne']
      exact (uniform Z.val.val (F s) A.n A.positive s t p (interior_subset hp.1)).trans_eq same)
    (fun p hp => by rw [zero_mul,add_zero,eq t p hp])
  intro p
  change |F s p - F t p| ≤ bound
  by_cases hp : p ∈ A.cut
  · exact comp p hp
  · have out := fun h : p ∈ interior A.cut => hp (interior_subset h)
    simpa only [(sol s).off p out,(sol t).off p out,sub_self,abs_zero] using nonneg

theorem scalar_value_uniform :
    ∃ L > (0:ℝ), ∀ s : ℝ, ∀ Z : A.Input, ∀ p, |(A.scalar s Z).val p| ≤ L := by
  obtain ⟨L,hL,estimate⟩ := A.scalar_change_uniform
  refine ⟨L,hL,?_⟩
  intro s Z p
  have zero : (A.scalar 4 Z).val p = 0 :=
    congrFun (A.first_of_tensor_zero 4 tensorFactor_four (A.decode Z)) p
  have bd := estimate s 4 Z p
  rw [zero,sub_zero,tensorFactor_four,sub_zero,abs_of_nonneg (tensorFactor_nonneg _)] at bd
  exact bd.trans (mul_le_of_le_one_left hL.le (tensorFactor_le_one s))

end JSPPenrose.FixedProfileJet.PreparedHolderProblem
