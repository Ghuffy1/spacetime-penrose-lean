import JSPPenrose.CapillaryTensorFactor
import JSPPenrose.IntrinsicCutFamilyModulus
import TensorPathTrace

/-! For the local contact estimate, put the change of the initial tensor
into a uniformly bounded load and keep a single background operator. -/
noncomputable section
namespace JSPPenrose.ChartComparison
open Set Manifold CoupledWarp ProfileHomotopy
open scoped ContDiff Manifold Topology
variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

theorem classical_homotopy_load (data : SmoothInitialData M) {D : Set M}
    (compact : IsCompact D) (physical : ∀ x : M, (𝓡∂ 3).IsInteriorPoint x)
    (B : ℝ) (hB : 0 ≤ B) :
    ∃ C ≥ (0:ℝ), ∀ (s n τ : ℝ), 0 < n → ∀ Z F : M → ℝ,
      ContMDiffOn (𝓡∂ 3) 𝓘(ℝ,ℝ) 2 F D →
      ClassicalCapillaryFirstOn (dataAt data s) D Z F n 0 τ →
      (∀ p ∈ interior D, |τ * F p| ≤ B) → ClassicalFirstOn data D Z F n 0 C := by
  obtain ⟨L,hL,modulus⟩ := CapillaryTrace.uniform_trace_tensor_modulus data D compact
  refine ⟨L+B,add_nonneg hL.le hB,?_⟩
  intro s n τ hn Z F regular pde load chart
  let base := chart.metricInCoordinates data
  let f := F ∘ chart.chart.symm
  let canonical := fun y => profileHeight n hn (Z (chart.chart.symm y),
    positiveMatrixFrame ((base y)⁻¹) (gradient f y))
  refine ⟨canonical,CapillaryTrace.traceValue data Z F n hn ∘ chart.chart.symm,?_⟩
  intro x target inside
  let p := chart.chart.symm x
  have reg : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ,ℝ) 2 F p :=
    (regular p (interior_subset inside)).contMDiffAt (mem_interior_iff_mem_nhds.mp inside)
  have eq : CapillaryTrace.traceValue (dataAt data s) Z F n hn p = τ * F p := by
    simpa only [zero_mul,add_zero] using classical_capillary_intrinsic_equation
      (dataAt data s) hn pde inside (physical p) reg
  obtain ⟨_,onChart⟩ := pde chart
  have canonicalEq := profileHeight_equation n hn
    (Z (chart.chart.symm x), positiveMatrixFrame ((base x)⁻¹) (gradient f x))
  rw [frame_coordinate_norm_sq base f (chart.metricInCoordinates_posDef data target)] at canonicalEq
  refine ⟨(onChart x target inside).1,canonicalEq,?_,?_⟩
  · have diff := modulus Z F n hn 0 s p (interior_subset inside)
    rw [FixedAxisFreezing.tensor_path_zero,eq] at diff
    have fac : |tensorFactor 0 - tensorFactor s| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith [tensorFactor_nonneg 0,tensorFactor_nonneg s,
        tensorFactor_le_one 0,tensorFactor_le_one s]
    change |CapillaryTrace.traceValue data Z F n hn p| ≤ L+B
    have tri := abs_sub_le (CapillaryTrace.traceValue data Z F n hn p) (τ * F p) 0
    rw [sub_zero,sub_zero] at tri
    exact tri.trans
      (add_le_add (diff.trans (mul_le_of_le_one_left hL.le fac)) (load p inside))
  · rw [zero_mul,add_zero,Function.comp_apply,
      chart.capillary_trace_eq_chart data Z F n hn target reg]

end JSPPenrose.ChartComparison
