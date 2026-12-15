import JSPPenrose.RiemannianMapLipschitz
import JSPPenrose.PhysicalDistanceArea

/-! A uniform intrinsic gradient bound on a compact exhaustion gives completeness for the length distance. -/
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


theorem complete_of_cutoffs {X : Type*} [EMetricSpace X]
    {K : ℝ≥0} (hK : 0 < K) (h : ∀ x : X, ∃ f : X → ℝ, LipschitzWith K f ∧
      f x = 1 ∧ HasCompactSupport f) : CompleteSpace X := by
  constructor
  intro F hf
  have h0 : (K:ℝ≥0∞) ≠ 0 := by exact_mod_cast hK.ne'
  obtain ⟨S,hS,diam⟩ := (EMetric.cauchy_iff.mp hf).2 (K:ℝ≥0∞)⁻¹
    (ENNReal.inv_pos.mpr ENNReal.coe_ne_top)
  have : F.NeBot := hf.1
  obtain ⟨x,hx⟩ := Filter.nonempty_of_mem (f:=F) (by exact hS)
  obtain ⟨f,hl,hx1,hc⟩ := h x
  have hs : S ⊆ tsupport f := by
    intro y hy
    apply subset_tsupport
    intro he
    have ha := hl x y
    rw [hx1,he,edist_zero_right,eNorm_one] at ha
    have hb := mul_le_mul_right ha (K:ℝ≥0∞)⁻¹
    rw [mul_one,← mul_assoc,ENNReal.inv_mul_cancel h0 ENNReal.coe_ne_top,one_mul] at hb
    exact (diam x hx y hy).not_ge hb
  obtain ⟨y,_,hy⟩ := hc.isComplete F hf (le_principal_iff.mpr (mem_of_superset hS hs))
  exact ⟨y,hy⟩

theorem complete_of_slopes (D : SmoothInitialData M) {K : ℝ≥0} (hK : 0 < K)
    (h : ∀ x : M, ∃ f : M → ℝ, ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ f ∧
      (∀ p, D.tangentNorm p (D.gradient f p) ≤ (K:ℝ)) ∧
      f x = 1 ∧ HasCompactSupport f) : D.IsComplete := by
  let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨D.metric.toRiemannianMetric⟩
  let : EMetricSpace M := D.metricEMetricSpace
  let : IsRiemannianManifold (𝓡∂ 3) M := ⟨fun _ _ => rfl⟩
  apply complete_of_cutoffs hK
  intro x
  obtain ⟨f,hf,hs,hx,hc⟩ := h x
  refine ⟨f,RiemannianVolume.lipschitzWith_of_differential_bound
    (hf.of_le (by simp)) hK ?_,hx,hc⟩
  intro p
  rw [← ofReal_norm,← ENNReal.ofReal_coe_nnreal]
  apply ENNReal.ofReal_le_ofReal
  have h1 := hs p
  rw [D.tangentNorm_eq_bundle_norm] at h1
  unfold SmoothInitialData.gradient at h1
  rw [LinearIsometryEquiv.norm_map] at h1
  apply ContinuousLinearMap.opNorm_le_bound _ K.coe_nonneg
  intro v
  rw [norm_tangentSpace_vectorSpace]
  exact ((mvfderiv (I:=𝓡∂ 3) f p).le_opNorm v).trans (mul_le_mul_of_nonneg_right h1 (norm_nonneg v))

end JSPPenrose.FixedProfileJet.ExhaustionData
