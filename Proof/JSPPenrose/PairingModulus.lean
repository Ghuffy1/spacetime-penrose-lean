import JSPPenrose.PairingStateBounds

/-! A common modulus for the weighted principal form and drift on unit tangent vectors. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.IntrinsicFixedProfileSecondMap
open MeasureTheory Metric Filter Set
open EllipticPdes.Sobolev EllipticPdes.Regularity JSPPenrose.NonlinearEvans
open scoped Topology ContDiff RealInnerProductSpace ENNReal NNReal Matrix.Norms.Elementwise

open Bundle Manifold CoupledWarp ProfileHomotopy
open scoped Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

theorem pairing_modulus (n : ℝ) (hn : 0 < n) (B L T : ℝ) (hb : 0 ≤ B)
    (hl : 0 ≤ L) (ht : 0 ≤ T) (ε : ℝ) (he : 0 < ε) :
    ∃ δ > (0:ℝ), ∀ (data : SmoothInitialData M) (x : M),
      (∀ p q : SpatialTangent x, |data.secondFundamentalForm x p q| ≤
        T * data.tangentNorm x p * data.tangentNorm x q) →
      ∀ s ∈ Icc (0:ℝ) 4, ∀ t ∈ Icc (0:ℝ) 4, ∀ z y : ℝ, ∀ p q v w : SpatialTangent x,
      |z| ≤ B → |y| ≤ B → data.tangentNorm x p ≤ L → data.tangentNorm x q ≤ L →
      data.tangentNorm x v ≤ 1 → data.tangentNorm x w ≤ 1 →
      |s-t| ≤ δ → |z-y| ≤ δ → data.tangentNorm x (p-q) ≤ δ →
      dist (pairingOutputs n hn (pairingState data x s z p v w))
        (pairingOutputs n hn (pairingState data x t y q v w)) < ε := by
  let R := 4+B+L+T*L+T*L*L
  let K := 1+T+2*T*L
  have hk : 0 < K := by unfold K; positivity
  have hu := (isCompact_closedBall (0:PairingState) R).uniformContinuousOn_of_continuous
    (pairing_outputs_continuous n hn).continuousOn
  obtain ⟨r,hr,u⟩ := Metric.uniformContinuousOn_iff.mp hu ε he
  refine ⟨r/2/K,by positivity,?_⟩
  intro data x tensor s hs t ht' z y p q v w hz hy hp hq hv hw ds dz dp
  have bound := pairing_state_bound data x B L T hb hl ht tensor
  refine u _ (mem_closedBall_zero_iff.mpr (bound s z p v w hs hz hp hv hw))
    _ (mem_closedBall_zero_iff.mpr (bound t y q v w ht' hy hq hv hw)) ?_
  apply (pairing_state_distance data x L T (r/2/K) hl ht (by positivity) tensor
    s z t y p q v w hp hq hv hw ds dz dp).trans_lt
  change K * (r/2/K) < r
  rw [mul_div_cancel₀ _ hk.ne']
  exact half_lt_self hr

open NormedSpace

theorem unit_pairing_extension (data : SmoothInitialData M) (x : M)
    (A B : SpatialTangent x →L[ℝ] SpatialTangent x →L[ℝ] ℝ) (a b ε : ℝ)
    (F G : SpatialTangent x)
    (h : ∀ v w : SpatialTangent x, data.tangentNorm x v ≤ 1 → data.tangentNorm x w ≤ 1 →
      dist (a*A v w,data.metric.inner x F v) (b*B v w,data.metric.inner x G v) < ε) :
    (∀ v w : SpatialTangent x, |a*A v w - b*B v w| ≤
      ε * data.tangentNorm x v * data.tangentNorm x w) ∧ data.tangentNorm x (F-G) ≤ ε := by
  let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
  have one (v : SpatialTangent x) : data.tangentNorm x (normalize v) ≤ 1 := by
    rw [data.tangentNorm_eq_bundle_norm]
    by_cases hv : v = 0
    · simp [hv]
    · exact (norm_normalize hv).le
  have pair (v w : SpatialTangent x) := h (normalize v) (normalize w) (one v) (one w)
  simp only [Prod.dist_eq,max_lt_iff,Real.dist_eq] at pair
  constructor
  · intro v w
    have sm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (pair v w).1.le
      (norm_nonneg v)) (norm_nonneg w)
    rw [data.tangentNorm_eq_bundle_norm,data.tangentNorm_eq_bundle_norm]
    refine le_trans (le_of_eq ?_) sm
    conv_lhs =>
      rw [← norm_smul_normalize v,← norm_smul_normalize w]
    simp only [map_smul,smul_apply,smul_eq_mul]
    rw [← abs_of_nonneg (norm_nonneg v),← abs_of_nonneg (norm_nonneg w),
      ← abs_mul,← abs_mul]
    simp only [abs_norm]
    congr 1
    ring
  · let v := F-G
    have sm := (pair v 0).2.le
    rw [← sub_apply,← map_sub] at sm
    rw [data.tangentNorm_eq_bundle_norm]
    have id : data.metric.inner x v (normalize v) = ‖v‖ := by
      change inner ℝ v (normalize v) = ‖v‖
      by_cases hv : v = 0
      · simp [hv]
      · conv_lhs => lhs; rw [← norm_smul_normalize v]
        rw [real_inner_smul_left,real_inner_self_eq_norm_sq,norm_normalize hv,one_pow,mul_one]
    exact id.ge.trans ((le_abs_self _).trans sm)

end JSPPenrose.IntrinsicFixedProfileSecondMap
