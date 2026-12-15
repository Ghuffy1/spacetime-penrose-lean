import JSPPenrose.PrincipalDriftPairing

/-! Uniform bounds and a modulus of variation for scalar evaluations on unit vectors. -/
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

theorem pair_inner_abs (data : SmoothInitialData M) (x : M) (p v : SpatialTangent x) :
    |data.metric.inner x p v| ≤ data.tangentNorm x p * data.tangentNorm x v := by
  let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
  rw [data.tangentNorm_eq_bundle_norm,data.tangentNorm_eq_bundle_norm]
  exact abs_real_inner_le_norm p v

theorem pair_norm_sub (data : SmoothInitialData M) (x : M) (p v : SpatialTangent x) :
    |data.tangentNorm x p - data.tangentNorm x v| ≤ data.tangentNorm x (p - v) := by
  let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
  rw [data.tangentNorm_eq_bundle_norm,data.tangentNorm_eq_bundle_norm,data.tangentNorm_eq_bundle_norm]
  exact abs_norm_sub_norm_le _ _

theorem pairing_state_bound (data : SmoothInitialData M) (x : M)
    (B L T : ℝ) (hb : 0 ≤ B) (hl : 0 ≤ L) (ht : 0 ≤ T)
    (tensor : ∀ p q : SpatialTangent x, |data.secondFundamentalForm x p q| ≤
      T * data.tangentNorm x p * data.tangentNorm x q)
    (s z : ℝ) (p v w : SpatialTangent x)
    (hs : s ∈ Icc (0:ℝ) 4) (hz : |z| ≤ B) (hp : data.tangentNorm x p ≤ L)
    (hv : data.tangentNorm x v ≤ 1) (hw : data.tangentNorm x w ≤ 1) :
    ‖pairingState data x s z p v w‖ ≤ 4 + B + L + T*L + T*L*L := by
  have ineq (a b : SpatialTangent x) {r : ℝ}
      (ha : data.tangentNorm x a ≤ r) (hb : data.tangentNorm x b ≤ 1) :
      |data.metric.inner x a b| ≤ r :=
    (pair_inner_abs data x a b).trans ((mul_le_of_le_one_right (data.tangentNorm_nonneg _ _) hb).trans ha)
  have kv := (tensor p v).trans
    ((mul_le_of_le_one_right (mul_nonneg ht (data.tangentNorm_nonneg _ _)) hv).trans
      (mul_le_mul_of_nonneg_left hp ht))
  have kp := (tensor p p).trans (mul_le_mul (mul_le_mul_of_nonneg_left hp ht) hp
    (data.tangentNorm_nonneg _ _) (mul_nonneg ht hl))
  simp only [pairingState,Prod.norm_def,max_le_iff,Real.norm_eq_abs,
    abs_of_nonneg (data.tangentNorm_nonneg x p),abs_of_nonneg hs.1]
  have h1 := mul_nonneg ht hl
  have h2 := mul_nonneg h1 hl
  refine ⟨⟨⟨hz.trans ?_,hp.trans ?_⟩,⟨hs.2.trans ?_,(ineq v w hv hw).trans ?_⟩⟩,
    ⟨⟨(ineq p v hp hv).trans ?_,(ineq p w hp hw).trans ?_⟩,⟨kv.trans ?_,kp.trans ?_⟩⟩⟩ <;>
    linarith only [h1,h2,hl,hb]

theorem pairing_state_distance (data : SmoothInitialData M) (x : M)
    (L T δ : ℝ) (hl : 0 ≤ L) (ht : 0 ≤ T) (hd : 0 ≤ δ)
    (tensor : ∀ p q : SpatialTangent x, |data.secondFundamentalForm x p q| ≤
      T * data.tangentNorm x p * data.tangentNorm x q)
    (s z t y : ℝ) (p q v w : SpatialTangent x)
    (hp : data.tangentNorm x p ≤ L) (hq : data.tangentNorm x q ≤ L)
    (hv : data.tangentNorm x v ≤ 1) (hw : data.tangentNorm x w ≤ 1)
    (hs : |s-t| ≤ δ) (hz : |z-y| ≤ δ) (hg : data.tangentNorm x (p-q) ≤ δ) :
    dist (pairingState data x s z p v w) (pairingState data x t y q v w) ≤
      (1+T+2*T*L)*δ := by
  have d (a : SpatialTangent x) (ha : data.tangentNorm x a ≤ 1) :
      |data.metric.inner x p a - data.metric.inner x q a| ≤ δ := by
    rw [← sub_apply,← map_sub]
    exact (pair_inner_abs data x _ _).trans
      ((mul_le_of_le_one_right (data.tangentNorm_nonneg _ _) ha).trans hg)
  let K := data.secondFundamentalForm x
  have kv : |K p v - K q v| ≤ T*δ := by
    rw [← sub_apply,← map_sub]
    exact (tensor _ _).trans ((mul_le_of_le_one_right
      (mul_nonneg ht (data.tangentNorm_nonneg _ _)) hv).trans (mul_le_mul_of_nonneg_left hg ht))
  have kp : |K p p - K q q| ≤ 2*T*L*δ := by
    apply (abs_sub_le _ (K q p) _).trans
    rw [← sub_apply,← map_sub,← map_sub]
    have h1 := (tensor (p-q) p).trans (mul_le_mul (mul_le_mul_of_nonneg_left hg ht) hp
      (data.tangentNorm_nonneg _ _) (mul_nonneg ht hd))
    have h2 := (tensor q (p-q)).trans (mul_le_mul (mul_le_mul_of_nonneg_left hq ht) hg
      (data.tangentNorm_nonneg _ _) (mul_nonneg ht hl))
    exact (add_le_add h1 h2).trans_eq (by ring)
  simp only [pairingState,Prod.dist_eq,max_le_iff,dist_self,Real.dist_eq]
  have h1 := mul_nonneg ht hd
  have h2 : 0 ≤ 2*T*L*δ := by positivity
  refine ⟨⟨⟨hz.trans ?_,((pair_norm_sub data x p q).trans hg).trans ?_⟩,⟨hs.trans ?_,?_⟩⟩,
    ⟨⟨(d v hv).trans ?_,(d w hw).trans ?_⟩,⟨kv.trans ?_,kp.trans ?_⟩⟩⟩ <;>
    linarith only [hd,h1,h2]

end JSPPenrose.IntrinsicFixedProfileSecondMap
