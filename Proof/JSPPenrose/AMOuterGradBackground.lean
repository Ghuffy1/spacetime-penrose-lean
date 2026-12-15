import JSPPenrose.AMOuterGradTrace

/-! Uniform background estimates on compact sets, with a prescribed cutoff. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 120000
namespace JSPPenrose.AMOuter.Gradient
open Bundle Filter Manifold Set
open scoped ContDiff Manifold Topology RealInnerProductSpace

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

variable {D : SmoothInitialData M} {u f g χ : M → ℝ} {p : M} {ν m : ℝ}
    {c : SmoothCoordinateChart M}
open SmoothInitialData

structure Bounds (D : SmoothInitialData M) (χ : M → ℝ) (C : ℝ) (p : M) : Prop where
  one : 1 ≤ C
  trace : |D.intrinsicTrace D.secondFundamentalForm p| ≤ C
  form : ∀ v w : SpatialTangent p,
    |D.secondFundamentalForm p v w| ≤ C * D.tangentNorm p v * D.tangentNorm p w
  ric : ∀ v : SpatialTangent p, -C * D.tangentNorm p v ^ 2 ≤ D.ricciValue p v v
  dtrace : ∀ v : SpatialTangent p,
    |mvfderiv (I := 𝓡∂ 3) (D.intrinsicTrace D.secondFundamentalForm) p v| ≤ C * D.tangentNorm p v
  dform : ∀ v : SpatialTangent p,
    |D.secondFundamentalDerivative p v v v| ≤ C * D.tangentNorm p v ^ 3
  grad : D.tangentNorm p (D.gradient χ p) ≤ C
  lap : |D.laplacian χ p| ≤ C
  hess : ∀ v : SpatialTangent p, |D.hessianTensor χ p v v| ≤ C * D.tangentNorm p v ^ 2

theorem Bounds.pos {C : ℝ} (h : Bounds D χ C p) : 0 < C := lt_of_lt_of_le one_pos h.one

theorem compact_bounds (D : SmoothInitialData M) {s : Set M} (hs : IsCompact s)
    (hχ : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ χ) (N : ℝ) :
    ∃ C : ℝ, N ≤ C ∧ 1 ≤ C ∧ ∀ p ∈ s, Bounds D χ C p := by
  obtain ⟨r, hr, d, hd, hric, hdt, hdk⟩ := D.exists_compact_jang_background_bounds s hs
  have ht : Continuous (D.intrinsicTrace D.secondFundamentalForm) :=
    continuous_iff_continuousAt.mpr fun _ =>
      (D.intrinsicTrace_smoothAt D.tensor_smooth.contMDiffAt).continuousAt
  have hk : Continuous (D.intrinsicTensorNormSq D.secondFundamentalForm) :=
    continuous_iff_continuousAt.mpr fun _ =>
      (D.intrinsicTensorNormSq_smoothAt D.tensor_smooth.contMDiffAt).continuousAt
  have hl : Continuous (D.laplacian χ) := continuous_iff_continuousAt.mpr fun x =>
    (D.laplacian_smoothAt (hχ x)).continuousAt
  obtain ⟨T, hT⟩ := hs.exists_bound_of_continuousOn ht.continuousOn
  obtain ⟨K, hK⟩ := hs.exists_bound_of_continuousOn hk.continuousOn
  obtain ⟨J, hJ⟩ := hs.exists_bound_of_continuousOn hl.continuousOn
  obtain ⟨G, hG⟩ := hs.exists_bound_of_continuousOn
    (D.gradientEnergy_smooth χ hχ).continuous.continuousOn
  obtain ⟨H, hH, hess⟩ := D.exists_compact_bilinear_bound (D.hessianTensor χ) s hs (by
    intro base
    let e := trivializationAt SpatialPoint (SpatialTangent : M → Type _) base
    let b := (EuclideanSpace.basisFun SpatialIndex ℝ).toBasis
    have h := e.isLocalFrameOn_localFrame_baseSet (𝓡∂ 3) ∞ b
    have hb : base ∈ e.baseSet := mem_baseSet_trivializationAt SpatialPoint _ base
    dsimp only
    intro i j
    exact (D.hessianTensor_pairing_smooth (hχ base) (h.contMDiffAt e.open_baseSet hb i)
      (h.contMDiffAt e.open_baseSet hb j)).continuousAt)
  let C := 1 + |N| + r + d + |T| + |K| + |J| + 2 * |G| + H
  have hc : 1 ≤ C ∧ N ≤ C ∧ r ≤ C ∧ d ≤ C ∧ T ≤ C ∧ K ≤ C ∧
      J ≤ C ∧ 2 * G ≤ C ∧ H ≤ C := by
    dsimp only [C]
    have h1 := abs_nonneg N
    have h2 := abs_nonneg T
    have h3 := abs_nonneg K
    have h4 := abs_nonneg J
    have h5 := abs_nonneg G
    exact ⟨by linarith, by linarith [le_abs_self N], by linarith, by linarith,
      by linarith [le_abs_self T], by linarith [le_abs_self K], by linarith [le_abs_self J],
      by linarith [le_abs_self G], by linarith⟩
  obtain ⟨h1,hN,hr',hd',ht',hk',hj',hg',hh'⟩ := hc
  have hsq : C ≤ C ^ 2 := by nlinarith only [h1]
  refine ⟨C, hN, h1, ?_⟩
  intro p hp
  simp only [Real.norm_eq_abs] at hT hK hJ hG
  refine ⟨h1, (hT p hp).trans ht', tensor_bound (zero_le_one.trans h1)
    ((le_abs_self _).trans ((hK p hp).trans (hk'.trans hsq))), ?_, ?_, ?_, ?_,
    (hJ p hp).trans hj', ?_⟩
  · exact fun v => (mul_le_mul_of_nonneg_right (neg_le_neg hr') (sq_nonneg _)).trans
      (hric p hp v)
  · exact fun v => (hdt p hp v).trans (mul_le_mul_of_nonneg_right hd' (D.tangentNorm_nonneg p v))
  · exact fun v => (hdk p hp v).trans
      (mul_le_mul_of_nonneg_right hd' (pow_nonneg (D.tangentNorm_nonneg p v) _))
  · have h := (le_abs_self _).trans (hG p hp)
    unfold gradientEnergy at h
    rw [← D.tangentNorm_sq] at h
    apply le_of_sq_le_sq _ (zero_le_one.trans h1)
    linarith only [hsq, h, hg']
  · exact fun v => (hess p hp v).trans (mul_le_mul_of_nonneg_right hh' (sq_nonneg _))

end JSPPenrose.AMOuter.Gradient
