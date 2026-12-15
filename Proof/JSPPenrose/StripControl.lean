import JSPPenrose.StripLength

/-! The pullback inequalities imply a length comparison in every direction, allowing a small normal coefficient on the attached side. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal


variable {M N X : Type*} [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace X]
  {Ω : Set M} {g : ℝ → ℝ} {κ : ℝ}

variable {A : CollarStrip Ω X} {H : OpenPartialHomeomorph M N}

local notation "𝓟₃" => ModelWithCorners.prod 𝓘(ℝ,ℝ) (𝓡 2)
variable [ChartedSpace (EuclideanHalfSpace 3) M] [ChartedSpace (EuclideanHalfSpace 3) N]
  [ChartedSpace SurfacePoint X]

variable [IsManifold (𝓡∂ 3) ∞ M] [IsManifold (𝓡∂ 3) ∞ N]
  {data : SmoothInitialData M} {base : SmoothInitialData N} {p : M}

variable {γ : X → SurfacePoint → ℝ} {L : ℝ≥0}

structure StripControl (A : CollarStrip Ω X) (H : OpenPartialHomeomorph M N)
    (data : SmoothInitialData M) (base : SmoothInitialData N)
    (γ : X → SurfacePoint → ℝ) (κ : ℝ) (L : ℝ≥0) : Prop where
  lapse : 0 < κ
  positive : 0 < L
  attached : ∀ x : ℝ × X, x.1 ∈ Icc (-A.B) 0 → ∀ v : ℝ × SurfacePoint,
    (v.1*κ)^2 + γ x.2 v.2 ≤ (L:ℝ)^2 * stripNorm data A.e.symm x v ^ 2
  original : ∀ x : ℝ × X, x.1 ∈ Ioc (0:ℝ) A.d → ∀ v : ℝ × SurfacePoint,
    v.1^2 + γ x.2 v.2 ≤ (L:ℝ)^2 * stripNorm data A.e.symm x v ^ 2
  target : ∀ x : ℝ × X, x.1 ∈ Ioc (0:ℝ) A.d → ∀ v : ℝ × SurfacePoint,
    stripNorm base (H ∘ A.e.symm) x v ^ 2 ≤ v.1^2 + γ x.2 v.2
  remote : ∀ p ∈ closure Ω, p ∉ A.band → ∀ v,
    base.tangentNorm (H p) (mfderiv (𝓡∂ 3) (𝓡∂ 3) H p v) ≤ (L:ℝ) * data.tangentNorm p v

theorem StripControl.piece (hc : StripControl A H data base γ κ L)
    (h : StripMap A.B A.d κ g) {x : ℝ × X} (hx : x.1 ∈ Icc (-A.B) A.d)
    (v : ℝ × SurfacePoint) :
    stripNorm base (H ∘ A.e.symm) (g x.1,x.2) (v.1 * deriv g x.1,v.2) ^ 2 ≤
      (L:ℝ)^2 * stripNorm data A.e.symm x v ^ 2 := by
  refine (hc.target _ (h.range hx.1 hx.2) _).trans ?_
  have hd := h.bound x.1
  rcases le_or_gt x.1 0 with hl|hl
  · refine le_trans ?_ (hc.attached x ⟨hx.1,hl⟩ v)
    apply add_le_add_left
    dsimp only
    rw [mul_pow,mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd.1.le (h.slow _ hl) _) (sq_nonneg _)
  · refine le_trans ?_ (hc.original x ⟨hl,hx.2⟩ v)
    apply add_le_add_left
    dsimp only
    rw [mul_pow]
    exact (mul_le_mul_of_nonneg_left (pow_le_one₀ hd.1.le hd.2) (sq_nonneg _)).trans_eq
      (mul_one _)

theorem StripControl.on_band (hc : StripControl A H data base γ κ L)
    (a : SmoothMatch A H) (h : StripMap A.B A.d κ g)
    (hp : p ∈ closure Ω ∨ p ∈ interior A.band) (ha : p ∈ A.band)
    (v : SpatialTangent p) :
    base.tangentNorm (H (A.move g p)) (mfderiv (𝓡∂ 3) (𝓡∂ 3) (H ∘ A.move g) p v) ≤
      (L:ℝ) * data.tangentNorm p v := by
  obtain ⟨hs,hx⟩ := A.mem_iff.mp ha
  apply le_of_sq_le_sq _ (mul_nonneg L.property (data.tangentNorm_nonneg p v))
  rw [a.target_norm h base hp ha v,mul_pow,← a.source_norm data hs v]
  exact hc.piece h (x:=A.e p) hx _

end JSPPenrose.FixedProfileJet.ExhaustionData
