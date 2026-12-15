import JSPPenrose.StripVerticalBound

/-! An arbitrarily small increase of the area comparison factor absorbs the normal covector on the compact attached strip. -/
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
structure HorizontalControl (A : CollarStrip Ω X) (H : OpenPartialHomeomorph M N)
    (data : SmoothInitialData M) (base : SmoothInitialData N)
    (γ : X → SurfacePoint → ℝ) (L : ℝ≥0) : Prop where
  positive : 0 < L
  attached : ∀ x : ℝ × X, x.1 ∈ Icc (-A.B) 0 → ∀ v : ℝ × SurfacePoint,
    γ x.2 v.2 ≤ (L:ℝ)^2 * stripNorm data A.e.symm x v ^ 2
  original : ∀ x : ℝ × X, x.1 ∈ Ioc (0:ℝ) A.d → ∀ v : ℝ × SurfacePoint,
    v.1^2 + γ x.2 v.2 ≤ (L:ℝ)^2 * stripNorm data A.e.symm x v ^ 2
  target : ∀ x : ℝ × X, x.1 ∈ Ioc (0:ℝ) A.d → ∀ v : ℝ × SurfacePoint,
    stripNorm base (H ∘ A.e.symm) x v ^ 2 ≤ v.1^2 + γ x.2 v.2
  remote : ∀ p ∈ closure Ω, p ∉ A.band → ∀ v,
    base.tangentNorm (H p) (mfderiv (𝓡∂ 3) (𝓡∂ 3) H p v) ≤ (L:ℝ) * data.tangentNorm p v


theorem add_vertical_length {C L T u v a : ℝ} (hc : 0 < C) (hl : 0 ≤ L) (h : L < T)
    (hv : |v| ≤ C * u) (ha : a ≤ L^2*u^2) :
    (v*((T-L)/C))^2 + a ≤ T^2*u^2 := by
  have hk := div_nonneg (sub_nonneg.mpr h.le) hc.le
  have h' : |v*((T-L)/C)| ≤ (T-L)*u := by
    rw [abs_mul,abs_of_nonneg hk]
    apply (mul_le_mul_of_nonneg_right hv hk).trans_eq
    field_simp
  have hs := pow_le_pow_left₀ (abs_nonneg _) h' 2
  rw [sq_abs] at hs
  have ht : (T-L)^2 + L^2 ≤ T^2 := by nlinarith only [mul_nonneg hl (sub_nonneg.mpr h.le)]
  refine (add_le_add hs ha).trans ?_
  rw [mul_pow,← add_mul]
  exact mul_le_mul_of_nonneg_right ht (sq_nonneg _)

variable [CompactSpace X]

theorem HorizontalControl.vertical (hc : HorizontalControl A H data base γ L)
    (a : SmoothMatch A H) {T : ℝ≥0} (ht : L < T) :
    ∃ κ, StripControl A H data base γ κ T := by
  obtain ⟨C,hC,hu⟩ := a.vertical_bound data
  have hl : (L:ℝ) < T := ht
  have hs := pow_le_pow_left₀ L.property hl.le 2
  refine ⟨((T:ℝ)-L)/C,div_pos (sub_pos.mpr hl) hC,hc.positive.trans ht,?_,?_,hc.target,?_⟩
  · intro x hx v
    exact add_vertical_length hC L.property hl
      (hu x ⟨hx.1,hx.2.trans A.right.le⟩ v) (hc.attached x hx v)
  · intro x hx v
    exact (hc.original x hx v).trans (mul_le_mul_of_nonneg_right hs (sq_nonneg _))
  intro p hp hn v
  exact (hc.remote p hp hn v).trans (mul_le_mul_of_nonneg_right hl.le
    (data.tangentNorm_nonneg _ _))

variable [T2Space M] [T2Space N]

theorem HorizontalControl.area (hc : HorizontalControl A H data base γ L)
    (a : SmoothMatch A H) (ho : IsOpen Ω) (hb : frontier Ω ⊆ interior A.band)
    {S : ClosedSurface M} (hs : frontier Ω = S.carrier) :
    base.minimumSmoothEnclosingArea ≤ (L:ℝ)^2 * halfArea data Ω := by
  have h : Continuous (fun t : ℝ => t^2 * halfArea data Ω) := by fun_prop
  apply ge_of_tendsto ((h.tendsto L).mono_left
    (nhdsWithin_le_nhds : 𝓝[>] (L:ℝ) ≤ 𝓝 (L:ℝ)))
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : (L:ℝ) < t := ht
  let T : ℝ≥0 := ⟨t,L.property.trans ht'.le⟩
  obtain ⟨κ,hκ⟩ := hc.vertical a (T:=T) ht'
  exact hκ.area a ho hb hs

end JSPPenrose.FixedProfileJet.ExhaustionData
