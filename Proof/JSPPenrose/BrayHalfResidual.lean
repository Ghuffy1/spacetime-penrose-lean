import JSPPenrose.BrayHalfCalibration

/-! Support of the missing volume for almost minimal transitions. The estimate
off this closed set is quantitative in the excess over the infimum. -/
noncomputable section
namespace JSPPenrose.BrayHalf
open MeasureTheory Filter Set Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold
open scoped ContDiff Manifold

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  {D : SmoothInitialData M} {Ω : Set M} {f : M → ℝ}

local instance : MeasurableSpace M := borel M
local instance : BorelSpace M := ⟨rfl⟩
open scoped Matrix.Norms.Elementwise

open Function TopologicalSpace
namespace Diffuse

variable {U V F θ w : M → ℝ}


structure Controlled (D : SmoothInitialData M) (Ω : Set M) (U w : M → ℝ) : Prop where
  cont : Continuous w
  compact : HasCompactSupport w
  bound : ∃ C : ℝ, ∀ f, Transition Ω f →
    (∫ x, (1-f x) * w x ∂D.volume) ≤ C * (cost D U f - area D Ω U)

def residual (D : SmoothInitialData M) (Ω : Set M) (U : M → ℝ) : Set M :=
  {x | ∀ w, Controlled D Ω U w → (∀ y, 0 ≤ w y) → w x ≤ 0}

theorem Controlled.integrable (hw : Controlled D Ω U w) (hf : Transition Ω f) :
    Integrable (fun x => (1-f x) * w x) D.volume := by
  let : IsLocallyFiniteMeasure D.volume := D.volume_isLocallyFinite
  exact ((continuous_const.sub hf.smooth.continuous).mul hw.cont).integrable_of_hasCompactSupport
    hw.compact.mul_left

theorem Controlled.zero (D : SmoothInitialData M) (Ω : Set M) (U : M → ℝ) :
    Controlled D Ω U (fun _ => 0) :=
  ⟨continuous_const,HasCompactSupport.zero,0,fun _ _ => by simp⟩

theorem Controlled.add (hw : Controlled D Ω U w) (hv : Controlled D Ω U V) :
    Controlled D Ω U (fun x => w x + V x) := by
  obtain ⟨a,ha⟩ := hw.bound
  obtain ⟨b,hb⟩ := hv.bound
  refine ⟨hw.cont.add hv.cont,hw.compact.add hv.compact,a+b,fun f hf => ?_⟩
  simp_rw [mul_add]
  rw [integral_add (hw.integrable hf) (hv.integrable hf),add_mul]
  exact add_le_add (ha f hf) (hb f hf)

theorem Controlled.scale (hw : Controlled D Ω U w) {r : ℝ} (hr : 0 ≤ r) :
    Controlled D Ω U (fun x => r * w x) := by
  obtain ⟨a,ha⟩ := hw.bound
  refine ⟨continuous_const.mul hw.cont,hw.compact.mul_left,r*a,fun f hf => ?_⟩
  simp_rw [mul_left_comm (1-f _) r]
  rw [integral_const_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (ha f hf) hr

theorem residual_closed (D : SmoothInitialData M) (Ω : Set M) (U : M → ℝ) :
    IsClosed (residual D Ω U) := by
  unfold residual
  simp only [ofPred_forall]
  exact isClosed_iInter fun w => isClosed_iInter fun hw => isClosed_iInter fun _ =>
    isClosed_le hw.cont continuous_const

theorem protect {K : Set M} (hk : IsCompact K) (ha : ∀ x ∈ K, x ∉ residual D Ω U)
    (hv : Continuous V) :
    ∃ w : M → ℝ, Controlled D Ω U w ∧ (∀ x, 0 ≤ w x) ∧ ∀ x ∈ K, V x ≤ w x := by
  have h := hk.induction_on
    (p := fun A => ∃ w : M → ℝ, Controlled D Ω U w ∧ (∀ x, 0 ≤ w x) ∧
      ∀ x ∈ A, V x ≤ w x) ⟨_,Controlled.zero D Ω U,fun _ => le_rfl,by simp⟩
  apply h
  · rintro s t hs ⟨w,hw,hpos,hv⟩
    exact ⟨w,hw,hpos,fun x hx => hv _ (hs hx)⟩
  · rintro s t ⟨v,hv,hpos,h⟩ ⟨w,hw,hpos',h'⟩
    refine ⟨_,hv.add hw,fun x => add_nonneg (hpos x) (hpos' x),?_⟩
    rintro x (hx|hx)
    · exact (h x hx).trans (le_add_of_nonneg_right (hpos' _))
    exact (h' x hx).trans (le_add_of_nonneg_left (hpos _))
  · intro x hx
    have hn := ha x hx
    simp only [residual,mem_ofPred_eq] at hn
    push Not at hn
    obtain ⟨w,hw,hpos,hp⟩ := hn
    let r := (|V x| + 1) / w x
    have hr : 0 ≤ r := by unfold r; positivity
    have ht : V x < r * w x := by
      rw [show r = _ from rfl,div_mul_cancel₀ _ hp.ne']
      exact (le_abs_self _).trans_lt (lt_add_of_pos_right _ zero_lt_one)
    exact ⟨_,mem_nhdsWithin_of_mem_nhds ((isOpen_lt hv (hw.scale hr).cont).mem_nhds ht),
      _,hw.scale hr,fun y => mul_nonneg hr (hpos y),fun y hy => le_of_lt hy⟩

theorem Controlled.nonpos_on_residual (hw : Controlled D Ω U w)
    (h : ∀ x ∈ residual D Ω U, ∀ᶠ y in 𝓝 x, 0 ≤ w y)
    {x : M} (hx : x ∈ residual D Ω U) : w x ≤ 0 := by
  let K := closure {y | w y < 0}
  have hk : IsCompact K := hw.compact.of_isClosed_subset isClosed_closure
    (closure_mono (fun _ hy => ne_of_lt hy))
  have ha : ∀ y ∈ K, y ∉ residual D Ω U := by
    intro y hy hs
    exact (mem_closure_iff_frequently.mp hy) ((h y hs).mono fun z hz => not_lt.mpr hz)
  obtain ⟨v,hv,hpos,hb⟩ := protect hk ha hw.cont.neg
  have hn : ∀ y, 0 ≤ w y + v y := by
    intro y
    rcases le_or_gt 0 (w y) with h|h
    · exact add_nonneg h (hpos y)
    exact neg_le_iff_add_nonneg'.mp (hb y (subset_closure h))
  exact (le_add_of_nonneg_right (hpos x)).trans (hx _ (hw.add hv) hn)

theorem controlled_of_away (hv : Continuous V) (hc : HasCompactSupport V)
    (ha : ∀ x ∈ tsupport V, x ∉ residual D Ω U) : Controlled D Ω U V := by
  obtain ⟨w,hw,hpos,hb⟩ := protect hc ha hv
  obtain ⟨a,ha⟩ := hw.bound
  refine ⟨hv,hc,a,fun f hf => le_trans ?_ (ha f hf)⟩
  let : IsLocallyFiniteMeasure D.volume := D.volume_isLocallyFinite
  have hint : Integrable (fun x => (1-f x)*V x) D.volume :=
    ((continuous_const.sub hf.smooth.continuous).mul hv).integrable_of_hasCompactSupport hc.mul_left
  apply integral_mono hint (hw.integrable hf)
  intro x
  apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr (hf.bounds x).2)
  by_cases hx : x ∈ tsupport V
  · exact hb x hx
  rw [image_eq_zero_of_notMem_tsupport hx]
  exact hpos _

end Diffuse

end JSPPenrose.BrayHalf

