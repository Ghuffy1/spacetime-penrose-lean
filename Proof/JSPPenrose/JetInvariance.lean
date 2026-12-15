import JSPPenrose.JetOrder
import JSPPenrose.JetTranslation

/-! A homogeneous weak first order system is invariant under translation of transported tests. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.JetRegularity
open ContinuousLinearMap
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 150000
set_option synthInstance.maxSize 256

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {K : Type*} [TopologicalSpace K] [CompactSpace K]
local notation "D" => fderiv ℝ


variable {B : E → E →L[ℝ] F →L[ℝ] F} {a : E} (T : Transport B a)
  {f : E → F} {x y v : E} {t : ℝ}

open scoped Instances

def Equation (B : E → E →L[ℝ] F →L[ℝ] F) (Ω : Set E) (S : (E → F) → ℝ) : Prop :=
  ∀ f : E → F, ContDiff ℝ ∞ f → HasCompactSupport f → tsupport f ⊆ Ω → ∀ v : E,
    S (fun z => D f z v) = S (fun z => B z v (f z))

def slide (T : Transport B a) (v : E) (f : E → F) (y : E) : F := T.W (y-v,v) (f (y-v))

lemma moved_support (v : E) (f : E → F) (t : ℝ) :
    tsupport (fun y => moved T v f (t,y)) ⊆ (fun y => y - t • v) ⁻¹' tsupport f := by
  apply closure_minimal _ ((isClosed_tsupport f).preimage (continuous_id.sub continuous_const))
  intro y hy
  by_contra hn
  exact hy (by simp [moved,image_eq_zero_of_notMem_tsupport
    (show y - t • v ∉ tsupport f from hn)])

variable {p : C(K,E)} {S : (E → F) → ℝ} (A : Action p S) {Ω : Set E}
include A

theorem invariant (hB : ContDiff ℝ ∞ B) (hS : Equation B Ω S)
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (hx : tsupport f ⊆ ball a T.r)
    (hv : v ∈ ball (0:E) T.r) (hp : ∀ x ∈ tsupport f, ∀ s ∈ Icc (0:ℝ) 1, x + s • v ∈ Ω) :
    S (slide T v f) = S f := by
  let u := moved T v f
  let F₀ := fun t => S (fun y => u (t,y))
  have hu := moved_reg T v hf
  have hd := (A.regular hu).differentiable (by simp)
  have he (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) : deriv F₀ t = 0 := by
    have hs : ContDiff ℝ ∞ (fun y => u (t,y)) := hu.comp (contDiff_const.prodMk contDiff_id)
    have hk : HasCompactSupport (fun y => u (t,y)) := by
      apply IsCompact.of_isClosed_subset (hc.isCompact.image (continuous_id.add (continuous_const (y := t • v))))
        (isClosed_tsupport _)
      intro y hy
      exact ⟨_,moved_support T v f t hy,sub_add_cancel _ _⟩
    have hj : tsupport (fun y => u (t,y)) ⊆ Ω := by
      intro y hy
      simpa only [sub_add_cancel] using hp _ (moved_support T v f t hy) _ (Ioo_subset_Icc_self ht)
    have hg : ContDiff ℝ ∞ (fun z => B z v (u (t,z))) := (hB.clm_apply contDiff_const).clm_apply hs
    have hl : ContDiff ℝ ∞ (fun z => D (fun y => u (t,y)) z v) :=
      (hs.fderiv_right (by simp)).clm_apply contDiff_const
    unfold F₀ u
    rw [deriv, A.partial hu, moved_rule T hf hx hv ht, A.sub hg hl, hS _ hs hk hj, sub_self]
  obtain ⟨s,hs,h⟩ := exists_deriv_eq_slope F₀ zero_lt_one (A.regular hu).continuous.continuousOn
    hd.differentiableOn
  rw [he s hs,sub_zero,div_one] at h
  have h₁ : (fun y => u (1,y)) = slide T v f := by ext; simp [u,moved,slide]
  have h₀ : (fun y => u (0,y)) = f := by
    funext y
    by_cases hy : y ∈ tsupport f
    · simp [u,moved,T.unit _ (hx hy)]
    · simp [u,moved,image_eq_zero_of_notMem_tsupport hy]
  unfold F₀ at h
  rw [h₀,h₁] at h
  exact sub_eq_zero.mp h.symm

end Robinson.JetRegularity

end JSPPenrose.FixedProfileJet.ExhaustionData
