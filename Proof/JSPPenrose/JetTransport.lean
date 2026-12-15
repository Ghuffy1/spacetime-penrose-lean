import JSPPenrose.JetSegment

/-! Differentiation along a segment without differentiating with respect to time endpoints. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.JetRegularity
open ContinuousLinearMap
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 256
local notation "I" => Set.Icc (0:ℝ) 1
local notation "π₁" => Set.projIcc (0:ℝ) 1 zero_le_one

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {B : E → E →L[ℝ] A} {x y v : E}
local notation "D" => fderiv ℝ


lemma solve_deriv (h : ContDiff ℝ ∞ B) (hv : Good h (x,v)) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1)
    (hg : ∀ s ∈ I, Good h (x,s • v)) :
    HasDerivAt (fun r : ℝ => solve h (x,r • v))
      (B (x + t • v) v * solve h (x,t • v)) t := by
  let a := segmentPath h (x,v)
  let s : I := ⟨t,Ioo_subset_Icc_self ht⟩
  have h₁ := (prim_deriv (a * fundamental a) t).const_add (1 : A)
  have he : path (a * fundamental a) t = B (x + t • v) v * solve h (x,t • v) := by
    rw [show t = s.val from rfl,path_apply,ContinuousMap.mul_apply,scaled_path h s hv (hg _ s.2)]
    rfl
  rw [he] at h₁
  apply h₁.congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds ht] with r hr
  let u : I := ⟨r,Ioo_subset_Icc_self hr⟩
  exact (scaled_path h u hv (hg _ u.2)).trans (equation hv u)

structure Transport (B : E → E →L[ℝ] A) (a : E) where
  W : E × E → A
  reg : ContDiff ℝ ∞ W
  r : ℝ
  pos : 0 < r
  unit : ∀ x ∈ ball a r, W (x,0) = 1
  rule : ∀ x ∈ ball a r, ∀ v ∈ ball (0:E) r, ∀ t ∈ Ioo (0:ℝ) 1,
    HasDerivAt (fun s : ℝ => W (x,s • v)) (B (x + t • v) v * W (x,t • v)) t

omit [NormedAlgebra ℝ A] [CompleteSpace A] in
lemma scale_ball {r : ℝ} (hv : v ∈ ball (0:E) r) {s : ℝ} (hs : s ∈ I) :
    s • v ∈ ball (0:E) r := by
  rw [mem_ball_zero_iff,norm_smul,Real.norm_eq_abs,abs_of_nonneg hs.1]
  exact (mul_le_of_le_one_left (norm_nonneg _) hs.2).trans_lt (mem_ball_zero_iff.mp hv)

lemma transport_of_germ (h : ContDiff ℝ ∞ B) (a : E) (W : E × E → A)
    (hW : ContDiff ℝ ∞ W) (he : W =ᶠ[𝓝 (a, (0:E))] solve h) :
    Nonempty (Transport B a) := by
  obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp (inter_mem
    ((good_open h).mem_nhds (good_zero h a)) he)
  have near : ∀ y ∈ ball a r, ∀ z ∈ ball (0:E) r, Good h (y,z) ∧ W (y,z) = solve h (y,z) := by
    intro y hy z hz
    exact hr' (show (y,z) ∈ ball (a,0) r by rw [mem_ball,Prod.dist_eq]; exact max_lt (mem_ball.mp hy) (mem_ball.mp hz))
  refine ⟨W,hW,r,hr,fun y hy => (near y hy _ (mem_ball_self hr)).2.trans (solve_zero h y),?_⟩
  intro y hy z hz t ht
  have eq : ∀ s ∈ I, Good h (y,s • z) ∧ W (y,s • z) = solve h (y,s • z) :=
    fun s hs => near _ hy _ (scale_ball hz hs)
  rw [(eq t (Ioo_subset_Icc_self ht)).2]
  apply (solve_deriv h (near _ hy _ hz).1 ht (fun s hs => (eq s hs).1)).congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
  exact (eq s (Ioo_subset_Icc_self hs)).2

end Robinson.JetRegularity

end JSPPenrose.FixedProfileJet.ExhaustionData
