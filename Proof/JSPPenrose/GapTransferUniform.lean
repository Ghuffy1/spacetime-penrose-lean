import JSPPenrose.GapTransferGerm
import JSPPenrose.GapTransferScale

/-! A single positive step bound for all points, directions, slopes and nonzero covectors. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal


open Exterior Matrix
open scoped Matrix.Norms.Elementwise RealInnerProductSpace
namespace SupportGap

variable {G H Y T P Q : CovariantTensor} {u v w : CartesianPoint} {b a t : ℝ}

variable {x y a₀ n : SpatialPoint} {R r L C δ : ℝ}
    {g : TensorField} {A : Set SpatialPoint}


variable {B : CovariantTensor} {d s l k : ℝ} {K : TensorField} {f : SpatialPoint → ℝ}
open AsymptoticEnd


theorem transfer_uniform (hA : IsCompact A) (hg : ∀ x ∈ A, ContDiffAt ℝ ∞ g x)
    (hp : ∀ x ∈ A, (g x).PosDef) (hk : ∀ x ∈ A, ContinuousAt K x) (hl : l < k)
    (s D C R : ℝ) :
    ∃ d > (0:ℝ), ∀ δ ∈ Ioc 0 d, ∀ x ∈ A, ∀ n : SpatialPoint, ‖n‖ = 1 →
      ∀ Q : CovariantTensor, ‖Q‖ ≤ C → ∀ a : ℝ, |a| ≤ C → ∀ r ∈ Icc (0:ℝ) (R^2),
      ∀ v : CartesianPoint, v ≠ 0 → 0 < 1+δ*r*a ∧
        l < transferValue g K s k x (x+(δ*r^2) • n) n (stepMatrix Q (δ*r)) (1+δ*r*a) (δ*D) v := by
  let P : Set ContactParam := A ×ˢ sphere 0 1 ×ˢ closedBall 0 C ×ˢ closedBall 0 C ×ˢ
    Icc 0 (R^2) ×ˢ sphere 0 1
  have hP : IsCompact P := hA.prod ((isCompact_sphere _ _).prod ((isCompact_closedBall _ _).prod
    ((isCompact_closedBall _ _).prod (isCompact_Icc.prod (isCompact_sphere _ _)))))
  have hm : P ×ˢ ({0} : Set ℝ) ⊆ interior (transferGood g K s l k D) := by
    rintro ⟨⟨x,n,Q,a,r,v⟩,t⟩ ⟨⟨hx,_,_,_,_,hv⟩,ht⟩
    have ht' : t = 0 := ht
    have he : ‖v‖ = 1 := by simpa only [mem_sphere,dist_zero_right] using hv
    subst t
    exact transfer_germ (hg x hx) (hp x hx) (hk x hx) _ _ hl
      (show v ≠ 0 by intro hh; simp [hh] at he) _ _ _ _
  obtain ⟨U,W,_,hw,hu,hz,ht⟩ := generalized_tube_lemma hP isCompact_singleton isOpen_interior hm
  obtain ⟨d,hd,hd'⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hw.mem_nhds (hz (mem_singleton _)))
  refine ⟨d,hd,?_⟩
  intro δ hδ x hx n hn Q hQ a ha r hr v hv
  have hδ' : δ ∈ W := hd' (mem_closedBall.mpr (by rw [dist_zero_right,Real.norm_eq_abs,abs_of_pos hδ.1]; exact hδ.2))
  have hh (w : CartesianPoint) (h : ‖w‖ = 1) :
      ((x,n,Q,a,r,w),δ) ∈ transferGood g K s l k D :=
    interior_subset (ht ⟨hu ⟨hx,by simpa only [mem_sphere,dist_zero_right] using hn,
      by simpa only [mem_closedBall,dist_zero_right] using hQ,
      by simpa only [mem_closedBall,dist_zero_right,Real.norm_eq_abs] using ha,hr,
      by simpa only [mem_sphere,dist_zero_right] using h⟩,hδ'⟩)
  have he : ‖‖v‖⁻¹ • v‖ = 1 := by
    have hn := norm_pos_iff.mpr hv
    rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ hn.ne']
  exact ⟨(hh _ he).1,transfer_of_unit hv (fun w hw => (hh w hw).2)⟩

end SupportGap

end JSPPenrose.FixedProfileJet.ExhaustionData
