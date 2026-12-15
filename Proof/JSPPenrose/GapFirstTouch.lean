import JSPPenrose.SmoothSearchHull

/-! First contact with the complement of an open set for Euclidean balls of variable radius. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal


open Exterior
open scoped RealInnerProductSpace Matrix.Norms.Elementwise
namespace SupportGap

variable {A V K : Set SpatialPoint} {w : SpatialPoint → ℝ}
    {x y a u : SpatialPoint} {t d R r s k l : ℝ}

def Within (A : Set SpatialPoint) (w : SpatialPoint → ℝ) (t : ℝ)
    (V : Set SpatialPoint) : Prop :=
  ∀ x ∈ A, closedBall x (t * w x) ⊆ V

theorem first_touch (ha : IsCompact A) (hv : IsOpen V) (hi : A ⊆ V)
    (hw : Continuous w) (hn : ∀ x ∈ A, 0 ≤ w x)
    (hd : 0 < d) (hc : IsCompact K) (hb : Within A w d K) (ho : ¬Within A w d V) :
    ∃ t ∈ Ioc 0 d, ∃ x ∈ A, ∃ y ∈ frontier V, dist y x = t * w x ∧ 0 < w x ∧
      Within A w t (closure V) := by
  let Z : Set (ℝ × SpatialPoint × SpatialPoint) :=
    (Icc 0 d ×ˢ A ×ˢ (K \ V)) ∩ {z | dist z.2.2 z.2.1 ≤ z.1 * w z.2.1}
  have hz : IsCompact Z :=
    (isCompact_Icc.prod (ha.prod (hc.diff hv))).inter_right
      (isClosed_le (by fun_prop) (by fun_prop))
  have hne : Z.Nonempty := by
    by_contra he
    apply ho
    intro x hx y hy
    by_contra h
    exact he ⟨(d,x,y),⟨⟨hd.le,le_rfl⟩,hx,hb x hx hy,h⟩,mem_closedBall.mp hy⟩
  obtain ⟨⟨t,x,y⟩,⟨⟨ht,hx,hy,hy'⟩,he⟩,hm⟩ := hz.exists_isMinOn hne continuous_fst.continuousOn
  change dist y x ≤ t*w x at he
  have hxy : 0 < dist y x := dist_pos.mpr (fun h => hy' (h.symm ▸ hi hx))
  have ht' := pos_of_mul_pos_left (hxy.trans_le he) (hn x hx)
  have hw' := pos_of_mul_pos_right (hxy.trans_le he) ht.1
  have hu (a) (ha' : a ∈ A) (z) (hz' : dist z a < t*w a) : z ∈ V := by
    have hy₀ : 0 < w a := pos_of_mul_pos_right (dist_nonneg.trans_lt hz') ht'.le
    let r := dist z a / w a
    have hr : r < t := (div_lt_iff₀ hy₀).mpr hz'
    have hd' : z ∈ closedBall a (d*w a) :=
      mem_closedBall.mpr (hz'.le.trans (mul_le_mul_of_nonneg_right ht.2 hy₀.le))
    by_contra h
    exact hr.not_ge (hm (show (r,a,z) ∈ Z from
      ⟨⟨⟨div_nonneg dist_nonneg hy₀.le,hr.le.trans ht.2⟩,ha',hb a ha' hd',h⟩,
        (div_mul_cancel₀ (dist z a) hy₀.ne').ge⟩))
  have hsub : Within A w t (closure V) := by
    intro a ha'
    by_cases h : w a = 0
    · rw [h,mul_zero,closedBall_zero]
      exact singleton_subset_iff.mpr (subset_closure (hi ha'))
    rw [← closure_ball a (mul_pos ht' ((hn a ha').lt_of_ne (Ne.symm h))).ne']
    exact closure_mono fun z hz' => hu a ha' z (mem_ball.mp hz')
  exact ⟨t,⟨ht',ht.2⟩,x,hx,y,⟨hsub x hx (mem_closedBall.mpr he),
    fun hh => hy' (interior_subset hh)⟩,he.eq_of_not_lt (fun h => hy' (hu x hx y h)),hw',hsub⟩

end SupportGap

end JSPPenrose.FixedProfileJet.ExhaustionData
