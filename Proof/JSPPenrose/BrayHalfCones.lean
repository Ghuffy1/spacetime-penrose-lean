import JSPPenrose.BrayHalfBands

/-! Compactness and simultaneous polarization with a strictly decreasing radial weight.
A single maximization suffices, even when the profiles have different capacities. -/
noncomputable section
namespace JSPPenrose.BrayHalf
open MeasureTheory Filter Set Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace
set_option maxHeartbeats 800000

theorem pair_pow_four {p q X Y : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hy : 0 ≤ Y) (hu : p ≤ X) (hv : q ≤ X) (he : X + Y = p + q) :
    p^4 + q^4 ≤ X^4 + Y^4 := by
  have h : Y ≤ p := by linarith only [he,hv]
  have hk : (X-p)*(q+Y)*(q^2+Y^2) ≤ (X-p)*(X+p)*(X^2+p^2) := by
    have hx := hp.trans hu
    have ht := sub_nonneg.mpr hu
    gcongr
  rw [show X-p = q-Y by linarith only [he]] at hk
  have hk' : (q-Y)*(q+Y)*(q^2+Y^2) ≤ (X-p)*(X+p)*(X^2+p^2) := by
    rwa [show X-p = q-Y by linarith only [he]]
  linarith only [hk']

def cone (R : ℝ) (x : SpatialPoint) : ℝ := max (R-‖x‖) 0

theorem cone_nonneg (R : ℝ) (x : SpatialPoint) : 0 ≤ cone R x := le_max_right _ _

theorem cone_continuous (R : ℝ) : Continuous (cone R) := by unfold cone; fun_prop

theorem cone_outside {R : ℝ} {x : SpatialPoint} (h : x ∉ closedBall (0:SpatialPoint) R) :
    cone R x = 0 := max_eq_right (sub_nonpos.mpr (not_le.mp
      (mt mem_closedBall_zero_iff.mpr h)).le)

theorem cone_antitone {x y : SpatialPoint} {R : ℝ} (h : ‖x‖ ≤ ‖y‖) :
    cone R y ≤ cone R x := max_le_max (sub_le_sub_left h _) le_rfl

theorem cone_strict {x y : SpatialPoint} {R : ℝ} (hx : ‖x‖ < R) (h : ‖x‖ < ‖y‖) :
    cone R y < cone R x :=
  lt_of_lt_of_le (max_lt (sub_lt_sub_left h _) (sub_pos.mpr hx)) (le_max_left _ _)

variable {ι : Type*} [Fintype ι]
def blend (a : ℝ) (w : ι → ℝ) (P : ι → Profile) (x : SpatialPoint) : ℝ :=
  a + ∑ i, w i * P i x

def score (R a : ℝ) (w : ι → ℝ) (P : ι → Profile) (x : SpatialPoint) : ℝ :=
  cone R x * (blend a w P x)^4

def family (C : ι → ℝ) (L : ι → ℝ≥0) := {P : ι → Profile | ∀ i, P i ∈ band (C i) (L i)}

variable {C : ι → ℝ} {L : ι → ℝ≥0} {P : ι → Profile} {a R : ℝ} {w : ι → ℝ}

omit [Fintype ι] in
theorem compact_family (C : ι → ℝ) (L : ι → ℝ≥0) : IsCompact (family C L) :=
  isCompact_pi_infinite (fun _ => compact_band _ _)

theorem blend_nonneg (hp : P ∈ family C L) (ha : 0 ≤ a) (hw : ∀ i, 0 < w i)
    (x : SpatialPoint) : 0 ≤ blend a w P x :=
  add_nonneg ha (Finset.sum_nonneg fun i _ => mul_nonneg (hw i).le ((band_range (hp i)) x).1)

theorem blend_continuous (hp : P ∈ family C L) (a : ℝ) (w : ι → ℝ) :
    Continuous (blend a w P) := by
  have hc := fun i => (band_lip (hp i)).continuous
  unfold blend
  exact continuous_const.add (continuous_finsetSum _ fun i _ => continuous_const.mul (hc i))

theorem score_continuous (hp : P ∈ family C L) (R a : ℝ) (w : ι → ℝ) :
    Continuous (score R a w P) := (cone_continuous R).mul ((blend_continuous hp a w).pow 4)

theorem score_integrable (hp : P ∈ family C L) (R a : ℝ) (w : ι → ℝ) :
    Integrable (score R a w P) := by
  apply (score_continuous hp R a w).integrable_of_hasCompactSupport
  apply HasCompactSupport.intro (isCompact_closedBall (0:SpatialPoint) R)
  intro x hx
  rw [score,cone_outside hx,zero_mul]

theorem score_integral_continuous (C : ι → ℝ) (L : ι → ℝ≥0) (R a : ℝ) (w : ι → ℝ) :
    ContinuousOn (fun P => ∫ x, score R a w P x) (family C L) := by
  apply continuousOn_integral_of_compact_support
    (f := score R a w) (isCompact_closedBall (0:SpatialPoint) R)
  · have hc (i : ι) := eval_lip_continuous (s := family C L)
      (fun P => P i) (continuous_apply i) (fun _ h => band_lip (h i))
    have hc' : Continuous (fun z : (ι → Profile) × SpatialPoint => cone R z.2) :=
      (cone_continuous R).comp continuous_snd
    change ContinuousOn (fun z : (ι → Profile) × SpatialPoint =>
      cone R z.2 * (a + ∑ i, w i * z.1 i z.2)^4) _
    apply hc'.continuousOn.mul
    apply ContinuousOn.pow
    apply continuousOn_const.add
    exact continuousOn_finsetSum _ fun i _ => continuousOn_const.mul (hc i)
  · intro p x _ hx
    rw [score,cone_outside hx,zero_mul]


namespace Mirror
variable (J : Mirror)

omit [Fintype ι] in
theorem family_sort (hp : P ∈ family C L) :
    (fun i => J.sort (P i)) ∈ family C L := fun i => band_sort J (hp i)

theorem blend_pair (a : ℝ) (w : ι → ℝ) (P : ι → Profile) (x : SpatialPoint) :
    blend a w (fun i => J.sort (P i)) x + blend a w (fun i => J.sort (P i)) (J.turn x) =
    blend a w P x + blend a w P (J.turn x) := by
  unfold blend
  rw [add_add_add_comm,add_add_add_comm a (∑ i, w i * P i x),← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [← mul_add,J.pair, mul_add]

theorem near_blend (a : ℝ) (hw : ∀ i, 0 < w i) (P : ι → Profile)
    {x : SpatialPoint} (hx : ‖x‖ ≤ ‖J.turn x‖) :
    blend a w P x ≤ blend a w (fun i => J.sort (P i)) x ∧
    blend a w P (J.turn x) ≤ blend a w (fun i => J.sort (P i)) x := by
  unfold blend
  constructor
  · apply add_le_add le_rfl
    apply Finset.sum_le_sum
    intro i _
    dsimp only
    rw [J.near _ hx]
    exact mul_le_mul_of_nonneg_left (le_max_left _ _) (hw i).le
  · apply add_le_add le_rfl
    apply Finset.sum_le_sum
    intro i _
    dsimp only
    rw [J.near _ hx]
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) (hw i).le

theorem near_blend_strict (a : ℝ) (hw : ∀ i, 0 < w i)
    {x : SpatialPoint} (hx : ‖x‖ ≤ ‖J.turn x‖) {j : ι} (hj : P j x < P j (J.turn x)) :
    blend a w P x < blend a w (fun i => J.sort (P i)) x := by
  unfold blend
  apply add_lt_add_right
  apply Finset.sum_lt_sum
  · intro i _
    dsimp only
    rw [J.near _ hx]
    exact mul_le_mul_of_nonneg_left (le_max_left _ _) (hw i).le
  · refine ⟨j,Finset.mem_univ _,?_⟩
    dsimp only
    rw [J.near _ hx,max_eq_right hj.le]
    exact mul_lt_mul_of_pos_left hj (hw j)

def gain (R a : ℝ) (w : ι → ℝ) (P : ι → Profile) (x : SpatialPoint) :=
  (score R a w (fun i => J.sort (P i)) x + score R a w (fun i => J.sort (P i)) (J.turn x)) -
    (score R a w P x + score R a w P (J.turn x))

theorem near_gain (hp : P ∈ family C L) (ha : 0 ≤ a) (hw : ∀ i, 0 < w i) (R : ℝ)
    {x : SpatialPoint} (hx : ‖x‖ ≤ ‖J.turn x‖) :
    (cone R x - cone R (J.turn x)) *
      ((blend a w (fun i => J.sort (P i)) x)^4 - (blend a w P x)^4) ≤ J.gain R a w P x := by
  have hh := J.near_blend a hw P hx
  have hk := pair_pow_four (blend_nonneg hp ha hw x) (blend_nonneg hp ha hw (J.turn x))
    (blend_nonneg (J.family_sort hp) ha hw (J.turn x)) hh.1 hh.2 (J.blend_pair a w P x)
  unfold gain score
  linarith only [mul_le_mul_of_nonneg_left hk (cone_nonneg R (J.turn x))]

theorem gain_nonneg (hp : P ∈ family C L) (ha : 0 ≤ a) (hw : ∀ i, 0 < w i) (R : ℝ)
    (x : SpatialPoint) : 0 ≤ J.gain R a w P x := by
  have hnear (y : SpatialPoint) (hy : ‖y‖ ≤ ‖J.turn y‖) : 0 ≤ J.gain R a w P y :=
    (mul_nonneg (sub_nonneg.mpr (cone_antitone hy))
      (sub_nonneg.mpr (pow_le_pow_left₀ (blend_nonneg hp ha hw y)
        (J.near_blend a hw P hy).1 4))).trans (J.near_gain hp ha hw R hy)
  rcases le_total ‖x‖ ‖J.turn x‖ with hx|hx
  · exact hnear _ hx
  · have h := hnear (J.turn x) (by rwa [J.twice x])
    unfold gain at h ⊢
    rw [J.twice x,add_comm,add_comm (score R a w P (J.turn x))] at h
    exact h

theorem gain_strict (hp : P ∈ family C L) (ha : 0 ≤ a) (hw : ∀ i, 0 < w i)
    {x : SpatialPoint} (hR : ‖x‖ < R) (hx : ‖x‖ < ‖J.turn x‖)
    {j : ι} (hj : P j x < P j (J.turn x)) : 0 < J.gain R a w P x :=
  (mul_pos (sub_pos.mpr (cone_strict hR hx)) (sub_pos.mpr (pow_lt_pow_left₀
    (J.near_blend_strict a hw hx.le hj) (blend_nonneg hp ha hw x) (by decide : 4 ≠ 0)))).trans_le
      (J.near_gain hp ha hw R hx.le)


theorem improve (hp : P ∈ family C L) (ha : 0 ≤ a) (hw : ∀ i, 0 < w i)
    {x : SpatialPoint} (hR : ‖x‖ < R) (hx : ‖x‖ < ‖J.turn x‖)
    {j : ι} (hj : P j x < P j (J.turn x)) :
    (∫ y, score R a w P y) < ∫ y, score R a w (fun i => J.sort (P i)) y := by
  have hi := score_integrable hp R a w
  have hi' := score_integrable (J.family_sort hp) R a w
  have hc := score_continuous hp R a w
  have hc' := score_continuous (J.family_sort hp) R a w
  have h := integral_pos_of_integrable_nonneg_ne_zero
    (f := J.gain R a w P)
    ((hc'.add (hc'.comp J.rigid.continuous)).sub (hc.add (hc.comp J.rigid.continuous)))
    ((hi'.add (J.integrable_turn hi')).sub (hi.add (J.integrable_turn hi)))
    (J.gain_nonneg hp ha hw R) (J.gain_strict hp ha hw hR hx hj).ne'
  unfold gain at h
  have hh {g : SpatialPoint → ℝ} (hg : Integrable g) :
      Integrable (fun y => g y + g (J.turn y)) := hg.add (J.integrable_turn hg)
  rw [integral_sub (hh hi') (hh hi),
    integral_add hi' (J.integrable_turn hi'),integral_add hi (J.integrable_turn hi),
    J.integral_turn,J.integral_turn] at h
  linarith only [h]
end Mirror

/-- Simultaneous rearrangement tested against the radial cone of radius `R`.
All coordinates of the maximizing tuple have the sharp radial bound inside the cone. -/
theorem rearrange (hC : ∀ i, 0 ≤ C i) (hp : P ∈ family C L)
    (ha : 0 ≤ a) (hw : ∀ i, 0 < w i) (R : ℝ) :
    ∃ Q ∈ family C L, (∫ x, score R a w P x) ≤ (∫ x, score R a w Q x) ∧
      ∀ i x, 0 < ‖x‖ → ‖x‖ < R → ‖x‖ * Q i x ≤ C i := by
  obtain ⟨Q,hq,hm⟩ := (compact_family C L).exists_isMaxOn ⟨P,hp⟩
    (score_integral_continuous C L R a w)
  refine ⟨Q,hq,hm hp,?_⟩
  intro i x hx hR
  apply band_envelope (hq i) (hC i) hx
  intro y hy
  by_contra! hdiff
  obtain ⟨J,hJ⟩ := Mirror.exists_turn hy
  have hstrict := J.improve hq ha hw (hy.trans hR) (by rwa [hJ])
    (j := i) (by rwa [hJ])
  exact hstrict.not_ge (hm (J.family_sort hq))

end JSPPenrose.BrayHalf

