import JSPPenrose.JoinFields
import JSPPenrose.FlatTransition
import JSPPenrose.ScaledBend

/-! Data on the complete end after joining the annular correction and the bend in their exact overlap. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 360000
namespace JSPPenrose.RestCorrection
open MeasureTheory Filter Set Metric Asymptotics
open scoped RealInnerProductSpace Matrix.Norms.Elementwise
open scoped Topology ContDiff ENNReal NNReal

local notation "E" => SpatialPoint
local notation "I" => SpatialIndex
local notation "∂ₑ" => partialDerivative

local notation "V" => World
local notation "∂ᵥ" => spacePart

variable {b : Boost} (W : BendWindow b) {x : E}

variable {m R : ℝ}

variable {G K H L : Field} {g k : TensorField} {η : ℝ}

structure BentSplice (g k : TensorField) (m B R η : ℝ) (S : Set FirstData) (G K : Field) : Prop where
  regular : Regular G ∧ Regular K
  symmetric : Symmetric G ∧ Symmetric K
  inner : ∀ z : E, R/2 < ‖z‖ → ‖z‖ ≤ R → toTensor G z = g z ∧ toTensor K z = k z
  deficit : ∀ z : E, R ≤ ‖z‖ → ‖z‖ ≤ 4*R → -η ≤ R^3 * margin G K z
  vacuum : ∀ z : E, 4*R < ‖z‖ → margin G K z = 0
  outer : ∀ z : E, B*R < ‖z‖ → toTensor G z = staticMetric m z ∧ toTensor K z = 0
  control : ∀ z : E, R/2 < ‖z‖ → ‖z‖ ≤ (B+2)*R →
    firstData R (toTensor G) (toTensor K) z ∈ S

theorem join_bend (hr : 0 < R)
    (hs : ChartSplice g k b.planeMetric b.planeK R (1/20) η G K)
    (hb : ScaledBend b W R H L)
    (hf : ∀ z : E, R/2 ≤ ‖z‖ → firstData R g k z ∈ flatFamily) :
    BentSplice g k b.m W.outer R η (flatFamily ∪ W.values) (joined R G H) (joined R K L) := by
  have ha : Overlap R G H := ⟨hs.regular.1,hb.regular.1,fun z hz ht =>
    (hs.outer z hz).1.trans (hb.inner z hz ht).1.symm⟩
  have hd : Overlap R K L := ⟨hs.regular.2,hb.regular.2,fun z hz ht =>
    (hs.outer z hz).2.trans (hb.inner z hz ht).2.symm⟩
  refine ⟨⟨ha.regular hr,hd.regular hr⟩,⟨joined_symm _ hs.symmetric.1 hb.symmetric.1,
    joined_symm _ hs.symmetric.2 hb.symmetric.2⟩,?_,?_,?_,?_,?_⟩
  · intro z hz hu
    have ht : ‖z‖ < 5*R := by linarith
    rw [(join_left G H ht).eq_of_nhds,(join_left K L ht).eq_of_nhds]
    exact hs.inner z hz hu
  · intro z hz hu
    have ht : ‖z‖ < 5*R := by linarith
    rw [margin_congr (join_left G H ht) (join_left K L ht)]
    exact hs.deficit z hz hu
  · intro z hz
    rw [margin_congr (ha.join_right hr hz) (hd.join_right hr hz)]
    exact hb.vacuum z hz.le
  · intro z hz
    have ht := (mul_lt_mul_of_pos_right (show 4 < W.outer by linarith [W.large]) hr).trans hz
    rw [(ha.join_right hr ht).eq_of_nhds,(hd.join_right hr ht).eq_of_nhds]
    exact hb.outer z hz
  intro z hz hu
  by_cases ht : 4*R < ‖z‖
  · rw [firstData_congr R (ha.join_right hr ht) (hd.join_right hr ht).eq_of_nhds]
    exact Or.inr (hb.control z ht.le hu)
  have hw : ‖z‖ < 5*R := by linarith
  rw [firstData_congr R (join_left G H hw) (join_left K L hw).eq_of_nhds]
  apply Or.inl
  rcases lt_or_ge ‖z‖ R with hl|hl
  · have he : toTensor G =ᶠ[𝓝 z] g := by
      filter_upwards [continuous_norm.continuousAt.eventually (Ioo_mem_nhds hz hl)] with y hy
      exact (hs.inner y hy.1 hy.2.le).1
    rw [firstData_congr R he (hs.inner z hz hl.le).2]
    exact hf z hz.le
  exact hs.bound.flat hs.symmetric.1 hl (le_of_not_gt ht)

end JSPPenrose.RestCorrection
