import JSPPenrose.AMOuterWallFade
import JSPPenrose.AMOuterWallRemove

/-! The averaged collar estimate controls every local test of the discarded transition energy. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal


open Exterior
open scoped RealInnerProductSpace Matrix.Norms.Elementwise
namespace AMOuter
open SupportGap

namespace Minimum
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] [T2Space M]
    {D : SmoothInitialData M} {c : SmoothCoordinateChart M} {E T S K : Set M} {p : M}
    {u v f g F a b η ψ : M → ℝ} {α β ν m δ ε L C B : ℝ}
attribute [local instance] minMeasurable minBorel
local notation "C∞" => ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞
open JSPPenrose.AMOuter SmoothInitialData

namespace Wall
open Robinson.Cuts
local notation "V" => SpatialPoint
local notation "dV" => (volume : Measure SpatialPoint)
variable {z : BoundaryPoint M} {x y : SpatialPoint} {R r t s : ℝ} {U W : Set SpatialPoint}
    {A : ℝ} {χ : SpatialPoint → ℝ} {G : ℕ → M → ℝ} {κ : ℕ → ℝ}

structure Window (z : BoundaryPoint M) (R : ℝ) (u : M → ℝ) (K : Set M) : Prop where
  height : Height z u
  compact : IsCompact K
  center : z.val ∈ interior K
  source : K ⊆ (ext z).source
  inside : ∀ p ∈ K, ext z p ∈ ball (base z) (R/2)
  control : ∀ p ∈ K, BoundaryPoint.height z p ≤ u p

theorem window_exists (e : AsymptoticEnd M) (D : SmoothInitialData M) (h : Patch z R) :
    ∃ u K, Window z R u K := by
  let : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ 3)
  obtain ⟨u,hu⟩ := height_exists D e z
  have ht : ContinuousAt (ext z) z.val := (continuousOn_extChartAt z.val).continuousAt
    (extChartAt_source_mem_nhds _)
  have he : ∀ᶠ y in 𝓝 z.val, y ∈ (ext z).source ∧ ext z y ∈ ball (base z) (R/2) ∧
      BoundaryPoint.height z y ≤ u y :=
    (eventually_mem_set.mpr (extChartAt_source_mem_nhds _)).and
      ((ht.eventually (eventually_mem_set.mpr (ball_mem_nhds _ (half_pos h.pos)))).and hu.controls)
  obtain ⟨K,hK,hk,hs⟩ := exists_compact_subset isOpen_interior
    (mem_interior_iff_mem_nhds.mpr he)
  have hm := hs.trans interior_subset
  exact ⟨u,K,hu,hK,hk,fun _ hy => (hm hy).1,
    fun _ hy => (hm hy).2.1,fun _ hy => (hm hy).2.2⟩

def layer (K E : Set M) (u : M → ℝ) (t : ℝ) := K ∩ E ∩ {p | u p ≤ t}

theorem Window.layer_meas (h : Window z R u K) (hE : MeasurableSet E) (t : ℝ) :
    MeasurableSet (layer K E u t) :=
  (h.compact.measurableSet.inter hE).inter (isClosed_le h.height.smooth.continuous continuous_const).measurableSet

theorem Window.volume (h : Window z R u K) (e : AsymptoticEnd M) (ha : Bounds D z R A)
    (hE : MeasurableSet E) (t : ℝ) :
    D.volume.real (layer K E u t) ≤ A * (dV).real (view z R E ∩ collar z (R/2) t) := by
  let : IsLocallyFiniteMeasure D.volume := D.volume_isLocallyFinite
  let U := view z R E ∩ collar z (R/2) t
  have hu := (view_meas ha.patch hE).inter (collar_meas z (R/2) t)
  have hs : U ⊆ disk z R := inter_subset_left.trans inter_subset_left
  have he : layer K E u t ∩ (𝓡∂ 3).interior M ⊆ (ext z).symm '' U := by
    rintro p ⟨⟨⟨hp,he⟩,ht⟩,hi⟩
    have hx := h.source hp
    have hb := h.inside p hp
    have hd := ha.patch.view_of_mem hx hi (ball_subset_ball (half_le_self ha.patch.pos.le) hb)
    exact ⟨ext z p,⟨⟨hd,show (ext z).symm (ext z p) ∈ E by rw [(ext z).left_inv hx]; exact he⟩,
      ⟨hb,hd.2⟩,(h.control p hp).trans ht⟩,(ext z).left_inv hx⟩
  apply le_trans _ (ha.volume_comparison hu hs).1
  have hfin : D.volume ((ext z).symm '' U) ≠ ⊤ :=
    ((measure_mono (show (ext z).symm '' U ⊆ region z R from image_mono (hs.trans disk_subset))).trans_lt
      ha.patch.compact.measure_lt_top).ne
  apply ENNReal.toReal_mono hfin
  calc
    _ = D.volume (layer K E u t ∩ (𝓡∂ 3).interior M) := by
      rw [← Measure.restrict_apply' ((𝓡∂ 3).isOpen_interior (n:=∞) (by simp)).measurableSet,
        D.volume_restrict_interior e]
    _ ≤ _ := measure_mono he

theorem Window.cost (h : Window z R u K) (hE : MeasurableSet E)
    (hf : SmoothUnit f) (ht : 0 < t) (hC : 0 < C)
    (hc : ∀ y ∈ K, speed D (fade u t) y ≤ C/t)
    (hη : SmoothUnit η) (hs : tsupport η ⊆ interior K) :
    (∫ p, η p * (f p * speed D (fade u t) p) ∂D.volume) ≤
      (C/t) * ((∫ p in K, |f p - flag E p| ∂D.volume) + D.volume.real (layer K E u (2*t))) := by
  let : IsLocallyFiniteMeasure D.volume := D.volume_isLocallyFinite
  let W := layer K E u (2*t)
  have hw := h.layer_meas hE (2*t)
  have hi := int_error D h.compact hE hf.1
  have hj := integrable_flag D h.compact hw
  have he : (∫ p in K, flag W p ∂D.volume) = D.volume.real W := by
    rw [flag,integral_indicator hw,Measure.restrict_restrict_of_subset
      (show W ⊆ K from inter_subset_left.trans inter_subset_left),setIntegral_one_eq_measureReal]
  have hb : ∀ p ∉ K, η p * (f p * speed D (fade u t) p) = 0 := by
    intro p hp
    rw [image_eq_zero_of_notMem_tsupport (show p ∉ tsupport η from fun hh =>
      hp (interior_subset (hs hh))),zero_mul]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hb,← he,← integral_add hi hj,← integral_const_mul]
  have hv : Continuous (fun p => η p * (f p * speed D (fade u t) p)) :=
    hη.1.continuous.mul (hf.1.continuous.mul (speed_cont D (h.height.unit t).1))
  apply setIntegral_mono_on (D.continuous_integrableOn_compact hv h.compact)
    ((hi.add hj).const_mul _) h.compact.measurableSet
  intro p hp
  have hn : 0 ≤ flag W p := by
    by_cases h : p ∈ W <;> simp [flag,h]
  by_cases ht' : 2*t < u p
  · simp only [h.height.off D ht ht',mul_zero]
    exact mul_nonneg (div_pos hC ht).le (add_nonneg (abs_nonneg _) hn)
  have hm : f p ≤ |f p - flag E p| + flag W p := by
    by_cases he : p ∈ E
    · have hw : p ∈ W := ⟨⟨hp,he⟩,not_lt.mp ht'⟩
      rw [show flag W p = 1 from indicator_of_mem hw _]
      exact (hf.2 p).2.trans (le_add_of_nonneg_left (abs_nonneg _))
    rw [show flag E p = 0 from indicator_of_notMem he _,sub_zero]
    exact (le_abs_self _).trans (le_add_of_nonneg_right hn)
  apply (mul_le_of_le_one_left (mul_nonneg (hf.2 p).1 (speed_nonneg D _ _)) (hη.2 p).2).trans
  rw [mul_comm (C/t)]
  exact mul_le_mul hm (hc p hp) (speed_nonneg D _ _) ((hf.2 p).1.trans hm)

end Wall

end Minimum
end AMOuter
end JSPPenrose.FixedProfileJet.ExhaustionData
