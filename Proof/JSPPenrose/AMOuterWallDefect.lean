import JSPPenrose.AMOuterWallShift
import JSPPenrose.AMOuterWallThin

/-! A uniform translation estimate for the two binary phases in arbitrarily thin boundary strips. -/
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

def Thin (z : BoundaryPoint M) (R : ℝ) (E : Set M) (t ε : ℝ) : Prop :=
  ∀ (v : V) (W : Set V), MeasurableSet W → W ⊆ strip z R 0 t →
    MapsTo (fun x => x+v) W (strip z R 0 t) →
    W ⊆ view z R E → MapsTo (fun x => x+v) W (view z R Eᶜ) →
    (dV).real W ≤ ε * ‖v‖

theorem strip_closed_limit {v : V} (hm : MeasurableSet W) (hs : W ⊆ strip z R 0 t)
    (ha : MapsTo (fun x => x+v) W (strip z R 0 t))
    (hx : ∀ x ∈ W, (0:ℝ) < x 0 ∧ 0 < (x+v) 0)
    (hh : ∀ δ > (0:ℝ), ∀ Y ⊆ W, MeasurableSet Y → Y ⊆ strip z R δ t →
      MapsTo (fun x => x+v) Y (strip z R δ t) → (dV).real Y ≤ B) :
    (dV).real W ≤ B := by
  let a (n : ℕ) := 1/((n:ℝ)+1)
  let Y (n : ℕ) := W ∩ strip z R (a n) t ∩ (fun x => x+v) ⁻¹' strip z R (a n) t
  have hm' (n) : MeasurableSet (Y n) :=
    (hm.inter (strip_compact _ _ _ _).measurableSet).inter
      ((continuous_id'.add continuous_const).measurable (strip_compact _ _ _ _).measurableSet)
  have hy : Monotone Y := by
    intro n m hnm x h
    have hd : a m ≤ a n := one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast Nat.add_le_add_right hnm 1)
    have ht : strip z R (a n) t ⊆ strip z R (a m) t :=
      fun _ h => ⟨⟨h.1.1,hd.trans h.1.2⟩,h.2⟩
    exact ⟨⟨h.1.1,ht h.1.2⟩,ht h.2⟩
  have he : (⋃ n, Y n) = W := by
    ext x
    refine ⟨fun h => ?_,fun h => ?_⟩
    · obtain ⟨n,hn⟩ := mem_iUnion.mp h
      exact hn.1.1
    have hv : Tendsto a atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    obtain ⟨n,hn,hn'⟩ := ((hv.eventually_lt_const (hx x h).1).and
      (hv.eventually_lt_const (hx x h).2)).exists
    exact mem_iUnion.mpr ⟨n,⟨h,⟨(hs h).1.1,hn.le⟩,(hs h).2⟩,
      ⟨(ha h).1.1,hn'.le⟩,(ha h).2⟩
  have hv := tendsto_measure_iUnion_atTop (μ:=dV) hy
  rw [he] at hv
  have hfin : dV W ≠ ⊤ := ((measure_mono hs).trans_lt (strip_compact _ _ _ _).measure_lt_top).ne
  apply le_of_tendsto (ENNReal.tendsto_toReal hfin |>.comp hv)
  exact Eventually.of_forall fun n => hh (a n) (by unfold a; positivity) _
    (inter_subset_left.trans inter_subset_left) (hm' n)
    (inter_subset_left.trans inter_subset_right) (fun _ h => h.2)

theorem Bounds.thin (h : Bounds D z R A) (ha : Approaches D E G) (he : 0 < ε) :
    ∃ t > (0:ℝ), Thin z R E t ε := by
  obtain ⟨t,ht,hsmall⟩ := bounds_thin h.patch.pos
    (fun n => h.int_grad (ha.adm n).unit.1) (fun _ _ => norm_nonneg _) (h.variation ha) he
  refine ⟨t,ht,?_⟩
  intro v W hm hs hv hw hp
  apply strip_closed_limit hm hs hv (fun _ hx => ⟨(hw hx).1.2,(hp hx).1.2⟩)
  intro δ hδ Y hy hm' hs' hv'
  have hf := (h.errors ha).1.add (h.errors ha).2
  have hh := hf.add_const (ε * ‖v‖)
  rw [zero_add,zero_add] at hh
  apply ge_of_tendsto_of_frequently hh
  exact (hsmall δ hδ).mono fun n hn =>
    (h.pair ha.meas (ha.adm n).unit (strip_compact _ _ _ _) (strip_convex _ _ _ _)
      (strip_sub h.patch.pos hδ) hm' hs' hv' (hy.trans hw) (fun _ hx => hp (hy hx))).trans
      (add_le_add_right (mul_le_mul_of_nonneg_right hn.le (norm_nonneg _)) _)

end Wall

end Minimum
end AMOuter
end JSPPenrose.FixedProfileJet.ExhaustionData
