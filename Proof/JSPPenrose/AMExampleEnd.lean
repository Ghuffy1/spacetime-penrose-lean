import JSPPenrose.AMExampleFlat

/-! The exterior chart has exactly the unit sphere as compact complement. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 120000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace SchwarzExample
open scoped RealInnerProductSpace
local notation "V" => SpatialPoint
local notation "I₃" => 𝓡∂ 3
local notation "δ" => mvfderiv (I:=𝓡∂ 3)


local notation "Iₑ" => 𝓘(ℝ,SpatialPoint)
local notation "I₁" => 𝓘(ℝ,ℝ)
local notation "H₃" => EuclideanHalfSpace 3
open scoped Classical

namespace Solid

open WallExterior

def back (z : V) : Exterior :=
  if hz : 0 ≤ f (plane.symm z) then ⟨plane.symm z,hz⟩ else distinct_point.choose

lemma back_val {z : V} (hz : 1 < ‖z‖) : (back z).val = plane.symm z := by
  have hf : 0 ≤ f (plane.symm z) := by
    rw [f,Function.comp_apply,plane.apply_symm_apply]
    exact (test_nonneg z).mpr hz.le
  rw [back,dite_eq_left hf]

lemma back_pos {z : V} (hz : 1 < ‖z‖) : pos (back z) = z := by
  rw [pos,back_val hz,plane.apply_symm_apply]

lemma back_smooth : ContMDiffOn Iₑ I₃ ∞ back {z | 1 < ‖z‖} := by
  intro z hz
  apply ContMDiffAt.contMDiffWithinAt
  apply lift_smooth_at f smooth_f side_f reg_f Iₑ back
  · apply (plane.symm.contMDiff z).congr_of_eventuallyEq
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds (show z ∈ {w : V | 1 < ‖w‖} from hz)] with y hy
    exact back_val hy
  · exact (test_pos (pos (back z))).mpr (by rwa [back_pos hz])

def chart : OpenPartialHomeomorph Exterior V where
  toFun := pos
  invFun := back
  source := {p | 1 < ‖pos p‖}
  target := {v | 1 < ‖v‖}
  map_source' _ h := h
  map_target' z hz := by
    change 1 < ‖pos (back z)‖
    rwa [back_pos hz]
  left_inv' p hp := closed.injective (back_pos hp)
  right_inv' _ hz := back_pos hz
  open_source := isOpen_lt continuous_const regular.continuous.norm
  open_target := isOpen_lt continuous_const continuous_norm
  continuousOn_toFun := regular.continuous.continuousOn
  continuousOn_invFun := back_smooth.continuousOn

def endChart : AsymptoticEnd Exterior where
  compactSet := (I₃).boundary Exterior
  compactSet_isCompact := compact_bd
  boundary_subset := subset_rfl
  radius := 1
  radius_pos := one_pos
  chart := chart
  chart_source := by
    ext p
    change 1 < ‖pos p‖ ↔ ¬ (I₃).IsBoundaryPoint p
    rw [bd,lt_iff_le_and_ne,eq_comm]
    exact and_iff_right (unit_le p)
  chart_target := rfl
  chart_smooth := regular.contMDiffOn
  inverse_smooth := back_smooth

def base : Base Exterior where
  flat := flat
  e := endChart
  C := univ
  x := pos
  clopen := isClopen_univ
  rad := rfl
  core := by simp [endChart]
  chart := fun _ _ => rfl
  regular := regular
  proper := closed.isProperMap
  bij := ⟨fun x _ => unit_le x,closed.injective.injOn,by
    rw [SurjOn,image_univ,image_pos]⟩
  boundary := by rw [univ_inter]; exact Set.ext bd
  other := by
    obtain ⟨v,hv⟩ := exists_norm_eq V zero_le_one
    exact ⟨v,hv,fun x hx => (hx (mem_univ _)).elim⟩
  timeSymmetric _ := rfl
  inner p _ := flat_inner p
  localFlat p hp := (hp (mem_univ _)).elim

theorem base_full : base.C = univ := rfl

instance hausdorff : T2Space Exterior := closed.isEmbedding.t2Space

theorem connected_example :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : T2Space X) (_ : ConnectedSpace X)
      (_ : ChartedSpace H₃ X) (_ : IsManifold I₃ ∞ X) (B : Base X), B.C = univ :=
  ⟨Exterior,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,base,base_full⟩

end Solid

end SchwarzExample
end JSPPenrose.FixedProfileJet.ExhaustionData
