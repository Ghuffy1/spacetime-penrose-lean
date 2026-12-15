module

public import JSPPenrose.CompactProductRechart
public import Mathlib.Topology.Order.ProjIcc

/-!
The actual interval inclusion is a smooth real-valued chart on the open
part of a closed interval. Its inverse is the usual interval projection.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.ProductCollar

noncomputable section

open Manifold Set
open scoped ContDiff Manifold Topology

variable {left right : ℝ} [hinterval : Fact (left < right)]

def intervalInteriorChart : OpenPartialHomeomorph (Set.Icc left right) ℝ where
  toFun := Subtype.val
  invFun := Set.projIcc left right hinterval.out.le
  source := {point | left < point.val ∧ point.val < right}
  target := Set.Ioo left right
  map_source' := fun _ h => h
  map_target' point h := by simpa [Set.projIcc_of_mem hinterval.out.le ⟨h.1.le, h.2.le⟩] using h
  left_inv' point _ := Set.projIcc_val hinterval.out.le point
  right_inv' point h := by
    rw [Set.projIcc_of_mem hinterval.out.le ⟨h.1.le, h.2.le⟩]
  open_source := isOpen_Ioo.preimage continuous_subtype_val
  open_target := isOpen_Ioo
  continuousOn_toFun := continuous_subtype_val.continuousOn
  continuousOn_invFun := continuous_projIcc.continuousOn

theorem intervalInteriorChart_smooth :
    ContMDiffOn (𝓡∂ 1) 𝓘(ℝ, ℝ) ∞ (intervalInteriorChart (left := left) (right := right))
      (intervalInteriorChart (left := left) (right := right)).source :=
  contMDiff_subtypeVal_Icc.contMDiffOn

theorem intervalInteriorChart_inverse_smooth :
    ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 1) ∞ (intervalInteriorChart (left := left) (right := right)).symm
      (intervalInteriorChart (left := left) (right := right)).target := by
  change ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 1) ∞
    (Set.projIcc left right hinterval.out.le) (Set.Ioo left right)
  exact contMDiffOn_projIcc.mono (fun _ h => ⟨h.1.le, h.2.le⟩)

end

end JSPPenrose.ProductCollar
