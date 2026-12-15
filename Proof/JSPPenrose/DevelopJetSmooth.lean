import JSPPenrose.DevelopJet

/-! Smoothness of the metric recovery operator on the open set of nondegenerate source metrics. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.Develop

open ContinuousLinearMap
set_option synthInstance.maxSize 256
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 3600000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

open scoped Instances

def twistL (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    Triple E →L[ℝ] Triple E := (flipₗᵢ ℝ E E (Dual E)).toContinuousLinearEquiv.toContinuousLinearMap

def swapL (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    Form E →L[ℝ] Form E := (flipₗᵢ ℝ E E ℝ).toContinuousLinearEquiv.toContinuousLinearMap

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {p : Y} {n : ℕ∞ω}

lemma lower_smooth {T : Y → Triple E} (ht : ContDiffAt ℝ n T p) :
    ContDiffAt ℝ n (fun y => lower (T y)) p := by
  have hh : ContDiffAt ℝ n (fun y => tFlip (T y)) p :=
    (twistL E).contDiff.contDiffAt.comp p ht
  have hc : ContDiffAt ℝ n (fun y => exchange (T y)) p :=
    (contDiffAt_const (c := swapL E)).clm_comp hh
  exact (contDiffAt_const (c := (1/2:ℝ))).smul ((ht.add hh).sub hc)

lemma transport_smooth {A : Y → Lin E} (ha : ContDiffAt ℝ n A p) :
    ContDiffAt ℝ n (fun y => transport (A y)) p := by
  have ht : ContDiffAt ℝ n (fun y => transpose (A y)) p :=
    (compL ℝ E E ℝ).flip.contDiff.contDiffAt.comp p ha
  have hp : ContDiffAt ℝ n (fun y => pull1 (A y)) p :=
    (compL ℝ E E (Dual E)).flip.contDiff.contDiffAt.comp p ha
  exact ((compL ℝ E (Dual E) (Dual E)).contDiff.contDiffAt.comp p ht).clm_comp hp

lemma recover_smooth [CompleteSpace E] {G : Y → Form E} {dG dB : Y → Triple E}
    {A : Y → Lin E} (hi : (G p).IsInvertible) (h : ContDiffAt ℝ n G p)
    (hg : ContDiffAt ℝ n dG p) (hb : ContDiffAt ℝ n dB p) (ha : ContDiffAt ℝ n A p) :
    ContDiffAt ℝ n (fun y => recover (G y) (dG y) (dB y) (A y)) p := by
  have hv : ContDiffAt ℝ n (fun y => (G y).inverse) p :=
    hi.contDiffAt_map_inverse.comp p h
  have ht := lower_smooth (hg.sub ((transport_smooth ha).clm_comp hb))
  exact ((compL ℝ E (Dual E) E).contDiff.contDiffAt.comp p (ha.clm_comp hv)).clm_comp ht

end Robinson.Develop

end JSPPenrose.FixedProfileJet.ExhaustionData
