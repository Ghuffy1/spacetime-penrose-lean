import JSPPenrose.AMOuterWallLift
import JSPPenrose.AMOuterWallSobolev
import JSPPenrose.AMOuterWallTrials

/-! Relative isoperimetric estimate on supported trials in compact half-balls. -/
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

theorem Bounds.sobolev (h : Bounds D z R A) :
    ∃ C > (0:ℝ), ∀ f : M → ℝ, SmoothUnit f → tsupport f ⊆ (ext z).symm '' disk z R →
      (∫ x, f x ^ 2 ∂D.volume) ^ 2 ≤ C * (∫ x, speed D f x ∂D.volume) ^ 3 := by
  obtain ⟨C,hC,hSob⟩ := Wall.sobolev
  have hA := h.pos
  refine ⟨A^2*C*(A^2)^3,by positivity,?_⟩
  intro f hf hs
  obtain ⟨u,hu,huc,hb,hu₂,hg⟩ := h.patch.lift hf hs
  have h₂ := hSob _ hu huc hb
  rw [hu₂,hg] at h₂
  have hv := (h.integral_comparison (open_disk z R).measurableSet Subset.rfl
    (show Continuous (fun x => f x ^ 2) from hf.1.continuous.pow 2) (fun _ => sq_nonneg _)).1
  have h' : (∫ x in (ext z).symm '' disk z R, f x ^ 2 ∂D.volume) = ∫ x, f x ^ 2 ∂D.volume :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport (mt (@hs x) hx),zero_pow (by decide : 2 ≠ 0)]
  rw [h'] at hv
  have ht := (h.grad_comparison hf.1 (open_disk z R).measurableSet Subset.rfl).1
  have hi : (∫ x in (ext z).symm '' disk z R, speed D f x ∂D.volume) =
      ∫ x, speed D f x ∂D.volume := setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx =>
    speed_zero D (notMem_tsupport_iff_eventuallyEq.mp (mt (@hs x) hx))
  rw [hi] at ht
  apply (pow_le_pow_left₀ (integral_nonneg fun _ => sq_nonneg _) hv 2).trans
  rw [mul_pow]
  apply (mul_le_mul_of_nonneg_left h₂ (sq_nonneg A)).trans
  have h₃ := pow_le_pow_left₀ (integral_nonneg fun x => (show 0 ≤ grad z f x from norm_nonneg _)) ht 3
  rw [mul_pow] at h₃
  rw [← mul_assoc,mul_assoc (A^2 * C)]
  exact mul_le_mul_of_nonneg_left h₃ (by positivity)

def Inner (z : BoundaryPoint M) (R : ℝ) (S : Set M) : Prop :=
  ∀ y ∈ S, y ∈ (𝓡∂ 3).interior M → y ∈ (ext z).symm '' disk z R

theorem Bounds.relative (h : Bounds D z R A) (ht : Trials D E S G κ) :
    ∃ C > (0:ℝ), ∀ f : M → ℝ, SmoothUnit f → HasCompactSupport f → tsupport f ⊆ S →
      Inner z R (tsupport f) →
      (∫ x in E, f x ^ 2 ∂D.volume) ^ 2 ≤ C * (∫ x in E, speed D f x ∂D.volume) ^ 3 := by
  obtain ⟨C,hC,hSob⟩ := h.sobolev
  refine ⟨C * 2^3,by positivity,?_⟩
  intro f hf hc hs hi
  have ha := tendsto_weight D ht.meas (fun n => unit_square (ht.unit n)) ht.square
    (unit_square hf).1.continuous (hc.comp_left (g:=fun a : ℝ => a^2) (by simp))
  have hb := tendsto_weight D ht.meas ht.unit ht.limit (speed_cont D hf.1) (speed_supp D hc)
  have hb' := (((hb.const_mul 2).add ht.small).pow 3).const_mul C
  rw [add_zero,mul_pow,← mul_assoc] at hb'
  apply le_of_tendsto_of_tendsto (ha.pow 2) hb'
  filter_upwards with n
  let u := fun y => f y * G n y
  have hu : tsupport u ⊆ (ext z).symm '' disk z R := by
    intro y hy
    apply hi y (tsupport_mul_subset_left hy)
    apply ((𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint _).mpr
    intro h
    exact (notMem_tsupport_iff_eventuallyEq.mpr (ht.zero n y h)) (tsupport_mul_subset_right hy)
  have hq := hSob _ (smooth_prod hf (ht.unit n)) hu
  simp only [mul_pow] at hq
  apply hq.trans
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (integral_nonneg fun _ =>
    D.tangentNorm_nonneg _ _) (ht.bound hf hc hs n) 3) hC.le

end Wall

end Minimum
end AMOuter
end JSPPenrose.FixedProfileJet.ExhaustionData
