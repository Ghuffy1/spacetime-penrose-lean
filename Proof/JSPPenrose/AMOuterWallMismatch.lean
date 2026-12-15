import JSPPenrose.AMOuterWallDensity

/-! A minimizing sequence has uniformly bounded coordinate variation and vanishing binary error on each half-ball. -/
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

theorem Bounds.mismatch (h : Bounds D z R A) (hE : MeasurableSet E) (hf : SmoothUnit f) :
    (∫ x in view z R E, 1 - f ((ext z).symm x)) ≤
      A * ∫ p in region z R, |f p - flag E p| ∂D.volume := by
  have hm := view_meas h.patch hE
  have hs : view z R E ⊆ disk z R := inter_subset_left
  have he := (h.integral_comparison hm hs (smooth_compl hf).1.continuous
    (fun _ => ((smooth_compl hf).2 _).1)).2
  apply he.trans
  apply mul_le_mul_of_nonneg_left _ h.pos.le
  have hsub : (ext z).symm '' view z R E ⊆ region z R := image_mono (hs.trans disk_subset)
  have hj : (ext z).symm '' view z R E ⊆ E := image_subset_iff.mpr inter_subset_right
  have hi : IntegrableOn (fun y => |f y - flag E y|) (region z R) D.volume :=
    ((D.continuous_integrableOn_compact hf.1.continuous h.patch.compact).sub
      (integrable_flag D h.patch.compact hE)).abs
  rw [setIntegral_congr_fun (h.patch.image_meas hm hs)
    (show EqOn (fun y => 1 - f y) (fun y => |f y - flag E y|) ((ext z).symm '' view z R E) from
      fun y hy => by simp only [flag,indicator_of_mem (hj hy),abs_of_nonpos
        (sub_nonpos.mpr (hf.2 y).2),neg_sub])]
  exact setIntegral_mono_set hi (Eventually.of_forall fun _ => abs_nonneg _)
    (Eventually.of_forall hsub)

theorem Bounds.errors (h : Bounds D z R A) (ha : Approaches D E G) :
    Tendsto (fun n => ∫ x in view z R E, 1-G n ((ext z).symm x)) atTop (𝓝 0) ∧
    Tendsto (fun n => ∫ x in view z R Eᶜ, G n ((ext z).symm x)) atTop (𝓝 0) := by
  have ht := (ha.converge _ h.patch.compact).const_mul A
  have hu := (local_compl ha.converge _ h.patch.compact).const_mul A
  rw [mul_zero] at ht hu
  refine ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun n => integral_nonneg fun _ => sub_nonneg.mpr ((ha.adm n).unit.2 _).2)
    (fun n => h.mismatch ha.meas (ha.adm n).unit),?_⟩
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
    (fun n => integral_nonneg fun _ => ((ha.adm n).unit.2 _).1)
  intro n
  simpa only [sub_sub_cancel] using! h.mismatch ha.meas.compl (smooth_compl (ha.adm n).unit)

theorem Bounds.variation (h : Bounds D z R A) (ha : Approaches D E G) :
    ∃ B : ℝ, ∀ᶠ n in atTop, (∫ x in disk z R, grad z (G n) x) ≤ B := by
  refine ⟨A^2*(D.minimumSmoothEnclosingArea+1),?_⟩
  filter_upwards [ha.cost.eventually_lt_const (lt_add_one _)] with n hn
  apply (h.grad_comparison (ha.adm n).unit.1 (open_disk _ _).measurableSet Subset.rfl).1.trans
  exact mul_le_mul_of_nonneg_left ((setIntegral_le_integral
    (int_speed D (ha.adm n).unit.1 (ha.adm n).compact)
    (Eventually.of_forall fun _ => speed_nonneg D _ _)).trans hn.le) (sq_nonneg _)

end Wall

end Minimum
end AMOuter
end JSPPenrose.FixedProfileJet.ExhaustionData
