import JSPPenrose.AMOuterWallVolume

/-! Two-sided variation bounds on arbitrary measurable pieces of the interior half-ball. -/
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

def grad (z : BoundaryPoint M) (f : M → ℝ) (x : V) : ℝ :=
  ‖fderiv ℝ (f ∘ (ext z).symm) x‖

theorem Patch.pull_smooth (h : Patch z R) (hf : C∞ f) (hx : x ∈ disk z R) :
    ContDiffAt ℝ ∞ (f ∘ (ext z).symm) x :=
  (ch z).scalar_contDiffAt _ hf (h.interior hx)

theorem Bounds.int_grad (h : Bounds D z R A) (hf : C∞ f) :
    IntegrableOn (grad z f) (disk z R) dV := by
  have hc : ContinuousOn (grad z f) (disk z R) :=
    fun _ hx => ((h.patch.pull_smooth hf hx).continuousAt_fderiv (by simp)).norm.continuousWithinAt
  apply ((h.patch.integrable_pull (speed_cont D hf)).const_mul A).mono'
    (hc.aestronglyMeasurable (open_disk _ _).measurableSet)
  filter_upwards [ae_restrict_mem (open_disk z R).measurableSet] with x hx
  rw [grad,Real.norm_of_nonneg (norm_nonneg _)]
  exact h.to_chart f hf x hx

theorem Bounds.grad_comparison (h : Bounds D z R A) (hf : C∞ f)
    (hu : MeasurableSet U) (hs : U ⊆ disk z R) :
    (∫ x in U, grad z f x) ≤ A ^ 2 * ∫ p in (ext z).symm '' U, speed D f p ∂D.volume ∧
    (∫ p in (ext z).symm '' U, speed D f p ∂D.volume) ≤ A ^ 2 * ∫ x in U, grad z f x := by
  obtain ⟨ha,hb⟩ := h.integral_comparison hu hs (speed_cont D hf) (fun _ => D.tangentNorm_nonneg _ _)
  have hi := (h.patch.integrable_pull (speed_cont D hf)).mono_set hs
  have hj := (h.int_grad hf).mono_set hs
  rw [sq,mul_assoc,mul_assoc]
  constructor
  · apply le_trans _ (mul_le_mul_of_nonneg_left hb h.pos.le)
    rw [← integral_const_mul]
    exact setIntegral_mono_on hj (hi.const_mul A) hu fun x hx => h.to_chart f hf x (hs hx)
  apply ha.trans
  apply mul_le_mul_of_nonneg_left _ h.pos.le
  rw [← integral_const_mul]
  exact setIntegral_mono_on hi (hj.const_mul A) hu fun x hx => h.from_chart f hf x (hs hx)

theorem Patch.view_inner (h : Patch z R) :
    (ext z).symm '' disk z R ⊆ (𝓡∂ 3).interior M := by
  rintro _ ⟨x,hx,rfl⟩
  exact interiorEuclideanChart_source_subset_interior z.val ((ch z).chart.map_target (h.interior hx))

theorem Patch.view_of_mem (h : Patch z R) (hp : p ∈ (ext z).source)
    (hi : p ∈ (𝓡∂ 3).interior M) (he : ext z p ∈ ball (base z) R) : ext z p ∈ disk z R := by
  refine ⟨he,lt_of_le_of_ne (BoundaryPoint.height_nonneg z p) ?_⟩
  intro hh
  have hb := (BoundaryPoint.height_eq_zero_iff z (by simpa only [ext,extChartAt_source] using hp)).mp hh.symm
  exact ((𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint _).mp hi hb

theorem Patch.integral_all (h : Patch z R) (e : AsymptoticEnd M) (D : SmoothInitialData M)
    (hf : ∀ p ∈ (𝓡∂ 3).interior M, f p ≠ 0 → p ∈ (ext z).symm '' disk z R) :
    (∫ p in (ext z).symm '' disk z R, f p ∂D.volume) = ∫ p, f p ∂D.volume := by
  have hb := measure_eq_zero_iff_ae_notMem.mp (D.volume_boundary e)
  apply setIntegral_eq_integral_of_ae_compl_eq_zero
  filter_upwards [hb] with p hp hn
  exact by_contra fun hh => hn (hf p (((𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint _).mpr hp) hh)

end Wall

end Minimum
end AMOuter
end JSPPenrose.FixedProfileJet.ExhaustionData
