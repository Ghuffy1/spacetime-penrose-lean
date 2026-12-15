import JSPPenrose.AMOuterWallBounds

/-! Integral change of variables and uniform comparisons up to the wall. -/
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

theorem Patch.image_meas (h : Patch z R) (hu : MeasurableSet U) (hs : U ⊆ disk z R) :
    MeasurableSet ((ext z).symm '' U) := by
  classical
  let c := (ch z).chart
  let j := c.source.piecewise c (fun _ => (0:V))
  have hj : Measurable j :=
    c.continuousOn.measurable_piecewise continuousOn_const c.open_source.measurableSet
  have he : (ext z).symm '' U = c.source ∩ j ⁻¹' U := by
    change c.symm '' U = _
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      have ht := h.interior (hs hx)
      refine ⟨c.map_target ht,?_⟩
      simpa only [j,mem_preimage,piecewise_eq_of_mem _ _ _ (c.map_target ht),c.right_inv ht] using hx
    rintro ⟨hy,he⟩
    change j y ∈ U at he
    have hs : j y = c y := piecewise_eq_of_mem _ _ _ hy
    rw [hs] at he
    exact ⟨c y,he,c.left_inv hy⟩
  rw [he]
  exact c.open_source.measurableSet.inter (hj hu)

theorem Patch.integrable_pull (h : Patch z R) (hf : Continuous f) :
    IntegrableOn (f ∘ (ext z).symm) (disk z R) dV :=
  ((hf.comp_continuousOn ((continuousOn_extChartAt_symm z.val).mono h.target)).integrableOn_compact
    (compact_cap z R)).mono_set disk_subset

theorem Patch.jac_integrable (h : Patch z R) (D : SmoothInitialData M) (hf : Continuous f) :
    IntegrableOn (fun x => jac D z x * f ((ext z).symm x)) (disk z R) dV := by
  let J := fun x => Real.sqrt (BoundaryPoint.metricInBoundaryCoordinates z D x).det
  have hc : ContinuousOn J (cap z R) :=
    Real.continuous_sqrt.comp_continuousOn
      ((continuous_id.matrix_det : Continuous fun m : CovariantTensor => m.det).comp_continuousOn
        ((BoundaryPoint.metricInBoundaryCoordinates_continuousOn z D).mono h.target))
  have hp : ContinuousOn (f ∘ (ext z).symm) (cap z R) :=
    hf.comp_continuousOn ((continuousOn_extChartAt_symm z.val).mono h.target)
  apply (((hc.mul hp).integrableOn_compact (μ:=dV) (compact_cap z R)).mono_set disk_subset).congr
  filter_upwards [ae_restrict_mem (open_disk z R).measurableSet] with x hx
  have hj : jac D z x = J x := by
    unfold J
    rw [BoundaryPoint.metricInBoundaryCoordinates_eq_interior z D (h.interior hx)]
    rfl
  rw [hj]
  rfl

theorem Patch.integral (h : Patch z R) (D : SmoothInitialData M) (hu : MeasurableSet U)
    (hs : U ⊆ disk z R) (hf : Continuous f) (hn : ∀ y, 0 ≤ f y) :
    (∫ y in (ext z).symm '' U, f y ∂D.volume) =
      ∫ x in U, jac D z x * f ((ext z).symm x) := by
  let c := ch z
  let W := (ext z).symm '' U
  have hW : W ⊆ c.chart.source := image_subset_iff.mpr fun _ hx =>
    c.chart.map_target (h.interior (hs hx))
  have he : c.chart '' W = U := c.chart.image_symm_image_of_subset_target (hs.trans h.interior)
  have hk := (D.continuous_integrableOn_compact hf h.compact).mono_set
    (show W ⊆ region z R from image_mono (hs.trans disk_subset))
  have hj : IntegrableOn (fun x => c.volumeDensity D x * f ((ext z).symm x)) U dV :=
    (h.jac_integrable D hf).mono_set hs
  apply (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg hn)
    (integral_nonneg fun x => mul_nonneg (c.volumeDensity_nonneg D x) (hn _))).mp
  rw [ofReal_integral_eq_lintegral_ofReal hk (Eventually.of_forall hn),
    ofReal_integral_eq_lintegral_ofReal hj (Eventually.of_forall fun x =>
      mul_nonneg (c.volumeDensity_nonneg D x) (hn _)),
    BrayHalf.Slice.volume_chart_lintegral (c:=c) (g:=fun y => ENNReal.ofReal (f y)) D
      (fun _ h => interiorEuclideanChart_source_subset_interior z.val h)
      (h.image_meas hu hs) hW (ENNReal.continuous_ofReal.comp hf),he]
  refine setLIntegral_congr_fun hu fun x hx => ?_
  rw [ENNReal.ofReal_mul (c.volumeDensity_nonneg D x)]
  rfl

theorem Bounds.integral_comparison (h : Bounds D z R A) (hu : MeasurableSet U)
    (hs : U ⊆ disk z R) (hf : Continuous f) (hn : ∀ y, 0 ≤ f y) :
    (∫ y in (ext z).symm '' U, f y ∂D.volume) ≤ A * ∫ x in U, f ((ext z).symm x) ∧
    (∫ x in U, f ((ext z).symm x)) ≤ A * ∫ y in (ext z).symm '' U, f y ∂D.volume := by
  rw [h.patch.integral D hu hs hf hn,← integral_const_mul,← integral_const_mul]
  have hi := (h.patch.integrable_pull hf).mono_set hs
  have hj := (h.patch.jac_integrable D hf).mono_set hs
  constructor
  · exact setIntegral_mono_on hj (hi.const_mul A) hu
      fun x hx => mul_le_mul_of_nonneg_right (h.upper x (hs hx)) (hn _)
  apply setIntegral_mono_on hi (hj.const_mul A) hu
  intro x hx
  rw [← mul_assoc]
  exact le_mul_of_one_le_left (hn _) (h.lower x (hs hx))

theorem Bounds.volume_comparison (h : Bounds D z R A) (hu : MeasurableSet U)
    (hs : U ⊆ disk z R) :
    D.volume.real ((ext z).symm '' U) ≤ A * (dV).real U ∧
    (dV).real U ≤ A * D.volume.real ((ext z).symm '' U) := by
  simpa only [setIntegral_const,smul_eq_mul,mul_one] using
    h.integral_comparison hu hs (show Continuous (fun _ : M => (1:ℝ)) from continuous_const)
      (fun _ => zero_le_one)

end Wall

end Minimum
end AMOuter
end JSPPenrose.FixedProfileJet.ExhaustionData
