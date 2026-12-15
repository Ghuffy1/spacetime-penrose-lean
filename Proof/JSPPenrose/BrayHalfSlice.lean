import JSPPenrose.BrayHalfSliceTools
import JSPPenrose.CoordinateNormalFlux
import JSPPenrose.LocalCoordinateIntegral

/-! Fubini for the spatial coordinates and the area of arbitrary measurable slice patches. -/
noncomputable section
namespace JSPPenrose.BrayHalf
open MeasureTheory Filter Set Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold
open scoped ContDiff Manifold

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  {D : SmoothInitialData M} {Ω : Set M} {f : M → ℝ}

local instance : MeasurableSpace M := borel M
local instance : BorelSpace M := ⟨rfl⟩
open scoped Matrix.Norms.Elementwise

namespace Slice

theorem split_volume :
    MeasurePreserving (fun p : ℝ × SurfacePoint => FlatSlice.parametrization p.1 p.2)
      volume volume := by
  have h₁ : MeasurePreserving (Prod.map id (@WithLp.ofLp 2 (Fin 2 → ℝ)))
      (volume : Measure (ℝ × SurfacePoint)) volume :=
    (MeasurePreserving.id (volume : Measure ℝ)).prod (PiLp.volume_preserving_ofLp _)
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).symm
  have h₂ : MeasurePreserving e volume volume :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).symm _
  have h := (PiLp.volume_preserving_toLp (Fin 3)).comp (h₂.comp h₁)
  convert h using 1
  funext p
  simp only [Function.comp_apply,e,MeasurableEquiv.piFinSuccAbove_symm_apply,
    Fin.insertNthEquiv,Equiv.coe_fn_mk,Prod.map_fst,Prod.map_snd,id_eq,Fin.insertNth_zero']
  rfl

theorem fubini {w : SpatialPoint → ℝ≥0∞} (hw : Measurable w) :
    Measurable (fun t => ∫⁻ y, w (FlatSlice.parametrization t y)) ∧
    (∫⁻ t, ∫⁻ y, w (FlatSlice.parametrization t y)) = ∫⁻ z, w z := by
  have h := hw.comp split_volume.measurable
  refine ⟨h.lintegral_prod_right',?_⟩
  exact (lintegral_prod _ h.aemeasurable).symm.trans (split_volume.lintegral_comp hw)

variable {c : SmoothCoordinateChart M} {W : Set M}

omit [T2Space M] in
theorem measurable_image (hW : MeasurableSet W) (hsub : W ⊆ c.chart.source) :
    MeasurableSet (c.chart '' W) := by
  classical
  let j := c.chart.target.piecewise c.chart.symm (fun _ => c.chart.symm 0)
  have hj : Measurable j := c.chart.symm.continuousOn.measurable_piecewise
    continuousOn_const c.chart.open_target.measurableSet
  have he : c.chart '' W = c.chart.target ∩ j ⁻¹' W := by
    ext z
    constructor
    · rintro ⟨x,hx,rfl⟩
      refine ⟨c.chart.map_source (hsub hx),?_⟩
      simpa only [j,mem_preimage,piecewise_eq_of_mem _ _ _ (c.chart.map_source (hsub hx)),
        c.chart.left_inv (hsub hx)] using hx
    · rintro ⟨hz,h⟩
      change j z ∈ W at h
      rw [show j z = c.chart.symm z from piecewise_eq_of_mem _ _ _ hz] at h
      exact ⟨_,h,c.chart.right_inv hz⟩
  rw [he]
  exact c.chart.open_target.measurableSet.inter (hj hW)

def density (D : SmoothInitialData M) (c : SmoothCoordinateChart M)
    (z : SpatialPoint) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.sqrt (tangentialMetric (c.metricInCoordinates D z)).det)

omit [T2Space M] in
theorem measurable_density (D : SmoothInitialData M) {V : Set SpatialPoint}
    (hV : MeasurableSet V) (hsub : V ⊆ c.chart.target) :
    Measurable (V.indicator (density D c)) := by
  classical
  have h : ContinuousOn (density D c) V := by
    have ht : Continuous (fun G : CovariantTensor => ENNReal.ofReal (Real.sqrt
        (tangentialMetric G).det)) := by
      apply ENNReal.continuous_ofReal.comp
      apply Real.continuous_sqrt.comp
      apply Continuous.matrix_det
      exact continuous_pi fun i => continuous_pi fun j =>
        (continuous_apply j.succ).comp (continuous_apply i.succ)
    exact ht.comp_continuousOn (fun z hz =>
      (c.metricInCoordinates_contDiffAt D (hsub hz)).continuousAt.continuousWithinAt)
  exact h.measurable_piecewise continuousOn_const hV

theorem on_level (D : SmoothInitialData M) (hW : MeasurableSet W)
    (hsub : W ⊆ c.chart.source)
    (hc : ∀ x ∈ c.chart.source, c.chart x 0 = f x) (t : ℝ) :
    D.surfaceAreaMeasure (W ∩ {x | f x = t}) =
      ∫⁻ y, (c.chart '' W).indicator (density D c) (FlatSlice.parametrization t y) := by
  let V := c.chart '' W
  let j := FlatSlice.parametrization t
  let B := j ⁻¹' V
  have hm : MeasurableSet B :=
    (FlatSlice.contDiff t).continuous.measurable (measurable_image hW hsub)
  have hs : B ⊆ c.braySliceDomain t := by
    rintro y ⟨x,hx,he⟩
    change j y ∈ c.chart.target
    rw [← he]
    exact c.chart.map_source (hsub hx)
  have heq : W ∩ {x | f x = t} = c.braySliceParametrization t '' B := by
    ext x
    constructor
    · rintro ⟨hx,hf⟩
      let y := BoundaryModel.projection (c.chart x)
      have hy : j y = c.chart x := by
        have he : t = c.chart x 0 := (hc _ (hsub hx)).trans hf |>.symm
        change FlatSlice.parametrization t y = _
        rw [he]
        exact BoundaryModel.split.apply_symm_apply _
      refine ⟨y,⟨x,hx,hy.symm⟩,?_⟩
      change c.chart.symm (j y) = x
      rw [hy,c.chart.left_inv (hsub hx)]
    · rintro ⟨y,⟨z,hz,he⟩,rfl⟩
      have hx : c.braySliceParametrization t y = z := by
        change c.chart.symm (j y) = z
        rw [← he,c.chart.left_inv (hsub hz)]
      rw [hx]
      exact ⟨hz,(hc _ (hsub hz)).symm.trans (congrArg (fun v : SpatialPoint => v 0) he)⟩
  rw [heq,D.parametric_surface_area_of_embedding _ _ (c.isOpen_braySliceDomain t)
    ((c.braySliceParametrization_smooth t).of_le (by simp))
    (fun _ hy => c.braySliceParametrization_differential_injective t hy)
    (c.braySliceParametrization_isEmbedding t) hm hs]
  have he : (fun y => V.indicator (density D c) (j y)) =
      B.indicator (fun y => density D c (j y)) := rfl
  rw [he,lintegral_indicator hm]
  apply setLIntegral_congr_fun hm
  intro y hy
  dsimp only
  rw [c.braySliceParametrization_areaDensity D t (hs hy)]
  rfl

end Slice

end JSPPenrose.BrayHalf

