import JSPPenrose.ChartFluxEquation
import JSPPenrose.WeakDivergenceCutoffEnergy

/-! Energy data for a nonzero translation of a classical first derivative. Only a uniform bound is used on the source. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
namespace JSPPenrose.CompactFlatHessian
open MeasureTheory Metric Filter Set
open EllipticPdes.Sobolev EllipticPdes.Regularity JSPPenrose.NonlinearEvans
open scoped Topology ContDiff RealInnerProductSpace ENNReal NNReal Matrix.Norms.Elementwise

structure ShiftFluxEstimate (D : Set SpatialPoint) (ell mb F P : ℝ)
    (u : SpatialPoint → ℝ) (J : SpatialPoint → SpatialPoint → SpatialPoint) (i : SpatialIndex) (t : ℝ) where
  graph : H1amb D
  sobolev : graph ∈ W12 D
  gradient_eq : vectorOfClasses (fun j => graph j.succ) =ᵐ[volume.restrict D] shiftSlope u i t
  value : ∀ᵐ x ∂volume.restrict D, |graph 0 x| ≤ P
  A : SpatialPoint → SpatialPoint →L[ℝ] SpatialPoint
  coer : ∀ᵐ x ∂volume.restrict D, ∀ v, ell * ‖v‖ ^ 2 ≤ inner ℝ (A x v) v
  bound : ∀ᵐ x ∂volume.restrict D, ‖A x‖ ≤ 3 * mb
  flux : Lp SpatialPoint 2 (volume.restrict D)
  forcing : Lp SpatialPoint 2 (volume.restrict D)
  load : ∀ᵐ x ∂volume.restrict D, ‖forcing x‖ ≤ F
  realizes : flux =ᵐ[volume.restrict D] fun x =>
    A x (vectorOfClasses (fun j => graph j.succ) x) - forcing x
  secant : ∀ᵐ x ∂volume.restrict D, flux x + forcing x =
    t⁻¹ • (J (x + hshift i t) (gradient u (x + hshift i t)) - J (x + hshift i t) (gradient u x))
  equation : ∀ test : H01 D, inner ℝ flux (vectorOfClasses (fun j => (test : H1amb D) j.succ)) = 0

variable {p : SpatialPoint} {R ell mb sp S P : ℝ}
    {u : SpatialPoint → ℝ} {J : SpatialPoint → SpatialPoint → SpatialPoint}

theorem ChartFluxEquation.shift (E : ChartFluxEquation p R ell mb sp S P u J)
    (hl : 0 < ell) (hm : ell ≤ mb) (hs : 0 ≤ sp) (hf : 0 ≤ S) (hg : 0 ≤ P)
    (D : Set SpatialPoint) (hd : IsOpen D) [IsFiniteMeasure (volume.restrict D)]
    (sub : D ⊆ ball p R) (i : SpatialIndex) (t : ℝ) (ht : t ≠ 0)
    (inside : ∀ x ∈ D, x + hshift i t ∈ ball p R) :
    Nonempty (ShiftFluxEstimate D ell mb (sp*P + S) P u J i t) := by
  let V := vectorOfClasses (fun j => E.graph j.succ)
  have bv : ∀ᵐ x ∂volume.restrict D, ‖V x‖ ≤ P := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset sub E.gradient_ae,
      ae_restrict_mem hd.measurableSet] with x h hx
    change V x = _ at h
    rw [h]
    exact E.slope x (sub hx)
  obtain ⟨lp,_⟩ := gradient_six_norm_bound_of_ae_bound D _
    ((Lp.memLp V).mono_measure (Measure.restrict_mono sub le_rfl)).aestronglyMeasurable P hg bv
  have spatial (x : SpatialPoint) (hx : x ∈ D) :
      ‖J (x + hshift i t) (V x) - J x (V x)‖ ≤ sp * |t| * ‖V x‖ := by
    have h := E.spatial _ (ball_subset_closedBall (inside x hx)) x
      (ball_subset_closedBall (sub hx)) (V x)
    simpa only [add_sub_cancel_left,hshift,norm_smul,Real.norm_eq_abs,
      EuclideanSpace.single,PiLp.norm_single,norm_one,mul_one] using h
  obtain ⟨hw,_,coer,bound,f,j,_,hf',hj,weak⟩ := translated_elliptic_weak_model isOpen_ball hd sub
    E.graph E.sobolev J E.measurable E.flux E.realizes E.source E.measurable_source S E.load
    E.equation i t ht inside ell mb sp hl (hl.le.trans hm) hm
    (fun x hx => E.coercive _ (ball_subset_closedBall (inside x hx)))
    (fun x hx => E.lipschitz _ (ball_subset_closedBall (inside x hx))) spatial lp
  let g := interiorDifferenceGraph isOpen_ball.measurableSet hd.measurableSet i t E.graph
  let A := translatedSecantMatrix ell J V (hshift i t)
  have he : ∀ᵐ x ∂volume, x ∈ ball p R → V x = gradient u x :=
    (ae_restrict_iff' isOpen_ball.measurableSet).mp E.gradient_ae
  have hv := interiorDifferenceGraph_gradient_ae isOpen_ball.measurableSet hd.measurableSet
    sub i t inside E.graph
  have val := interior_difference_bound_of_C1_representative _ D isOpen_ball hd.measurableSet sub
    (convex_ball p R) E.graph u E.regular E.value P hg E.slope i t ht inside
  refine ⟨g,hw,?_,val,A,coer,bound,j,f,?_,hj,?_,weak⟩
  · filter_upwards [hv,ae_restrict_of_ae he,ae_restrict_of_ae (ae_comp_add_right (hshift i t) he),
      ae_restrict_mem hd.measurableSet] with x h h0 h1 hx
    change vectorOfClasses (fun j => g j.succ) x = t⁻¹ • (V (x + hshift i t) - V x) at h
    rw [h,h0 (sub hx),h1 (inside x hx)]
    rfl
  · have truncated (x : SpatialPoint) : |(ball p R).indicator E.source x| ≤ S := by
      by_cases h : x ∈ ball p R
      · rw [indicator_of_mem h]; exact E.load x
      rw [indicator_of_notMem h,abs_zero]
      exact hf
    filter_upwards [hf',bv,ae_restrict_mem hd.measurableSet] with x h b hx
    rw [h]
    apply (norm_sub_le _ _).trans
    rw [norm_neg,norm_smul,Real.norm_eq_abs,EuclideanSpace.single,PiLp.norm_single,norm_one,mul_one]
    exact add_le_add ((translatedSpatialError_norm_le J V (hshift i t) x t ht sp (spatial x hx)).trans
      (mul_le_mul_of_nonneg_left b hs)) (segmentSourceAverage_abs_le truncated i t x)
  · filter_upwards [hj,hv,ae_restrict_of_ae he,ae_restrict_of_ae (ae_comp_add_right (hshift i t) he),
      ae_restrict_mem hd.measurableSet] with x h v h0 h1 hx
    change j x = A x (vectorOfClasses (fun j => g j.succ) x) - f x at h
    change vectorOfClasses (fun j => g j.succ) x = t⁻¹ • (V (x + hshift i t) - V x) at v
    rw [h,sub_add_cancel,v,map_smul]
    dsimp only [A,translatedSecantMatrix]
    rw [secantEllipticOperator_apply_difference _ _ _ (fun z => by rw [sub_eq_zero.mp z,sub_self]),
      h0 (sub hx),h1 (inside x hx)]

end JSPPenrose.CompactFlatHessian
