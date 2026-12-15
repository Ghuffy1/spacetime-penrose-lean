module

public import JSPPenrose.InteriorHigherProduct

/-!
Composition with a smooth scalar map preserves every integer Sobolev
order at least two on smaller balls, when the input takes its
values almost everywhere in a fixed compact interval contained in the
map's open domain. The chain rule is proved using local C1
representatives; the preceding product theorem handles the derivative
of the composition at each induction step.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section

open Filter MeasureTheory Metric Set
open scoped BigOperators Topology ContDiff NNReal ENNReal

namespace JSPPenrose.InteriorSobolevAlgebra

open EllipticPdes.Sobolev EllipticPdes.Regularity EllipticPdes.Embedding

open JSPPenrose.WeakRegularizedSource

private theorem representative_values_in_closed
    (base : SpatialPoint) (radius : ℝ)
    {function representative : SpatialPoint → ℝ}
    {closed : Set ℝ} (hclosed : IsClosed closed)
    (hcontinuous : ContinuousOn representative (ball base radius))
    (hrepresentative : representative =ᵐ[volume.restrict (ball base radius)] function)
    (hvalues : ∀ᵐ point ∂volume.restrict (ball base radius), function point ∈ closed) :
    ∀ point ∈ ball base radius, representative point ∈ closed := by
  have hae : ∀ᵐ point ∂volume.restrict (ball base radius),
      representative point ∈ closed := by
    filter_upwards [hrepresentative, hvalues] with point hr hv
    rwa [hr]
  let distance : SpatialPoint → ℝ := fun point => infDist (representative point) closed
  have hdistance : distance =ᵐ[volume.restrict (ball base radius)] (fun _ => 0) := by
    filter_upwards [hae] with point hp
    exact infDist_zero_of_mem hp
  have hcontinuousDistance : ContinuousOn distance (ball base radius) :=
    (continuous_infDist_pt closed).comp_continuousOn hcontinuous
  have hequal := MeasureTheory.Measure.eqOn_open_of_ae_eq hdistance
    (isOpen_ball) hcontinuousDistance continuousOn_const
  intro point hp
  have hnonempty : closed.Nonempty := by
    by_contra hempty
    have hemptySet : closed = ∅ := Set.not_nonempty_iff_eq_empty.mp hempty
    have hnull : volume (ball base radius) = 0 := by
      have hfalse : ∀ᵐ point ∂volume.restrict (ball base radius), False := by
        simpa only [hemptySet, Set.mem_empty_iff_false] using hae
      have hmeasure : (volume.restrict (ball base radius)) Set.univ = 0 := by
        have h := hfalse
        rw [ae_iff] at h
        simpa only [not_false_eq_true, Set.ofPred_true] using h
      simpa only [Measure.restrict_apply_univ] using hmeasure
    exact ((isOpen_ball).measure_ne_zero volume ⟨point, hp⟩) hnull
  exact (hclosed.mem_iff_infDist_zero hnonempty).mpr (hequal hp)


private theorem hasWeakGradOn_composition
    (base : SpatialPoint) (radius : ℝ)
    (representative : SpatialPoint → ℝ)
    (scalarMap : ℝ → ℝ) (domain : Set ℝ) (hdomain : IsOpen domain)
    (hsmooth : ContDiffOn ℝ ∞ scalarMap domain)
    (hrepresentative : ContDiffOn ℝ 1 representative (ball base radius))
    (hvalues : ∀ point ∈ ball base radius, representative point ∈ domain) :
    HasWeakGradOn (ball base radius) (fun point => scalarMap (representative point))
      (fun index point => deriv scalarMap (representative point) * partialD index representative point) := by
  have hcompose : ContDiffOn ℝ 1 (fun point => scalarMap (representative point)) (ball base radius) :=
    (hsmooth.of_le (by simp)).comp hrepresentative hvalues
  have hweak := hasWeakGradOn_of_coordinate_contDiffOn isOpen_ball hcompose
  apply hweak.congr_ae EventuallyEq.rfl
  intro index
  filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with point hp
  have hrepAt := hrepresentative.contDiffAt (isOpen_ball.mem_nhds hp)
  have hmapAt := (hsmooth (representative point) (hvalues point hp)).contDiffAt
    (hdomain.mem_nhds (hvalues point hp))
  have hchain := (hmapAt.differentiableAt (by simp)).hasDerivAt.comp_hasFDerivAt point
    (hrepAt.differentiableAt (by norm_num)).hasFDerivAt
  change fderiv ℝ (scalarMap ∘ representative) point (EuclideanSpace.single index 1) = _
  rw [hchain.fderiv]
  simp only [ContinuousLinearMap.smul_apply, smul_eq_mul, partialD]

set_option backward.isDefEq.respectTransparency true in
set_option maxHeartbeats 800000 in
/-- Compact-range smooth composition preserves local H^k, k at least two. -/
theorem composition_of_ball_Hk (order : ℕ)
    (base : SpatialPoint)
    {radius outerRadius : ℝ} (hradius : 0 < radius) (hradii : radius < outerRadius)
    (value : L2D (ball base outerRadius))
    (family : HasIteratedWeakDerivOn (ball base outerRadius) (order + 2) value)
    (scalarMap : ℝ → ℝ) {lower upper : ℝ} {domain : Set ℝ}
    (hdomain : IsOpen domain) (hinterval : Icc lower upper ⊆ domain)
    (hsmooth : ContDiffOn ℝ ∞ scalarMap domain)
    (hvalues : ∀ᵐ point ∂volume.restrict (ball base outerRadius),
      value point ∈ Icc lower upper) :
    ∃ composed : L2D (ball base radius),
      composed =ᵐ[volume.restrict (ball base radius)]
        (fun point => scalarMap (value point)) ∧
      Nonempty (HasIteratedWeakDerivOn (ball base radius) (order + 2) composed) := by
  induction order generalizing radius outerRadius value scalarMap with
  | zero =>
    let region := ball base radius
    let : IsFiniteMeasure (volume.restrict region) := ⟨by
      rw [Measure.restrict_apply_univ]
      exact (measure_mono (show region ⊆ closedBall base radius from
        ball_subset_closedBall)).trans_lt (isCompact_closedBall base radius).measure_lt_top⟩
    obtain ⟨data⟩ := scalarH2Data_of_ball_H2 base hradius hradii value family
    have hrestricted : ∀ᵐ point ∂volume.restrict region, value point ∈ Icc lower upper :=
      ae_restrict_of_ae_restrict_of_subset
        (ball_subset_ball hradii.le) hvalues
    obtain ⟨hcomposed, hvalueL2, hfirstL6, hsecond⟩ := compact_C2_weak_chain data.weak_derivative
      (memLp_gradCLM_of_forall (by norm_num) data.derivative_six).1
      (fun direction point => ∑ index : SpatialIndex, direction index • data.secondDerivative index point)
      (by
        intro direction
        have h := EllipticPdes.HasWeakFDerivOn.sum (E := SpatialPoint) (F := ℝ)
          (Ω := (⟨region, isOpen_ball⟩ : TopologicalSpace.Opens SpatialPoint))
          (μ := volume) Finset.univ
          (fun index _ => (data.weak_second index).const_smul (direction index))
        refine h.congr_ae (Eventually.of_forall fun point => ?_) (Eventually.of_forall fun _ => rfl)
        simp only [gradCLM, Pi.smul_apply, Finset.sum_apply, _root_.sum_apply,
          _root_.smul_apply, smul_eq_mul]
        apply Finset.sum_congr rfl
        intro index _
        change direction index * data.derivative index point =
          data.derivative index point * direction index
        ring)
      (fun direction => memLp_finsetSum Finset.univ
        (fun index _ => (data.second_two index).const_smul (direction index)))
      isCompact_Icc hdomain hinterval hrestricted scalarMap (hsmooth.of_le (by simp))
    have hvalueTop : MemLp (fun point => scalarMap (value point)) ∞ (volume.restrict region) :=
      memLp_top_of_weak_compact_range hcomposed
        (isCompact_Icc.image_of_continuousOn (hsmooth.continuousOn.mono hinterval))
        (hrestricted.mono fun point hp => mem_image_of_mem scalarMap hp)
    let derivative (index : SpatialIndex) (point : SpatialPoint) :=
      deriv scalarMap (value point) * data.derivative index point
    have hgradientEqual : (fun point => deriv scalarMap (value point) • gradCLM data.derivative point) =
        gradCLM derivative := by
      funext point
      ext direction
      simp only [gradCLM, derivative, _root_.sum_apply, Finset.sum_apply, _root_.smul_apply,
        smul_eq_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro index _
      ring
    let second (index : SpatialIndex) (point : SpatialPoint) : SpatialPoint →L[ℝ] ℝ :=
      deriv scalarMap (value point) • data.secondDerivative index point +
        data.derivative index point • (deriv (deriv scalarMap) (value point) • gradCLM data.derivative point)
    have hsecondBasis (index : SpatialIndex) (point : SpatialPoint) :
        (∑ next : SpatialIndex, (spatialDirection index) next • data.secondDerivative next point) =
          data.secondDerivative index point := by
      simp [spatialDirection, PiLp.single_apply]
    have hsecondField (index : SpatialIndex) :
        (fun point => deriv scalarMap (value point) •
            (∑ next : SpatialIndex, (spatialDirection index) next • data.secondDerivative next point) +
          gradCLM data.derivative point (spatialDirection index) •
            (deriv (deriv scalarMap) (value point) • gradCLM data.derivative point)) = second index := by
      funext point
      rw [hsecondBasis]
      change deriv scalarMap (value point) • data.secondDerivative index point +
        gradCLM data.derivative point (EuclideanSpace.single index 1) • _ = _
      rw [gradCLM_apply_single]
    have hsecondWeak (index : SpatialIndex) := (hsecond (spatialDirection index)).1
    have hsecondMem (index : SpatialIndex) := (hsecond (spatialDirection index)).2
    let composedData : ScalarH2Data region (isOpen_ball)
        (fun point => scalarMap (value point)) := {
      derivative := derivative
      secondDerivative := second
      value_top := hvalueTop
      weak_derivative := by simpa only [hgradientEqual] using hcomposed
      derivative_six := by
        intro index
        have h := memLp_eval_clm hfirstL6 (spatialDirection index)
        simpa only [_root_.smul_apply, smul_eq_mul, gradCLM_apply_single, derivative,
          spatialDirection, TopologicalSpace.Opens.coe_mk] using h
      weak_second := by
        intro index
        have h := hsecondWeak index
        rw [hsecondField] at h
        simpa only [spatialDirection, gradCLM_apply_single, derivative] using h
      second_two := by
        intro index
        have h := hsecondMem index
        rw [hsecondField] at h
        simpa only [TopologicalSpace.Opens.coe_mk] using h
    }
    obtain ⟨hmem, derivatives, _bound, _hnonnegative, _hbound⟩ := exists_iterated_H2_of_scalarH2Data
      region (isOpen_ball) (fun point => scalarMap (value point)) composedData
    exact ⟨hmem.toLp _, hmem.coeFn_toLp, ⟨derivatives⟩⟩
  | succ order ih =>
    let middle := (radius + outerRadius) / 2
    have hmiddle : radius < middle := by dsimp only [middle]; linarith
    have hmiddleOuter : middle < outerRadius := by dsimp only [middle]; linarith
    have hmiddlePositive : 0 < middle := hradius.trans hmiddle
    have hsmall : ball base radius ⊆ ball base middle :=
      ball_subset_ball hmiddle.le
    have houter : ball base middle ⊆ ball base outerRadius :=
      ball_subset_ball hmiddleOuter.le
    let restrict : L2D (ball base outerRadius) → L2D (ball base middle) :=
      fun input => restrictL2 (Ω := ball base middle)
        (extendL2 (isOpen_ball).measurableSet input)
    have hrestrict (input : L2D (ball base outerRadius)) :
        (restrict input : SpatialPoint → ℝ) =ᵐ[volume.restrict (ball base middle)] input :=
      coeFn_restrictL2_extendL2_of_subset (isOpen_ball).measurableSet
        (isOpen_ball).measurableSet houter input
    obtain ⟨representative, hC1, hrep, hpartial⟩ := c1_representative_of_family base
      hmiddlePositive hmiddleOuter value (family.mono (by omega))
    have hrepValues : ∀ point ∈ ball base middle, representative point ∈ Icc lower upper :=
      representative_values_in_closed base middle isClosed_Icc
        hC1.continuousOn hrep
        (ae_restrict_of_ae_restrict_of_subset houter hvalues)
    have hfamilyMiddle := (family.mono (show order + 2 ≤ order + 1 + 2 by omega)).restrict
      (isOpen_ball).measurableSet
      (isOpen_ball).measurableSet houter
    have hvaluesMiddle : ∀ᵐ point ∂volume.restrict (ball base middle),
        restrict value point ∈ Icc lower upper := by
      filter_upwards [hrestrict value, ae_restrict_of_ae_restrict_of_subset houter hvalues] with point hr hv
      rwa [hr]
    obtain ⟨composed, hcomposed, _hcomposedLower⟩ := ih hradius hmiddle (restrict value) hfamilyMiddle
      scalarMap hsmooth hvaluesMiddle
    have hderivSmooth : ContDiffOn ℝ ∞ (deriv scalarMap) domain :=
      hsmooth.deriv_of_isOpen hdomain (by simp)
    obtain ⟨derivativeCoefficient, hcoefficient, hcoefficientRegular⟩ := ih hmiddlePositive hmiddleOuter value
      (family.mono (show order + 2 ≤ order + 1 + 2 by omega))
      (deriv scalarMap) hderivSmooth hvalues
    have hderivativeFamily (index : SpatialIndex) := (family.deriv index).restrict
      (isOpen_ball).measurableSet
      (isOpen_ball).measurableSet houter
    have hproducts (index : SpatialIndex) := product_of_ball_Hk order base hradius hmiddle
      derivativeCoefficient (restrict (family.D [index]))
      (Classical.choice hcoefficientRegular) (hderivativeFamily index)
    choose derivative hderivative hderivativeRegular using hproducts
    have hclassical := hasWeakGradOn_composition base middle representative scalarMap
      domain hdomain hsmooth hC1 (fun point hp => hinterval (hrepValues point hp))
    have hvalueRep : composed =ᵐ[volume.restrict (ball base radius)]
        (fun point => scalarMap (value point)) := by
      filter_upwards [hcomposed, ae_restrict_of_ae_restrict_of_subset hsmall (hrestrict value)]
        with point hc hv
      rw [hc, hv]
    have hweak : HasWeakGradOn (ball base radius) composed (fun index => derivative index) := by
      apply (hclassical.mono hsmall).congr_ae
      · filter_upwards [hvalueRep, ae_restrict_of_ae_restrict_of_subset hsmall hrep] with point hc hv
        rw [hc, hv]
      · intro index
        filter_upwards [hderivative index, ae_restrict_of_ae_restrict_of_subset hsmall hcoefficient,
          ae_restrict_of_ae_restrict_of_subset hsmall (hrestrict (family.D [index])),
          ae_restrict_of_ae_restrict_of_subset hsmall hrep,
          ae_restrict_of_ae_restrict_of_subset hsmall (hpartial index)]
          with point hd hc hv hr hp
        rw [hd, hc, hv, hr, hp]
        rfl
    have hweakDerivative (index : SpatialIndex) :
        HasWeakDerivOn (ball base radius) index composed (derivative index) := by
      intro test htest hsupport htarget
      exact hweak test htest hsupport htarget index
    exact ⟨composed, hvalueRep,
      ⟨HasIteratedWeakDerivOn.ofDeriv hweakDerivative (fun index => Classical.choice (hderivativeRegular index))⟩⟩

end JSPPenrose.InteriorSobolevAlgebra
