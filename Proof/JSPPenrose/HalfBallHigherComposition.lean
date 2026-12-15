module

public import JSPPenrose.HalfBallHigherProduct

/-!
Composition with a smooth scalar map preserves every integer Sobolev
order at least two on smaller upper half-balls, when the input takes its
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

namespace JSPPenrose.HalfBallSobolevAlgebra

open EllipticPdes.Sobolev EllipticPdes.Regularity EllipticPdes.Embedding
open JSPPenrose.NeumannReflection JSPPenrose.HalfBallHigherEmbedding
open JSPPenrose.WeakRegularizedSource

private theorem representative_values_in_closed
    (normal : SpatialIndex) (base : SpatialPoint) (radius : ℝ)
    {function representative : SpatialPoint → ℝ}
    {closed : Set ℝ} (hclosed : IsClosed closed)
    (hcontinuous : ContinuousOn representative (openUpperHalfBall normal base radius))
    (hrepresentative : representative =ᵐ[volume.restrict (openUpperHalfBall normal base radius)] function)
    (hvalues : ∀ᵐ point ∂volume.restrict (openUpperHalfBall normal base radius), function point ∈ closed) :
    ∀ point ∈ openUpperHalfBall normal base radius, representative point ∈ closed := by
  have hae : ∀ᵐ point ∂volume.restrict (openUpperHalfBall normal base radius),
      representative point ∈ closed := by
    filter_upwards [hrepresentative, hvalues] with point hr hv
    rwa [hr]
  let distance : SpatialPoint → ℝ := fun point => infDist (representative point) closed
  have hdistance : distance =ᵐ[volume.restrict (openUpperHalfBall normal base radius)] (fun _ => 0) := by
    filter_upwards [hae] with point hp
    exact infDist_zero_of_mem hp
  have hcontinuousDistance : ContinuousOn distance (openUpperHalfBall normal base radius) :=
    (continuous_infDist_pt closed).comp_continuousOn hcontinuous
  have hequal := MeasureTheory.Measure.eqOn_open_of_ae_eq hdistance
    (isOpen_openUpperHalfBall normal base radius) hcontinuousDistance continuousOn_const
  intro point hp
  have hnonempty : closed.Nonempty := by
    by_contra hempty
    have hemptySet : closed = ∅ := Set.not_nonempty_iff_eq_empty.mp hempty
    have hnull : volume (openUpperHalfBall normal base radius) = 0 := by
      have hfalse : ∀ᵐ point ∂volume.restrict (openUpperHalfBall normal base radius), False := by
        simpa only [hemptySet, Set.mem_empty_iff_false] using hae
      have hmeasure : (volume.restrict (openUpperHalfBall normal base radius)) Set.univ = 0 := by
        have h := hfalse
        rw [ae_iff] at h
        simpa only [not_false_eq_true, Set.ofPred_true] using h
      simpa only [Measure.restrict_apply_univ] using hmeasure
    exact ((isOpen_openUpperHalfBall normal base radius).measure_ne_zero volume ⟨point, hp⟩) hnull
  exact (hclosed.mem_iff_infDist_zero hnonempty).mpr (hequal hp)


private theorem hasWeakGradOn_composition
    (normal : SpatialIndex) (base : SpatialPoint) (radius : ℝ)
    (representative : SpatialPoint → ℝ)
    (scalarMap : ℝ → ℝ) (domain : Set ℝ) (hdomain : IsOpen domain)
    (hsmooth : ContDiffOn ℝ ∞ scalarMap domain)
    (hrepresentative : ∀ point ∈ ball base radius ∩ closedUpperHalfSpace normal,
      ContDiffWithinAt ℝ 1 representative (closedUpperHalfSpace normal) point)
    (hvalues : ∀ point ∈ openUpperHalfBall normal base radius, representative point ∈ domain) :
    HasWeakGradOn (openUpperHalfBall normal base radius) (fun point => scalarMap (representative point))
      (fun index point => deriv scalarMap (representative point) * withinPartial normal index representative point) := by
  have hopen := isOpen_openUpperHalfBall normal base radius
  have hrep : ContDiffOn ℝ 1 representative (openUpperHalfBall normal base radius) := by
    intro point hp
    exact ((hrepresentative point ⟨hp.1, (show 0 < point normal from hp.2).le⟩).contDiffAt
      (closedUpperHalfSpace_mem_nhds normal (show 0 < point normal from hp.2))).contDiffWithinAt
  have hcompose : ContDiffOn ℝ 1 (fun point => scalarMap (representative point))
      (openUpperHalfBall normal base radius) :=
    (hsmooth.of_le (by simp)).comp hrep hvalues
  have hweak := hasWeakGradOn_of_coordinate_contDiffOn hopen hcompose
  apply hweak.congr_ae EventuallyEq.rfl
  intro index
  filter_upwards [ae_restrict_mem hopen.measurableSet] with point hp
  have hrepAt := (hrep point hp).contDiffAt (hopen.mem_nhds hp)
  have hmapAt := (hsmooth (representative point) (hvalues point hp)).contDiffAt
    (hdomain.mem_nhds (hvalues point hp))
  have hchain := (hmapAt.differentiableAt (by simp)).hasDerivAt.comp_hasFDerivAt point
    (hrepAt.differentiableAt (by norm_num)).hasFDerivAt
  change fderiv ℝ (scalarMap ∘ representative) point
    (EuclideanSpace.single index 1) = _
  rw [hchain.fderiv]
  rw [withinPartial_eq_partialDerivative normal index representative (show 0 < point normal from hp.2)]
  simp only [ContinuousLinearMap.smul_apply, smul_eq_mul, JSPPenrose.NeumannReflection.partialDerivative]

set_option backward.isDefEq.respectTransparency true in
set_option maxHeartbeats 800000 in
/-- Compact-range smooth composition preserves local H^k, k at least two. -/
theorem composition_of_halfBall_Hk (order : ℕ)
    (normal : SpatialIndex) (base : SpatialPoint) (hbase : base normal = 0)
    {radius outerRadius : ℝ} (hradius : 0 < radius) (hradii : radius < outerRadius)
    (value : L2D (openUpperHalfBall normal base outerRadius))
    (family : HasIteratedWeakDerivOn (openUpperHalfBall normal base outerRadius) (order + 2) value)
    (scalarMap : ℝ → ℝ) {lower upper : ℝ} {domain : Set ℝ}
    (hdomain : IsOpen domain) (hinterval : Icc lower upper ⊆ domain)
    (hsmooth : ContDiffOn ℝ ∞ scalarMap domain)
    (hvalues : ∀ᵐ point ∂volume.restrict (openUpperHalfBall normal base outerRadius),
      value point ∈ Icc lower upper) :
    ∃ composed : L2D (openUpperHalfBall normal base radius),
      composed =ᵐ[volume.restrict (openUpperHalfBall normal base radius)]
        (fun point => scalarMap (value point)) ∧
      Nonempty (HasIteratedWeakDerivOn (openUpperHalfBall normal base radius) (order + 2) composed) := by
  induction order generalizing radius outerRadius value scalarMap with
  | zero =>
    let region := openUpperHalfBall normal base radius
    let : IsFiniteMeasure (volume.restrict region) := ⟨by
      rw [Measure.restrict_apply_univ]
      exact (measure_mono (show region ⊆ closedBall base radius from
        inter_subset_left.trans ball_subset_closedBall)).trans_lt (isCompact_closedBall base radius).measure_lt_top⟩
    obtain ⟨data⟩ := scalarH2Data_of_halfBall_H2 normal base hbase hradius hradii value family
    have hrestricted : ∀ᵐ point ∂volume.restrict region, value point ∈ Icc lower upper :=
      ae_restrict_of_ae_restrict_of_subset
        (inter_subset_inter_left _ (ball_subset_ball hradii.le)) hvalues
    obtain ⟨hcomposed, hvalueL2, hfirstL6, hsecond⟩ := compact_C2_weak_chain data.weak_derivative
      (memLp_gradCLM_of_forall (by norm_num) data.derivative_six).1
      (fun direction point => ∑ index : SpatialIndex, direction index • data.secondDerivative index point)
      (by
        intro direction
        have h := EllipticPdes.HasWeakFDerivOn.sum (E := SpatialPoint) (F := ℝ)
          (Ω := (⟨region, isOpen_openUpperHalfBall normal base radius⟩ : TopologicalSpace.Opens SpatialPoint))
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
    let composedData : ScalarH2Data region (isOpen_openUpperHalfBall normal base radius)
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
        have h := (hsecond (spatialDirection index)).1
        rw [hsecondField] at h
        simpa only [spatialDirection, gradCLM_apply_single, derivative] using h
      second_two := by
        intro index
        have h := (hsecond (spatialDirection index)).2
        rw [hsecondField] at h
        simpa only [TopologicalSpace.Opens.coe_mk] using h
    }
    obtain ⟨hmem, derivatives, _bound, _hnonnegative, _hbound⟩ := exists_iterated_H2_of_scalarH2Data
      region (isOpen_openUpperHalfBall normal base radius) (fun point => scalarMap (value point)) composedData
    exact ⟨hmem.toLp _, hmem.coeFn_toLp, ⟨derivatives⟩⟩
  | succ order ih =>
    let middle := (radius + outerRadius) / 2
    have hmiddle : radius < middle := by dsimp only [middle]; linarith
    have hmiddleOuter : middle < outerRadius := by dsimp only [middle]; linarith
    have hmiddlePositive : 0 < middle := hradius.trans hmiddle
    have hsmall : openUpperHalfBall normal base radius ⊆ openUpperHalfBall normal base middle :=
      inter_subset_inter_left _ (ball_subset_ball hmiddle.le)
    have houter : openUpperHalfBall normal base middle ⊆ openUpperHalfBall normal base outerRadius :=
      inter_subset_inter_left _ (ball_subset_ball hmiddleOuter.le)
    let restrict : L2D (openUpperHalfBall normal base outerRadius) → L2D (openUpperHalfBall normal base middle) :=
      fun input => restrictL2 (Ω := openUpperHalfBall normal base middle)
        (extendL2 (isOpen_openUpperHalfBall normal base outerRadius).measurableSet input)
    have hrestrict (input : L2D (openUpperHalfBall normal base outerRadius)) :
        (restrict input : SpatialPoint → ℝ) =ᵐ[volume.restrict (openUpperHalfBall normal base middle)] input :=
      coeFn_restrictL2_extendL2_of_subset (isOpen_openUpperHalfBall normal base outerRadius).measurableSet
        (isOpen_openUpperHalfBall normal base middle).measurableSet houter input
    obtain ⟨representative, hC1, hrep, hpartial⟩ := c1_representative_of_family normal base hbase
      hmiddlePositive hmiddleOuter value (family.mono (by omega))
    have hrepValues : ∀ point ∈ openUpperHalfBall normal base middle, representative point ∈ Icc lower upper :=
      representative_values_in_closed normal base middle isClosed_Icc
        (fun point hp => (hC1 point ⟨hp.1, (show 0 < point normal from hp.2).le⟩).continuousWithinAt.mono
          (show openUpperHalfBall normal base middle ⊆ closedUpperHalfSpace normal from
            fun point h => by
              change 0 ≤ point normal
              exact (show 0 < point normal from h.2).le)) hrep
        (ae_restrict_of_ae_restrict_of_subset houter hvalues)
    have hfamilyMiddle := (family.mono (show order + 2 ≤ order + 1 + 2 by omega)).restrict
      (isOpen_openUpperHalfBall normal base outerRadius).measurableSet
      (isOpen_openUpperHalfBall normal base middle).measurableSet houter
    have hvaluesMiddle : ∀ᵐ point ∂volume.restrict (openUpperHalfBall normal base middle),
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
      (isOpen_openUpperHalfBall normal base outerRadius).measurableSet
      (isOpen_openUpperHalfBall normal base middle).measurableSet houter
    have hproducts (index : SpatialIndex) := product_of_halfBall_Hk order normal base hbase hradius hmiddle
      derivativeCoefficient (restrict (family.D [index]))
      (Classical.choice hcoefficientRegular) (hderivativeFamily index)
    choose derivative hderivative hderivativeRegular using hproducts
    have hclassical := hasWeakGradOn_composition normal base middle representative scalarMap
      domain hdomain hsmooth hC1 (fun point hp => hinterval (hrepValues point hp))
    have hvalueRep : composed =ᵐ[volume.restrict (openUpperHalfBall normal base radius)]
        (fun point => scalarMap (value point)) := by
      filter_upwards [hcomposed, ae_restrict_of_ae_restrict_of_subset hsmall (hrestrict value)]
        with point hc hv
      rw [hc, hv]
    have hweak : HasWeakGradOn (openUpperHalfBall normal base radius) composed (fun index => derivative index) := by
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
        HasWeakDerivOn (openUpperHalfBall normal base radius) index composed (derivative index) := by
      intro test htest hsupport htarget
      exact hweak test htest hsupport htarget index
    exact ⟨composed, hvalueRep,
      ⟨HasIteratedWeakDerivOn.ofDeriv hweakDerivative (fun index => Classical.choice (hderivativeRegular index))⟩⟩

end JSPPenrose.HalfBallSobolevAlgebra
