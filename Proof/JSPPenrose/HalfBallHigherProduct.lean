module

public import JSPPenrose.HalfBallH2Algebra
public import JSPPenrose.HalfBallWeakH3C1

/-!
For H3 or higher scalar classes, the first weak product rule can be
proved using their genuine local C1 representatives. Repeated products
at every integer Sobolev order then follow from the H2 algebra base and
induction on the first derivatives. No bounded derivative assumption is
made about the original L2 representatives.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section

open Filter MeasureTheory Metric Set
open scoped BigOperators Topology ContDiff

namespace JSPPenrose.HalfBallSobolevAlgebra

open EllipticPdes.Sobolev EllipticPdes.Regularity EllipticPdes.Embedding
open JSPPenrose.NeumannReflection JSPPenrose.HalfBallHigherEmbedding

private theorem family_weak_gradient
    {region : Set SpatialPoint} {order : ℕ} {value : L2D region}
    (family : HasIteratedWeakDerivOn region order value)
    (indices : List SpatialIndex) (hindices : indices.length < order) :
    HasWeakGradOn region (family.D indices) (fun index => family.D (index :: indices)) := by
  intro test htest hsupport hsubset index
  exact family.D_step index indices hindices test htest hsupport hsubset

/-- H3 gives an actual C1 representative and identifies its first derivatives. -/
theorem c1_representative_of_family
    (normal : SpatialIndex) (base : SpatialPoint) (hbase : base normal = 0)
    {radius outerRadius : ℝ} (hradius : 0 < radius) (hradii : radius < outerRadius)
    (value : L2D (openUpperHalfBall normal base outerRadius))
    (family : HasIteratedWeakDerivOn (openUpperHalfBall normal base outerRadius) 3 value) :
    ∃ representative : SpatialPoint → ℝ,
      (∀ point ∈ ball base radius ∩ closedUpperHalfSpace normal,
        ContDiffWithinAt ℝ 1 representative (closedUpperHalfSpace normal) point) ∧
      representative =ᵐ[volume.restrict (openUpperHalfBall normal base radius)] value ∧
      ∀ index, withinPartial normal index representative
        =ᵐ[volume.restrict (openUpperHalfBall normal base radius)] family.D [index] := by
  have hweak : HasWeakGradOn (openUpperHalfBall normal base outerRadius) value
      (fun index => family.D [index]) := by
    intro test htest hsupport hsubset index
    exact family.hasWeakDerivOn_D_singleton index test htest hsupport hsubset
  have hfirst (index : SpatialIndex) := family_weak_gradient family [index] (by simp)
  have hsecond (first second : SpatialIndex) := family_weak_gradient family [second, first] (by simp)
  obtain ⟨representative, _hclosed, hvalue, hderivative, hwithin⟩ :=
    JSPPenrose.exists_C1_representative_of_halfBall_weakH3 normal base hbase hradius hradii
      value (fun index => family.D [index]) (fun first second => family.D [second, first])
      (fun first second third => family.D [third, second, first]) hweak hfirst hsecond
      (Lp.memLp value) (fun index => Lp.memLp (family.D [index]))
      (fun first second => Lp.memLp (family.D [second, first]))
      (fun first second third => Lp.memLp (family.D [third, second, first]))
  exact ⟨representative, hwithin, hvalue, hderivative⟩

private theorem weak_derivative_product_of_C1_representatives
    (normal : SpatialIndex) (base : SpatialPoint) (radius : ℝ)
    {first second : SpatialPoint → ℝ}
    (hfirst : ∀ point ∈ ball base radius ∩ closedUpperHalfSpace normal,
      ContDiffWithinAt ℝ 1 first (closedUpperHalfSpace normal) point)
    (hsecond : ∀ point ∈ ball base radius ∩ closedUpperHalfSpace normal,
      ContDiffWithinAt ℝ 1 second (closedUpperHalfSpace normal) point) :
    HasWeakGradOn (openUpperHalfBall normal base radius) (fun point => first point * second point)
      (fun index point => withinPartial normal index first point * second point +
        first point * withinPartial normal index second point) := by
  have hopen := isOpen_openUpperHalfBall normal base radius
  have hfirstOn : ContDiffOn ℝ 1 first (openUpperHalfBall normal base radius) := by
    intro point hp
    exact ((hfirst point ⟨hp.1, (show 0 < point normal from hp.2).le⟩).contDiffAt
      (closedUpperHalfSpace_mem_nhds normal (show 0 < point normal from hp.2))).contDiffWithinAt
  have hsecondOn : ContDiffOn ℝ 1 second (openUpperHalfBall normal base radius) := by
    intro point hp
    exact ((hsecond point ⟨hp.1, (show 0 < point normal from hp.2).le⟩).contDiffAt
      (closedUpperHalfSpace_mem_nhds normal (show 0 < point normal from hp.2))).contDiffWithinAt
  have hweak := hasWeakGradOn_of_coordinate_contDiffOn hopen (hfirstOn.mul hsecondOn)
  apply hweak.congr_ae EventuallyEq.rfl
  intro index
  filter_upwards [ae_restrict_mem hopen.measurableSet] with point hp
  have hfirstAt := (hfirstOn point hp).contDiffAt (hopen.mem_nhds hp)
  have hsecondAt := (hsecondOn point hp).contDiffAt (hopen.mem_nhds hp)
  change fderiv ℝ (first * second) point (EuclideanSpace.single index 1) = _
  rw [fderiv_mul (hfirstAt.differentiableAt (by norm_num)) (hsecondAt.differentiableAt (by norm_num))]
  rw [withinPartial_eq_partialDerivative normal index first (show 0 < point normal from hp.2),
    withinPartial_eq_partialDerivative normal index second (show 0 < point normal from hp.2)]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, JSPPenrose.NeumannReflection.partialDerivative]
  ring

/-- H^k is a local product algebra for every integer k at least two in dimension three. -/
theorem product_of_halfBall_Hk (order : ℕ)
    (normal : SpatialIndex) (base : SpatialPoint) (hbase : base normal = 0)
    {radius outerRadius : ℝ} (hradius : 0 < radius) (hradii : radius < outerRadius)
    (first second : L2D (openUpperHalfBall normal base outerRadius))
    (hfirst : HasIteratedWeakDerivOn (openUpperHalfBall normal base outerRadius) (order + 2) first)
    (hsecond : HasIteratedWeakDerivOn (openUpperHalfBall normal base outerRadius) (order + 2) second) :
    ∃ product : L2D (openUpperHalfBall normal base radius),
      product =ᵐ[volume.restrict (openUpperHalfBall normal base radius)]
        (fun point => first point * second point) ∧
      Nonempty (HasIteratedWeakDerivOn (openUpperHalfBall normal base radius) (order + 2) product) := by
  induction order generalizing radius outerRadius first second with
  | zero => exact product_of_halfBall_H2 normal base hbase hradius hradii first second hfirst hsecond
  | succ order ih =>
    let middle := (radius + outerRadius) / 2
    have hmiddle : radius < middle := by dsimp only [middle]; linarith
    have hmiddleOuter : middle < outerRadius := by dsimp only [middle]; linarith
    have hmiddlePositive : 0 < middle := hradius.trans hmiddle
    have hsubset : openUpperHalfBall normal base middle ⊆ openUpperHalfBall normal base outerRadius :=
      inter_subset_inter_left _ (ball_subset_ball hmiddleOuter.le)
    have hsmall : openUpperHalfBall normal base radius ⊆ openUpperHalfBall normal base middle :=
      inter_subset_inter_left _ (ball_subset_ball hmiddle.le)
    let restrict : L2D (openUpperHalfBall normal base outerRadius) → L2D (openUpperHalfBall normal base middle) :=
      fun value => restrictL2 (Ω := openUpperHalfBall normal base middle)
        (extendL2 (isOpen_openUpperHalfBall normal base outerRadius).measurableSet value)
    have hrestrict (value : L2D (openUpperHalfBall normal base outerRadius)) :
        (restrict value : SpatialPoint → ℝ) =ᵐ[volume.restrict (openUpperHalfBall normal base middle)] value :=
      coeFn_restrictL2_extendL2_of_subset (isOpen_openUpperHalfBall normal base outerRadius).measurableSet
        (isOpen_openUpperHalfBall normal base middle).measurableSet hsubset value
    have hfirstMiddle := (hfirst.mono (show order + 2 ≤ order + 1 + 2 by omega)).restrict
      (isOpen_openUpperHalfBall normal base outerRadius).measurableSet
      (isOpen_openUpperHalfBall normal base middle).measurableSet hsubset
    have hsecondMiddle := (hsecond.mono (show order + 2 ≤ order + 1 + 2 by omega)).restrict
      (isOpen_openUpperHalfBall normal base outerRadius).measurableSet
      (isOpen_openUpperHalfBall normal base middle).measurableSet hsubset
    have hfirstD (index : SpatialIndex) := (hfirst.deriv index).restrict
      (isOpen_openUpperHalfBall normal base outerRadius).measurableSet
      (isOpen_openUpperHalfBall normal base middle).measurableSet hsubset
    have hsecondD (index : SpatialIndex) := (hsecond.deriv index).restrict
      (isOpen_openUpperHalfBall normal base outerRadius).measurableSet
      (isOpen_openUpperHalfBall normal base middle).measurableSet hsubset
    obtain ⟨firstRepresentative, hfirstC1, hfirstRep, hfirstPartial⟩ := c1_representative_of_family
      normal base hbase hmiddlePositive hmiddleOuter first (hfirst.mono (by omega))
    obtain ⟨secondRepresentative, hsecondC1, hsecondRep, hsecondPartial⟩ := c1_representative_of_family
      normal base hbase hmiddlePositive hmiddleOuter second (hsecond.mono (by omega))
    obtain ⟨product, hproduct, _hproductLower⟩ := ih hradius hmiddle (restrict first) (restrict second)
      hfirstMiddle hsecondMiddle
    have hterm (index : SpatialIndex) :
        ∃ derivative : L2D (openUpperHalfBall normal base radius),
          derivative =ᵐ[volume.restrict (openUpperHalfBall normal base radius)]
            (fun point => hfirst.D [index] point * second point +
              first point * hsecond.D [index] point) ∧
          Nonempty (HasIteratedWeakDerivOn (openUpperHalfBall normal base radius) (order + 2) derivative) := by
      obtain ⟨left, hleft, hleftRegular⟩ := ih hradius hmiddle
        (restrict (hfirst.D [index])) (restrict second) (hfirstD index) hsecondMiddle
      obtain ⟨right, hright, hrightRegular⟩ := ih hradius hmiddle
        (restrict first) (restrict (hsecond.D [index])) hfirstMiddle (hsecondD index)
      refine ⟨left + right, ?_, ⟨(Classical.choice hleftRegular).add (Classical.choice hrightRegular)⟩⟩
      filter_upwards [Lp.coeFn_add left right, hleft, hright,
        ae_restrict_of_ae_restrict_of_subset hsmall (hrestrict first),
        ae_restrict_of_ae_restrict_of_subset hsmall (hrestrict second),
        ae_restrict_of_ae_restrict_of_subset hsmall (hrestrict (hfirst.D [index])),
        ae_restrict_of_ae_restrict_of_subset hsmall (hrestrict (hsecond.D [index]))]
        with point hadd hleft hright hfirstPoint hsecondPoint hfirstDPoint hsecondDPoint
      rw [hadd, Pi.add_apply, hleft, hright, hfirstPoint, hsecondPoint, hfirstDPoint, hsecondDPoint]
    choose derivative hderivative hderivativeRegular using hterm
    have hproductOriginal : product =ᵐ[volume.restrict (openUpperHalfBall normal base radius)]
        (fun point => first point * second point) := by
      filter_upwards [hproduct,
        ae_restrict_of_ae_restrict_of_subset hsmall (hrestrict first),
        ae_restrict_of_ae_restrict_of_subset hsmall (hrestrict second)] with point hp hf hs
      rw [hp, hf, hs]
    have hclassicalWeak := weak_derivative_product_of_C1_representatives normal base middle
      hfirstC1 hsecondC1
    have hweak : HasWeakGradOn (openUpperHalfBall normal base radius) product
        (fun index => derivative index) := by
      apply (hclassicalWeak.mono hsmall).congr_ae
      · filter_upwards [hproductOriginal,
          ae_restrict_of_ae_restrict_of_subset hsmall hfirstRep,
          ae_restrict_of_ae_restrict_of_subset hsmall hsecondRep] with point hp hf hs
        rw [hp, hf, hs]
      · intro index
        filter_upwards [hderivative index,
          ae_restrict_of_ae_restrict_of_subset hsmall (hfirstPartial index),
          ae_restrict_of_ae_restrict_of_subset hsmall (hsecondPartial index),
          ae_restrict_of_ae_restrict_of_subset hsmall hfirstRep,
          ae_restrict_of_ae_restrict_of_subset hsmall hsecondRep] with point hd hf hs hv hw
        rw [hd, hf, hs, hv, hw]
        rfl
    have hderivativeWeak (index : SpatialIndex) : HasWeakDerivOn (openUpperHalfBall normal base radius)
        index product (derivative index) := by
      intro test htest hsupport htarget
      exact hweak test htest hsupport htarget index
    exact ⟨product, hproductOriginal,
      ⟨HasIteratedWeakDerivOn.ofDeriv hderivativeWeak (fun index => Classical.choice (hderivativeRegular index))⟩⟩

end JSPPenrose.HalfBallSobolevAlgebra
