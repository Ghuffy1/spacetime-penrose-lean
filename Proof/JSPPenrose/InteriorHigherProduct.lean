module

public import JSPPenrose.InteriorH2Algebra
public import JSPPenrose.WeakH3C1Representative
public import EllipticPdes.Regularity.IteratedRestrict
public import EllipticPdes.Regularity.MulIterated

/-!
For H3 or higher scalar classes, the first weak product rule can be
proved using their genuine local C1 representatives. Repeated products
at every integer Sobolev order then follow from the H2 algebra base and
induction on the first derivatives. The original representatives retain
their L2 weak derivative hypotheses throughout the induction.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section

open Filter MeasureTheory Metric Set
open scoped BigOperators Topology ContDiff

namespace JSPPenrose.InteriorSobolevAlgebra

open EllipticPdes.Sobolev EllipticPdes.Regularity EllipticPdes.Embedding


/-- H3 gives an actual C1 representative and identifies its first derivatives. -/
theorem c1_representative_of_family
    (base : SpatialPoint)
    {radius outerRadius : ℝ} (hradius : 0 < radius) (hradii : radius < outerRadius)
    (value : L2D (ball base outerRadius))
    (family : HasIteratedWeakDerivOn (ball base outerRadius) 3 value) :
    ∃ representative : SpatialPoint → ℝ,
      ContDiffOn ℝ 1 representative (ball base radius) ∧
      representative =ᵐ[volume.restrict (ball base radius)] value ∧
      ∀ index, partialD index representative
        =ᵐ[volume.restrict (ball base radius)] family.D [index] := by
  have hweak : HasWeakGradOn (ball base outerRadius) value (fun index => family.D [index]) := by
    intro test htest hsupport hsubset index
    exact family.hasWeakDerivOn_D_singleton index test htest hsupport hsubset
  have hfirst (index : SpatialIndex) := family_weak_gradient family [index] (by simp)
  have hsecond (first second : SpatialIndex) := family_weak_gradient family [second, first] (by simp)
  exact JSPPenrose.exists_C1_representative_of_weak_H3 base hradius hradii value
    (fun index => family.D [index]) (fun first second => family.D [second, first])
    (fun first second third => family.D [third, second, first]) hweak hfirst hsecond
    (Lp.memLp value) (fun index => Lp.memLp (family.D [index]))
    (fun first second => Lp.memLp (family.D [second, first]))
    (fun first second third => Lp.memLp (family.D [third, second, first]))

private theorem weak_derivative_product_of_C1_representatives
    (base : SpatialPoint) (radius : ℝ)
    {first second : SpatialPoint → ℝ}
    (hfirst : ContDiffOn ℝ 1 first (ball base radius))
    (hsecond : ContDiffOn ℝ 1 second (ball base radius)) :
    HasWeakGradOn (ball base radius) (fun point => first point * second point)
      (fun index point => partialD index first point * second point +
        first point * partialD index second point) := by
  have hweak := hasWeakGradOn_of_coordinate_contDiffOn isOpen_ball (hfirst.mul hsecond)
  apply hweak.congr_ae EventuallyEq.rfl
  intro index
  filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with point hp
  have hfirstAt := hfirst.contDiffAt (isOpen_ball.mem_nhds hp)
  have hsecondAt := hsecond.contDiffAt (isOpen_ball.mem_nhds hp)
  change fderiv ℝ (first * second) point (EuclideanSpace.single index 1) = _
  rw [fderiv_mul (hfirstAt.differentiableAt (by norm_num)) (hsecondAt.differentiableAt (by norm_num))]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, partialD]
  ring

/-- H^k is a local product algebra for every integer k at least two in dimension three. -/
theorem product_of_ball_Hk (order : ℕ)
    (base : SpatialPoint)
    {radius outerRadius : ℝ} (hradius : 0 < radius) (hradii : radius < outerRadius)
    (first second : L2D (ball base outerRadius))
    (hfirst : HasIteratedWeakDerivOn (ball base outerRadius) (order + 2) first)
    (hsecond : HasIteratedWeakDerivOn (ball base outerRadius) (order + 2) second) :
    ∃ product : L2D (ball base radius),
      product =ᵐ[volume.restrict (ball base radius)]
        (fun point => first point * second point) ∧
      Nonempty (HasIteratedWeakDerivOn (ball base radius) (order + 2) product) := by
  induction order generalizing radius outerRadius first second with
  | zero => exact product_of_ball_H2 base hradius hradii first second hfirst hsecond
  | succ order ih =>
    let middle := (radius + outerRadius) / 2
    have hmiddle : radius < middle := by dsimp only [middle]; linarith
    have hmiddleOuter : middle < outerRadius := by dsimp only [middle]; linarith
    have hmiddlePositive : 0 < middle := hradius.trans hmiddle
    have hsubset : ball base middle ⊆ ball base outerRadius :=
      ball_subset_ball hmiddleOuter.le
    have hsmall : ball base radius ⊆ ball base middle :=
      ball_subset_ball hmiddle.le
    let restrict : L2D (ball base outerRadius) → L2D (ball base middle) :=
      fun value => restrictL2 (Ω := ball base middle)
        (extendL2 (isOpen_ball).measurableSet value)
    have hrestrict (value : L2D (ball base outerRadius)) :
        (restrict value : SpatialPoint → ℝ) =ᵐ[volume.restrict (ball base middle)] value :=
      coeFn_restrictL2_extendL2_of_subset (isOpen_ball).measurableSet
        (isOpen_ball).measurableSet hsubset value
    have hfirstMiddle := (hfirst.mono (show order + 2 ≤ order + 1 + 2 by omega)).restrict
      (isOpen_ball).measurableSet
      (isOpen_ball).measurableSet hsubset
    have hsecondMiddle := (hsecond.mono (show order + 2 ≤ order + 1 + 2 by omega)).restrict
      (isOpen_ball).measurableSet
      (isOpen_ball).measurableSet hsubset
    have hfirstD (index : SpatialIndex) := (hfirst.deriv index).restrict
      (isOpen_ball).measurableSet
      (isOpen_ball).measurableSet hsubset
    have hsecondD (index : SpatialIndex) := (hsecond.deriv index).restrict
      (isOpen_ball).measurableSet
      (isOpen_ball).measurableSet hsubset
    obtain ⟨firstRepresentative, hfirstC1, hfirstRep, hfirstPartial⟩ := c1_representative_of_family
      base hmiddlePositive hmiddleOuter first (hfirst.mono (by omega))
    obtain ⟨secondRepresentative, hsecondC1, hsecondRep, hsecondPartial⟩ := c1_representative_of_family
      base hmiddlePositive hmiddleOuter second (hsecond.mono (by omega))
    obtain ⟨product, hproduct, _hproductLower⟩ := ih hradius hmiddle (restrict first) (restrict second)
      hfirstMiddle hsecondMiddle
    have hterm (index : SpatialIndex) :
        ∃ derivative : L2D (ball base radius),
          derivative =ᵐ[volume.restrict (ball base radius)]
            (fun point => hfirst.D [index] point * second point +
              first point * hsecond.D [index] point) ∧
          Nonempty (HasIteratedWeakDerivOn (ball base radius) (order + 2) derivative) := by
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
    have hproductOriginal : product =ᵐ[volume.restrict (ball base radius)]
        (fun point => first point * second point) := by
      filter_upwards [hproduct,
        ae_restrict_of_ae_restrict_of_subset hsmall (hrestrict first),
        ae_restrict_of_ae_restrict_of_subset hsmall (hrestrict second)] with point hp hf hs
      rw [hp, hf, hs]
    have hclassicalWeak := weak_derivative_product_of_C1_representatives base middle
      hfirstC1 hsecondC1
    have hweak : HasWeakGradOn (ball base radius) product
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
    have hderivativeWeak (index : SpatialIndex) : HasWeakDerivOn (ball base radius)
        index product (derivative index) := by
      intro test htest hsupport htarget
      exact hweak test htest hsupport htarget index
    exact ⟨product, hproductOriginal,
      ⟨HasIteratedWeakDerivOn.ofDeriv hderivativeWeak (fun index => Classical.choice (hderivativeRegular index))⟩⟩

end JSPPenrose.InteriorSobolevAlgebra
