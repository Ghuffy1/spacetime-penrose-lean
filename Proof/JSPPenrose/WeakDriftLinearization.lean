module

public import JSPPenrose.WeakHopfC1
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner

/-!
A source bounded pointwise by the Euclidean gradient norm is represented
exactly by a bounded measurable drift, including at critical points. The
conversion changes the actual weak equation through its integral identity.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators Topology NNReal ENNReal RealInnerProductSpace

namespace JSPPenrose.WeakComparison

open EllipticPdes.Sobolev EllipticPdes.Regularity EllipticPdes.Embedding

variable {dimension : ℕ}

/-- The minus sign moves the source to the transport term of the operator. -/
def sourceDrift (source : EuclideanSpace ℝ (Fin dimension) → ℝ)
    (gradient : EuclideanSpace ℝ (Fin dimension) → EuclideanSpace ℝ (Fin dimension))
    (point : EuclideanSpace ℝ (Fin dimension)) (index : Fin dimension) : ℝ :=
  -(source point * gradient point index) / ‖gradient point‖ ^ 2

theorem sourceDrift_measurable
    {source : EuclideanSpace ℝ (Fin dimension) → ℝ}
    {gradient : EuclideanSpace ℝ (Fin dimension) → EuclideanSpace ℝ (Fin dimension)}
    (hsource : Measurable source) (hgradient : Measurable gradient) (index : Fin dimension) :
    Measurable (fun point => sourceDrift source gradient point index) :=
  ((hsource.mul ((EuclideanSpace.proj index).continuous.measurable.comp hgradient)).neg).div
    (hgradient.norm.pow_const 2)

theorem sourceDrift_abs_le
    {source : EuclideanSpace ℝ (Fin dimension) → ℝ}
    {gradient : EuclideanSpace ℝ (Fin dimension) → EuclideanSpace ℝ (Fin dimension)}
    {bound : ℝ} (hbound : 0 ≤ bound) {point : EuclideanSpace ℝ (Fin dimension)}
    (hgrowth : |source point| ≤ bound * ‖gradient point‖) (index : Fin dimension) :
    |sourceDrift source gradient point index| ≤ bound := by
  by_cases hzero : gradient point = 0
  · simp [sourceDrift, hzero, hbound]
  · have hnorm : 0 < ‖gradient point‖ := norm_pos_iff.mpr hzero
    have hcomponent : |gradient point index| ≤ ‖gradient point‖ := by
      simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (gradient point) index
    rw [sourceDrift, abs_div, abs_neg, abs_mul, abs_of_pos (pow_pos hnorm 2)]
    apply (div_le_iff₀ (pow_pos hnorm 2)).mpr
    calc
      |source point| * |gradient point index| ≤
          (bound * ‖gradient point‖) * ‖gradient point‖ :=
        mul_le_mul hgrowth hcomponent (abs_nonneg _) (mul_nonneg hbound hnorm.le)
      _ = bound * ‖gradient point‖ ^ 2 := by ring

theorem sourceDrift_pairing
    {source : EuclideanSpace ℝ (Fin dimension) → ℝ}
    {gradient : EuclideanSpace ℝ (Fin dimension) → EuclideanSpace ℝ (Fin dimension)}
    {bound : ℝ} {point : EuclideanSpace ℝ (Fin dimension)}
    (hgrowth : |source point| ≤ bound * ‖gradient point‖) :
    (∑ index, sourceDrift source gradient point index * gradient point index) = -source point := by
  by_cases hzero : gradient point = 0
  · have hsource : source point = 0 := by
      have h := hgrowth
      rw [hzero, norm_zero, mul_zero] at h
      exact abs_nonpos_iff.mp h
    simp [sourceDrift, hzero, hsource]
  · have hnorm : ‖gradient point‖ ≠ 0 := norm_ne_zero_iff.mpr hzero
    calc
      (∑ index, sourceDrift source gradient point index * gradient point index) =
          -(source point / ‖gradient point‖ ^ 2) * ∑ index, gradient point index ^ 2 := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro index _
        dsimp [sourceDrift]
        ring
      _ = -(source point / ‖gradient point‖ ^ 2) * ‖gradient point‖ ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq]
      _ = -source point := by field_simp

/-- The drift is set to zero wherever the stated growth bound fails. It
agrees with the exact source representation on the region of validity. -/
def boundedSourceDrift (source : EuclideanSpace ℝ (Fin dimension) → ℝ)
    (gradient : EuclideanSpace ℝ (Fin dimension) → EuclideanSpace ℝ (Fin dimension))
    (bound : ℝ) (point : EuclideanSpace ℝ (Fin dimension)) (index : Fin dimension) : ℝ :=
  if |source point| ≤ bound * ‖gradient point‖ then sourceDrift source gradient point index else 0

theorem boundedSourceDrift_measurable
    {source : EuclideanSpace ℝ (Fin dimension) → ℝ}
    {gradient : EuclideanSpace ℝ (Fin dimension) → EuclideanSpace ℝ (Fin dimension)}
    (hsource : Measurable source) (hgradient : Measurable gradient)
    (bound : ℝ) (index : Fin dimension) :
    Measurable (fun point => boundedSourceDrift source gradient bound point index) :=
  Measurable.ite (measurableSet_le (continuous_abs.measurable.comp hsource)
    (measurable_const.mul hgradient.norm))
    (sourceDrift_measurable hsource hgradient index) measurable_const

theorem boundedSourceDrift_abs_le
    {source : EuclideanSpace ℝ (Fin dimension) → ℝ}
    {gradient : EuclideanSpace ℝ (Fin dimension) → EuclideanSpace ℝ (Fin dimension)}
    {bound : ℝ} (hbound : 0 ≤ bound) (point : EuclideanSpace ℝ (Fin dimension)) (index : Fin dimension) :
    |boundedSourceDrift source gradient bound point index| ≤ bound := by
  by_cases hgrowth : |source point| ≤ bound * ‖gradient point‖
  · simpa only [boundedSourceDrift, ite_eq_left hgrowth] using sourceDrift_abs_le hbound hgrowth index
  · simp only [boundedSourceDrift, ite_eq_right hgrowth, abs_zero]
    exact hbound

/-- The principal coefficient remains the fixed elliptic operator. The
source representation supplies a globally bounded measurable drift. -/
def withSourceDrift (operator : FullEllipticOp dimension)
    (source : EuclideanSpace ℝ (Fin dimension) → ℝ)
    (gradient : EuclideanSpace ℝ (Fin dimension) → EuclideanSpace ℝ (Fin dimension))
    (hsource : Measurable source) (hgradient : Measurable gradient)
    (bound : ℝ) (hbound : 0 ≤ bound) :
    FullEllipticOp dimension where
  toEllipticCoeff := operator.toEllipticCoeff
  b := boundedSourceDrift source gradient bound
  c := fun _ => 0
  Bsup := bound
  Csup := 0
  Bsup_nonneg := hbound
  Csup_nonneg := le_rfl
  b_meas := boundedSourceDrift_measurable hsource hgradient bound
  c_meas := measurable_const
  b_bdd := fun index => Eventually.of_forall fun point =>
    boundedSourceDrift_abs_le hbound point index
  c_bdd := Eventually.of_forall fun _ => by simp

/-- Cancel a represented source with a bounded transport field in the
actual test-function equation. -/
theorem localWeakSol_cancel_source
    {region : Set (EuclideanSpace ℝ (Fin dimension))}
    (operator converted : FullEllipticOp dimension)
    (hprincipal : converted.a = operator.a)
    (htransport : operator.b = fun _ _ => 0) (hpotential : operator.c = fun _ => 0)
    (hconvertedPotential : converted.c = fun _ => 0)
    (function source : EuclideanSpace ℝ (Fin dimension) → ℝ)
    (gradient : Fin dimension → EuclideanSpace ℝ (Fin dimension) → ℝ)
    (hgradientL2 : ∀ index, MemLp (gradient index) 2 (volume.restrict region))
    (hpairing : ∀ᵐ point ∂volume.restrict region,
      (∑ index, converted.b point index * gradient index point) = -source point)
    (hsolution : LocalWeakSol region operator.a operator.b operator.c source function gradient) :
    LocalWeakSol region converted.a converted.b converted.c (fun _ => 0) function gradient := by
  intro test htest hsupport hsubset
  have hterm (index : Fin dimension) : Integrable
      (fun point => converted.b point index * gradient index point * test point)
      (volume.restrict region) := by
    have hcoefficient : MemLp (fun point => converted.b point index) ∞ (volume.restrict region) :=
      memLp_top_of_bound (converted.b_meas index).aestronglyMeasurable converted.Bsup
        ((ae_restrict_of_ae (converted.b_bdd index)).mono fun point hpoint => by
          simpa only [Real.norm_eq_abs] using hpoint)
    have hproduct : MemLp
        (fun point => converted.b point index * gradient index point) 2
        (volume.restrict region) := hcoefficient.fun_mul (hgradientL2 index)
    have htestL2 : MemLp test 2 (volume.restrict region) :=
      (htest.continuous.memLp_of_hasCompactSupport hsupport).restrict region
    convert hproduct.integrable_mul htestL2 using 1
  have htransportIntegral :
      (∑ index, ∫ point in region, converted.b point index * gradient index point * test point) =
      -(∫ point in region, source point * test point) := by
    rw [← integral_finsetSum _ (fun index _ => hterm index)]
    have hequal : (fun point => ∑ index, converted.b point index * gradient index point * test point)
        =ᵐ[volume.restrict region] (fun point => -(source point * test point)) := by
      filter_upwards [hpairing] with point hpoint
      rw [← Finset.sum_mul, hpoint]
      ring
    rw [integral_congr_ae hequal, integral_neg]
  have horiginal := hsolution test htest hsupport hsubset
  simp only [htransport, hpotential, zero_mul, integral_zero, Finset.sum_const_zero, add_zero]
    at horiginal
  rw [hprincipal, hconvertedPotential]
  simp only [zero_mul, integral_zero, add_zero]
  rw [htransportIntegral, horiginal]
  ring

/-- A true weak equation with gradient-controlled source becomes a true
homogeneous weak equation after moving the represented source into drift. -/
theorem localWeakSol_withSourceDrift
    {region : Set (EuclideanSpace ℝ (Fin dimension))}
    (operator : FullEllipticOp dimension)
    (htransport : operator.b = fun _ _ => 0) (hpotential : operator.c = fun _ => 0)
    (function source : EuclideanSpace ℝ (Fin dimension) → ℝ)
    (gradient : EuclideanSpace ℝ (Fin dimension) → EuclideanSpace ℝ (Fin dimension))
    (hsource : Measurable source) (hgradient : Measurable gradient)
    (bound : ℝ) (hbound : 0 ≤ bound)
    (hgrowth : ∀ᵐ point ∂volume.restrict region, |source point| ≤ bound * ‖gradient point‖)
    (hgradientL2 : ∀ index, MemLp (fun point => gradient point index) 2 (volume.restrict region))
    (hsolution : LocalWeakSol region operator.a operator.b operator.c source function
      (fun index point => gradient point index)) :
    LocalWeakSol region (withSourceDrift operator source gradient hsource hgradient bound hbound).a
      (withSourceDrift operator source gradient hsource hgradient bound hbound).b
      (withSourceDrift operator source gradient hsource hgradient bound hbound).c
      (fun _ => 0) function (fun index point => gradient point index) := by
  intro test htest hsupport hsubset
  have hterm (index : Fin dimension) : Integrable
      (fun point => boundedSourceDrift source gradient bound point index * gradient point index * test point)
      (volume.restrict region) := by
    have hcoefficient : MemLp (fun point => boundedSourceDrift source gradient bound point index) ∞
        (volume.restrict region) :=
      memLp_top_of_bound (boundedSourceDrift_measurable hsource hgradient bound index).aestronglyMeasurable bound
        (Eventually.of_forall fun point => by
          simpa only [Real.norm_eq_abs] using boundedSourceDrift_abs_le hbound point index)
    have hproduct : MemLp
        (fun point => boundedSourceDrift source gradient bound point index * gradient point index) 2
        (volume.restrict region) := hcoefficient.fun_mul (hgradientL2 index)
    have htestL2 : MemLp test 2 (volume.restrict region) :=
      (htest.continuous.memLp_of_hasCompactSupport hsupport).restrict region
    convert hproduct.integrable_mul htestL2 using 1
  have htransportIntegral :
      (∑ index, ∫ point in region,
        boundedSourceDrift source gradient bound point index * gradient point index * test point) =
      -(∫ point in region, source point * test point) := by
    rw [← integral_finsetSum _ (fun index _ => hterm index)]
    have hequal : (fun point => ∑ index,
        boundedSourceDrift source gradient bound point index * gradient point index * test point)
        =ᵐ[volume.restrict region] (fun point => -(source point * test point)) := by
      filter_upwards [hgrowth] with point hpoint
      simp only [boundedSourceDrift, ite_eq_left hpoint]
      rw [← Finset.sum_mul, sourceDrift_pairing hpoint]
      ring
    rw [integral_congr_ae hequal, integral_neg]
  have horiginal := hsolution test htest hsupport hsubset
  simp only [htransport, hpotential, zero_mul, integral_zero, Finset.sum_const_zero, add_zero]
    at horiginal
  simp only [withSourceDrift, zero_mul]
  change (∑ row, ∑ column, ∫ point in region,
      operator.a point row column * gradient point row * partialD column test point) +
      (∑ index, ∫ point in region,
        boundedSourceDrift source gradient bound point index * gradient point index * test point) +
      (∫ _ in region, (0 : ℝ)) = ∫ _ in region, (0 : ℝ)
  rw [htransportIntegral, horiginal]
  simp

/-! ### The metric-gradient source appearing in the normalized equation -/

def metricSourceDrift
    (coefficient : SpatialPoint → SpatialPoint →L[ℝ] SpatialPoint)
    (weight : SpatialPoint → ℝ) (gradient : SpatialPoint → SpatialPoint)
    (point : SpatialPoint) (index : SpatialIndex) : ℝ :=
  -(weight point * (coefficient point (gradient point)) index) /
    Real.sqrt (⟪coefficient point (gradient point), gradient point⟫)

theorem metricSourceDrift_measurable
    {coefficient : SpatialPoint → SpatialPoint →L[ℝ] SpatialPoint}
    {weight : SpatialPoint → ℝ} {gradient : SpatialPoint → SpatialPoint}
    (hcoefficient : Measurable coefficient) (hweight : Measurable weight)
    (hgradient : Measurable gradient) (index : SpatialIndex) :
    Measurable (fun point => metricSourceDrift coefficient weight gradient point index) := by
  have haction : Measurable (fun point => coefficient point (gradient point)) := by
    have hevaluation : Continuous (fun pair :
        (SpatialPoint →L[ℝ] SpatialPoint) × SpatialPoint => pair.1 pair.2) :=
      continuous_fst.clm_apply continuous_snd
    exact hevaluation.measurable.comp (hcoefficient.prodMk hgradient)
  exact ((hweight.mul ((EuclideanSpace.proj index).continuous.measurable.comp haction)).neg).div
    ((Measurable.inner (𝕜 := ℝ) haction hgradient).sqrt)

theorem metricSourceDrift_pairing
    (coefficient : SpatialPoint →L[ℝ] SpatialPoint) (weight : ℝ) (vector : SpatialPoint)
    (ellipticity : ℝ) (hellipticity : 0 < ellipticity)
    (hcoercive : ellipticity * ‖vector‖ ^ 2 ≤ ⟪coefficient vector, vector⟫) :
    (∑ index, -(weight * (coefficient vector) index) /
        Real.sqrt (⟪coefficient vector, vector⟫) * vector index) =
      -(weight * Real.sqrt (⟪coefficient vector, vector⟫)) := by
  by_cases hzero : vector = 0
  · simp [hzero]
  · have hquadratic : 0 < ⟪coefficient vector, vector⟫ :=
      (mul_pos hellipticity (sq_pos_of_pos (norm_pos_iff.mpr hzero))).trans_le hcoercive
    have hroot : 0 < Real.sqrt (⟪coefficient vector, vector⟫) := Real.sqrt_pos.mpr hquadratic
    calc
      _ = -(weight / Real.sqrt (⟪coefficient vector, vector⟫)) *
          ∑ index, (coefficient vector) index * vector index := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro index _
        ring
      _ = -(weight / Real.sqrt (⟪coefficient vector, vector⟫)) * ⟪coefficient vector, vector⟫ := by
        congr 1
        rw [real_inner_comm]
        simp [PiLp.inner_apply]
      _ = -(weight * Real.sqrt (⟪coefficient vector, vector⟫)) := by
        have hsquare := Real.sq_sqrt hquadratic.le
        field_simp
        rw [hsquare]

theorem metricSourceDrift_abs_le
    (coefficient : SpatialPoint →L[ℝ] SpatialPoint) (weight : ℝ) (vector : SpatialPoint)
    (ellipticity coefficientBound weightBound : ℝ)
    (hellipticity : 0 < ellipticity) (hcoefficientBound : 0 ≤ coefficientBound)
    (hweightBound : 0 ≤ weightBound)
    (hcoercive : ellipticity * ‖vector‖ ^ 2 ≤ ⟪coefficient vector, vector⟫)
    (hoperatorBound : ‖coefficient‖ ≤ coefficientBound) (hweight : |weight| ≤ weightBound)
    (index : SpatialIndex) :
    |-(weight * (coefficient vector) index) / Real.sqrt (⟪coefficient vector, vector⟫)| ≤
      weightBound * coefficientBound / Real.sqrt ellipticity := by
  by_cases hzero : vector = 0
  · simp only [hzero, map_zero, PiLp.zero_apply, mul_zero, neg_zero, zero_div, abs_zero]
    exact div_nonneg (mul_nonneg hweightBound hcoefficientBound) (Real.sqrt_nonneg _)
  · have hnorm : 0 < ‖vector‖ := norm_pos_iff.mpr hzero
    have hquadratic : 0 < ⟪coefficient vector, vector⟫ :=
      (mul_pos hellipticity (sq_pos_of_pos hnorm)).trans_le hcoercive
    have hroot : 0 < Real.sqrt (⟪coefficient vector, vector⟫) := Real.sqrt_pos.mpr hquadratic
    have he : 0 < Real.sqrt ellipticity := Real.sqrt_pos.mpr hellipticity
    have hlower : Real.sqrt ellipticity * ‖vector‖ ≤
        Real.sqrt (⟪coefficient vector, vector⟫) := by
      apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
      rw [mul_pow, Real.sq_sqrt hellipticity.le, Real.sq_sqrt hquadratic.le]
      exact hcoercive
    have hcomponent : |(coefficient vector) index| ≤ coefficientBound * ‖vector‖ := by
      have hcoordinate : |(coefficient vector) index| ≤ ‖coefficient vector‖ := by
        simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (coefficient vector) index
      exact hcoordinate.trans ((coefficient.le_opNorm vector).trans
        (mul_le_mul_of_nonneg_right hoperatorBound hnorm.le))
    rw [abs_div, abs_neg, abs_mul, abs_of_pos hroot]
    apply (div_le_div_iff₀ hroot he).mpr
    calc
      |weight| * |(coefficient vector) index| * Real.sqrt ellipticity ≤
          (weightBound * (coefficientBound * ‖vector‖)) * Real.sqrt ellipticity := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul hweight hcomponent (abs_nonneg _) hweightBound) he.le
      _ = (weightBound * coefficientBound) * (Real.sqrt ellipticity * ‖vector‖) := by ring
      _ ≤ (weightBound * coefficientBound) * Real.sqrt (⟪coefficient vector, vector⟫) :=
        mul_le_mul_of_nonneg_left hlower (mul_nonneg hweightBound hcoefficientBound)

/-- Clamp the exact metric drift off its local geometric bounds. -/
def boundedMetricSourceDrift
    (coefficient : SpatialPoint → SpatialPoint →L[ℝ] SpatialPoint)
    (weight : SpatialPoint → ℝ) (gradient : SpatialPoint → SpatialPoint)
    (ellipticity coefficientBound weightBound : ℝ) (point : SpatialPoint) (index : SpatialIndex) : ℝ :=
  if ellipticity * ‖gradient point‖ ^ 2 ≤ ⟪coefficient point (gradient point), gradient point⟫ ∧
      ‖coefficient point‖ ≤ coefficientBound ∧ |weight point| ≤ weightBound
  then metricSourceDrift coefficient weight gradient point index else 0

theorem boundedMetricSourceDrift_measurable
    {coefficient : SpatialPoint → SpatialPoint →L[ℝ] SpatialPoint}
    {weight : SpatialPoint → ℝ} {gradient : SpatialPoint → SpatialPoint}
    (hcoefficient : Measurable coefficient) (hweight : Measurable weight)
    (hgradient : Measurable gradient) (ellipticity coefficientBound weightBound : ℝ)
    (index : SpatialIndex) :
    Measurable (fun point => boundedMetricSourceDrift coefficient weight gradient
      ellipticity coefficientBound weightBound point index) := by
  have haction : Measurable (fun point => coefficient point (gradient point)) :=
    (show Continuous (fun pair : (SpatialPoint →L[ℝ] SpatialPoint) × SpatialPoint => pair.1 pair.2)
      from continuous_fst.clm_apply continuous_snd).measurable.comp (hcoefficient.prodMk hgradient)
  exact Measurable.ite
    ((measurableSet_le (measurable_const.mul (hgradient.norm.pow_const 2))
        (Measurable.inner (𝕜 := ℝ) haction hgradient)).inter
      ((measurableSet_le hcoefficient.norm measurable_const).inter
        (measurableSet_le (continuous_abs.measurable.comp hweight) measurable_const)))
    (metricSourceDrift_measurable hcoefficient hweight hgradient index) measurable_const

def withMetricSourceDrift (operator : FullEllipticOp 3)
    (coefficient : SpatialPoint → SpatialPoint →L[ℝ] SpatialPoint)
    (weight : SpatialPoint → ℝ) (gradient : SpatialPoint → SpatialPoint)
    (hcoefficient : Measurable coefficient) (hweight : Measurable weight)
    (hgradient : Measurable gradient) (ellipticity coefficientBound weightBound : ℝ)
    (hellipticity : 0 < ellipticity) (hcoefficientBound : 0 ≤ coefficientBound)
    (hweightBound : 0 ≤ weightBound) : FullEllipticOp 3 where
  toEllipticCoeff := operator.toEllipticCoeff
  b := boundedMetricSourceDrift coefficient weight gradient ellipticity coefficientBound weightBound
  c := fun _ => 0
  Bsup := weightBound * coefficientBound / Real.sqrt ellipticity
  Csup := 0
  Bsup_nonneg := by positivity
  Csup_nonneg := le_rfl
  b_meas := boundedMetricSourceDrift_measurable hcoefficient hweight hgradient
    ellipticity coefficientBound weightBound
  c_meas := measurable_const
  b_bdd := fun index => Eventually.of_forall fun point => by
    by_cases hpoint : ellipticity * ‖gradient point‖ ^ 2 ≤
        ⟪coefficient point (gradient point), gradient point⟫ ∧
        ‖coefficient point‖ ≤ coefficientBound ∧ |weight point| ≤ weightBound
    · simpa only [boundedMetricSourceDrift, ite_eq_left hpoint, metricSourceDrift] using
        metricSourceDrift_abs_le (coefficient point) (weight point) (gradient point)
          ellipticity coefficientBound weightBound hellipticity hcoefficientBound hweightBound
          hpoint.1 hpoint.2.1 hpoint.2.2 index
    · simp only [boundedMetricSourceDrift, ite_eq_right hpoint, abs_zero]
      positivity
  c_bdd := Eventually.of_forall fun _ => by simp

theorem localWeakSol_withMetricSourceDrift
    {region : Set SpatialPoint} (operator : FullEllipticOp 3)
    (htransport : operator.b = fun _ _ => 0) (hpotential : operator.c = fun _ => 0)
    (coefficient : SpatialPoint → SpatialPoint →L[ℝ] SpatialPoint)
    (weight : SpatialPoint → ℝ) (gradient : SpatialPoint → SpatialPoint)
    (hcoefficient : Measurable coefficient) (hweight : Measurable weight)
    (hgradient : Measurable gradient) (ellipticity coefficientBound weightBound : ℝ)
    (hellipticity : 0 < ellipticity) (hcoefficientBound : 0 ≤ coefficientBound)
    (hweightBound : 0 ≤ weightBound)
    (hgeometry : ∀ᵐ point ∂volume.restrict region,
      ellipticity * ‖gradient point‖ ^ 2 ≤ ⟪coefficient point (gradient point), gradient point⟫ ∧
        ‖coefficient point‖ ≤ coefficientBound ∧ |weight point| ≤ weightBound)
    (function : SpatialPoint → ℝ)
    (hgradientL2 : ∀ index, MemLp (fun point => gradient point index) 2 (volume.restrict region))
    (hsolution : LocalWeakSol region operator.a operator.b operator.c
      (fun point => weight point * Real.sqrt (⟪coefficient point (gradient point), gradient point⟫))
      function (fun index point => gradient point index)) :
    LocalWeakSol region
      (withMetricSourceDrift operator coefficient weight gradient hcoefficient hweight hgradient
        ellipticity coefficientBound weightBound hellipticity hcoefficientBound hweightBound).a
      (withMetricSourceDrift operator coefficient weight gradient hcoefficient hweight hgradient
        ellipticity coefficientBound weightBound hellipticity hcoefficientBound hweightBound).b
      (withMetricSourceDrift operator coefficient weight gradient hcoefficient hweight hgradient
        ellipticity coefficientBound weightBound hellipticity hcoefficientBound hweightBound).c
      (fun _ => 0) function (fun index point => gradient point index) := by
  let converted := withMetricSourceDrift operator coefficient weight gradient hcoefficient hweight hgradient
    ellipticity coefficientBound weightBound hellipticity hcoefficientBound hweightBound
  apply localWeakSol_cancel_source operator converted rfl htransport hpotential rfl
    function _ (fun index point => gradient point index) hgradientL2 ?_ hsolution
  have hpairing : ∀ᵐ point ∂volume.restrict region,
      (∑ index, converted.b point index * gradient point index) =
        -(weight point * Real.sqrt (⟪coefficient point (gradient point), gradient point⟫)) := by
    filter_upwards [hgeometry] with point hpoint
    change (∑ index, boundedMetricSourceDrift coefficient weight gradient
      ellipticity coefficientBound weightBound point index * gradient point index) = _
    simp only [boundedMetricSourceDrift, ite_eq_left hpoint, metricSourceDrift]
    exact metricSourceDrift_pairing (coefficient point) (weight point) (gradient point)
      ellipticity hellipticity hpoint.1
  exact hpairing

theorem isLocalWeakSolution_withMetricSourceDrift
    {region : Set SpatialPoint} (operator : FullEllipticOp 3)
    (htransport : operator.b = fun _ _ => 0) (hpotential : operator.c = fun _ => 0)
    (coefficient : SpatialPoint → SpatialPoint →L[ℝ] SpatialPoint)
    (weight : SpatialPoint → ℝ) (gradient : SpatialPoint → SpatialPoint)
    (hcoefficient : Measurable coefficient) (hweight : Measurable weight)
    (hgradient : Measurable gradient) (ellipticity coefficientBound weightBound : ℝ)
    (hellipticity : 0 < ellipticity) (hcoefficientBound : 0 ≤ coefficientBound)
    (hweightBound : 0 ≤ weightBound)
    (hgeometry : ∀ᵐ point ∂volume.restrict region,
      ellipticity * ‖gradient point‖ ^ 2 ≤ ⟪coefficient point (gradient point), gradient point⟫ ∧
        ‖coefficient point‖ ≤ coefficientBound ∧ |weight point| ≤ weightBound)
    (function : SpatialPoint → ℝ)
    (hfunctionL2 : MemLp function 2 (volume.restrict region))
    (hgradientL2 : ∀ index, MemLp (fun point => gradient point index) 2 (volume.restrict region))
    (hweakGradient : HasWeakGradOn region function (fun index point => gradient point index))
    (hsolution : LocalWeakSol region operator.a operator.b operator.c
      (fun point => weight point * Real.sqrt (⟪coefficient point (gradient point), gradient point⟫))
      function (fun index point => gradient point index)) :
    IsLocalWeakSolution
      (withMetricSourceDrift operator coefficient weight gradient hcoefficient hweight hgradient
        ellipticity coefficientBound weightBound hellipticity hcoefficientBound hweightBound) region
      (WithLp.toLp 2 (Fin.cons (hfunctionL2.toLp function)
        (fun index => (hgradientL2 index).toLp (fun point => gradient point index)))) 0 := by
  have hzero : MemLp (fun _ : SpatialPoint => (0 : ℝ)) 2 (volume.restrict region) := MemLp.zero'
  have h := isLocalWeakSolution_of_localWeakSol
    (withMetricSourceDrift operator coefficient weight gradient hcoefficient hweight hgradient
      ellipticity coefficientBound weightBound hellipticity hcoefficientBound hweightBound)
    hfunctionL2 hgradientL2 hzero hweakGradient
    (localWeakSol_withMetricSourceDrift operator htransport hpotential coefficient weight gradient
      hcoefficient hweight hgradient ellipticity coefficientBound weightBound hellipticity
      hcoefficientBound hweightBound hgeometry function hgradientL2 hsolution)
  have hzeroClass : hzero.toLp (fun _ : SpatialPoint => (0 : ℝ)) =
      (0 : L2D region) := by
    apply Lp.ext
    exact hzero.coeFn_toLp.trans (Lp.coeFn_zero ℝ 2 (volume.restrict region)).symm
  rwa [hzeroClass] at h

end JSPPenrose.WeakComparison
