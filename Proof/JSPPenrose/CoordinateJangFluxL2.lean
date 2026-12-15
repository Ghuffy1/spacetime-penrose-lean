module

public import JSPPenrose.CoordinateJangFlux
public import JSPPenrose.MetricRegularizedSourceL2
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.Inner

/-!
The coordinate viscous graph flux acts continuously on L2 vector fields.
Its construction only uses measurable positive inverse-metric coefficients.
No continuity or boundedness of the weak gradient is assumed.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.Jang

noncomputable section

open Filter MeasureTheory Set
open scoped Topology RealInnerProductSpace

variable {X : Type*} [MeasurableSpace X] {measure : Measure X}

theorem weightedViscousCoefficientFlux_memLp
    (coefficient : X → SpatialPoint →L[ℝ] SpatialPoint)
    (hcoefficient : AEStronglyMeasurable coefficient measure)
    (density : X → ℝ) (hdensity : AEStronglyMeasurable density measure)
    (coefficientBound densityBound : ℝ) (hcoefficientBound : 0 ≤ coefficientBound)
    (hdensityBound : 0 ≤ densityBound)
    (hcoefficientNorm : ∀ᵐ point ∂measure, ‖coefficient point‖ ≤ coefficientBound)
    (hdensityNorm : ∀ᵐ point ∂measure, |density point| ≤ densityBound)
    (hpositive : ∀ᵐ point ∂measure, ∀ vector : SpatialPoint,
      0 ≤ inner ℝ (coefficient point vector) vector)
    (viscosity : ℝ) (vector : X → SpatialPoint) (hvector : MemLp vector 2 measure) :
    MemLp (fun point => weightedViscousCoefficientFlux (density point)
      (coefficient point) viscosity (vector point)) 2 measure := by
  have hproduct : AEStronglyMeasurable (fun point => coefficient point (vector point)) measure :=
    (continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
      (hcoefficient.prodMk hvector.aestronglyMeasurable)
  have hweight : AEStronglyMeasurable (fun point => coefficientWeight (coefficient point) (vector point)) measure :=
    Real.continuous_sqrt.comp_aestronglyMeasurable
      (aestronglyMeasurable_const.add (hproduct.inner hvector.aestronglyMeasurable))
  have hmeasurable : AEStronglyMeasurable (fun point => weightedViscousCoefficientFlux (density point)
      (coefficient point) viscosity (vector point)) measure :=
    hdensity.smul ((hweight.inv₀.smul hproduct).add (hproduct.const_smul viscosity))
  apply hvector.of_le_mul (c := densityBound * (1 + |viscosity|) * coefficientBound) hmeasurable
  filter_upwards [hcoefficientNorm, hdensityNorm, hpositive] with point hcoefficientAt hdensityAt hpositiveAt
  have hflux : ‖viscousCoefficientFlux (coefficient point) viscosity (vector point)‖ ≤
      (1 + |viscosity|) * coefficientBound * ‖vector point‖ := by
    calc
      _ ≤ ‖coefficientFlux (coefficient point) (vector point)‖ +
          ‖viscosity • coefficient point (vector point)‖ := norm_add_le _ _
      _ ≤ ‖coefficient point‖ * ‖vector point‖ +
          |viscosity| * (‖coefficient point‖ * ‖vector point‖) := by
        rw [norm_smul, Real.norm_eq_abs]
        exact add_le_add (coefficientFlux_norm_le _ hpositiveAt _)
          (mul_le_mul_of_nonneg_left ((coefficient point).le_opNorm _) (abs_nonneg _))
      _ ≤ (1 + |viscosity|) * coefficientBound * ‖vector point‖ := by
        nlinarith [mul_le_mul_of_nonneg_right hcoefficientAt (norm_nonneg (vector point)),
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hcoefficientAt (norm_nonneg (vector point))) (abs_nonneg viscosity)]
  change ‖density point • viscousCoefficientFlux (coefficient point) viscosity (vector point)‖ ≤ _
  rw [norm_smul, Real.norm_eq_abs]
  exact (mul_le_mul hdensityAt hflux (norm_nonneg _)
    hdensityBound).trans_eq (by ring)

def weightedViscousFluxL2
    (coefficient : X → SpatialPoint →L[ℝ] SpatialPoint)
    (hcoefficient : AEStronglyMeasurable coefficient measure)
    (density : X → ℝ) (hdensity : AEStronglyMeasurable density measure)
    (coefficientBound densityBound : ℝ) (hcoefficientBound : 0 ≤ coefficientBound)
    (hdensityBound : 0 ≤ densityBound)
    (hcoefficientNorm : ∀ᵐ point ∂measure, ‖coefficient point‖ ≤ coefficientBound)
    (hdensityNorm : ∀ᵐ point ∂measure, |density point| ≤ densityBound)
    (hpositive : ∀ᵐ point ∂measure, ∀ vector : SpatialPoint,
      0 ≤ inner ℝ (coefficient point vector) vector)
    (viscosity : ℝ) (vector : Lp SpatialPoint 2 measure) : Lp SpatialPoint 2 measure :=
  (weightedViscousCoefficientFlux_memLp coefficient hcoefficient density hdensity
    coefficientBound densityBound hcoefficientBound hdensityBound hcoefficientNorm hdensityNorm
    hpositive viscosity vector (Lp.memLp vector)).toLp
      (fun point => weightedViscousCoefficientFlux (density point) (coefficient point) viscosity (vector point))

theorem weightedViscousFluxL2_ae
    (coefficient : X → SpatialPoint →L[ℝ] SpatialPoint)
    (hcoefficient : AEStronglyMeasurable coefficient measure)
    (density : X → ℝ) (hdensity : AEStronglyMeasurable density measure)
    (coefficientBound densityBound : ℝ) (hcoefficientBound : 0 ≤ coefficientBound)
    (hdensityBound : 0 ≤ densityBound)
    (hcoefficientNorm : ∀ᵐ point ∂measure, ‖coefficient point‖ ≤ coefficientBound)
    (hdensityNorm : ∀ᵐ point ∂measure, |density point| ≤ densityBound)
    (hpositive : ∀ᵐ point ∂measure, ∀ vector : SpatialPoint,
      0 ≤ inner ℝ (coefficient point vector) vector)
    (viscosity : ℝ) (vector : Lp SpatialPoint 2 measure) :
    (weightedViscousFluxL2 coefficient hcoefficient density hdensity
      coefficientBound densityBound hcoefficientBound hdensityBound hcoefficientNorm hdensityNorm
      hpositive viscosity vector : X → SpatialPoint) =ᵐ[measure]
        fun point => weightedViscousCoefficientFlux (density point) (coefficient point) viscosity (vector point) :=
  MemLp.coeFn_toLp _

theorem weightedViscousFluxL2_lipschitz
    (coefficient : X → SpatialPoint →L[ℝ] SpatialPoint)
    (hcoefficient : AEStronglyMeasurable coefficient measure)
    (density : X → ℝ) (hdensity : AEStronglyMeasurable density measure)
    (coefficientBound densityBound : ℝ) (hcoefficientBound : 0 ≤ coefficientBound)
    (hdensityBound : 0 ≤ densityBound)
    (hcoefficientNorm : ∀ᵐ point ∂measure, ‖coefficient point‖ ≤ coefficientBound)
    (hdensityNorm : ∀ᵐ point ∂measure, |density point| ≤ densityBound)
    (hpositive : ∀ᵐ point ∂measure, ∀ vector : SpatialPoint,
      0 ≤ inner ℝ (coefficient point vector) vector)
    (ellipticity : ℝ) (hellipticity : 0 < ellipticity)
    (hcoercive : ∀ᵐ point ∂measure, ∀ vector : SpatialPoint,
      ellipticity * ‖vector‖ ^ 2 ≤ inner ℝ (coefficient point vector) vector)
    (hsymmetric : ∀ᵐ point ∂measure, (coefficient point).IsSymmetric)
    (viscosity : ℝ) :
    LipschitzWith ⟨densityBound *
      (coefficientBound + coefficientBound ^ 2 / ellipticity + |viscosity| * coefficientBound), by positivity⟩
      (weightedViscousFluxL2 coefficient hcoefficient density hdensity
        coefficientBound densityBound hcoefficientBound hdensityBound hcoefficientNorm hdensityNorm
        hpositive viscosity) := by
  apply LipschitzWith.of_dist_le_mul
  intro first second
  rw [dist_eq_norm, dist_eq_norm]
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [weightedViscousFluxL2_ae coefficient hcoefficient density hdensity
      coefficientBound densityBound hcoefficientBound hdensityBound hcoefficientNorm hdensityNorm
      hpositive viscosity first,
    weightedViscousFluxL2_ae coefficient hcoefficient density hdensity
      coefficientBound densityBound hcoefficientBound hdensityBound hcoefficientNorm hdensityNorm
      hpositive viscosity second,
    Lp.coeFn_sub
      (weightedViscousFluxL2 coefficient hcoefficient density hdensity
        coefficientBound densityBound hcoefficientBound hdensityBound hcoefficientNorm hdensityNorm
        hpositive viscosity first)
      (weightedViscousFluxL2 coefficient hcoefficient density hdensity
        coefficientBound densityBound hcoefficientBound hdensityBound hcoefficientNorm hdensityNorm
        hpositive viscosity second),
    Lp.coeFn_sub first second, hcoefficientNorm, hdensityNorm, hcoercive, hsymmetric]
    with point hfirst hsecond hfluxDifference hvectorDifference hnorm hdensityAt hcoerciveAt hsymmetricAt
  rw [hfluxDifference, Pi.sub_apply, hfirst, hsecond, hvectorDifference, Pi.sub_apply]
  change ‖density point • viscousCoefficientFlux (coefficient point) viscosity (first point) -
      density point • viscousCoefficientFlux (coefficient point) viscosity (second point)‖ ≤ _
  rw [← smul_sub, norm_smul, Real.norm_eq_abs]
  simp only [NNReal.toReal]
  have hflux := (coefficientFlux_lipschitz (coefficient point) hsymmetricAt ellipticity
    hellipticity hcoerciveAt).norm_sub_le (first point) (second point)
  simp only [NNReal.toReal] at hflux
  have hsplit : viscousCoefficientFlux (coefficient point) viscosity (first point) -
      viscousCoefficientFlux (coefficient point) viscosity (second point) =
      coefficientFlux (coefficient point) (first point) - coefficientFlux (coefficient point) (second point) +
        viscosity • coefficient point (first point - second point) := by
    simp only [viscousCoefficientFlux, smul_sub, map_sub]
    abel
  have hbound : ‖viscousCoefficientFlux (coefficient point) viscosity (first point) -
      viscousCoefficientFlux (coefficient point) viscosity (second point)‖ ≤
      (coefficientBound + coefficientBound ^ 2 / ellipticity + |viscosity| * coefficientBound) *
        ‖first point - second point‖ := by
    rw [hsplit]
    have hlinear : ‖viscosity • coefficient point (first point - second point)‖ ≤
        |viscosity| * coefficientBound * ‖first point - second point‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      calc
        _ ≤ |viscosity| * (‖coefficient point‖ * ‖first point - second point‖) :=
          mul_le_mul_of_nonneg_left ((coefficient point).le_opNorm _) (abs_nonneg _)
        _ ≤ |viscosity| * (coefficientBound * ‖first point - second point‖) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hnorm (norm_nonneg _)) (abs_nonneg _)
        _ = _ := by ring
    have hsquare : ‖coefficient point‖ ^ 2 ≤ coefficientBound ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    have hnonlinear : ‖coefficientFlux (coefficient point) (first point) -
        coefficientFlux (coefficient point) (second point)‖ ≤
        (coefficientBound + coefficientBound ^ 2 / ellipticity) * ‖first point - second point‖ := by
      exact hflux.trans (mul_le_mul_of_nonneg_right
        (add_le_add hnorm (div_le_div_of_nonneg_right hsquare hellipticity.le)) (norm_nonneg _))
    exact (norm_add_le _ _).trans ((add_le_add hnonlinear hlinear).trans_eq (by ring))
  exact (mul_le_mul hdensityAt hbound (norm_nonneg _) hdensityBound).trans_eq (by ring)

end

end JSPPenrose.Jang
