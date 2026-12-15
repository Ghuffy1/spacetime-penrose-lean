module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
A continuous spatially varying Lipschitz flux defines an actual map on
L2 classes. Its norm bound and monotonicity follow from the pointwise flux.
-/

@[expose] public section

namespace JSPPenrose.SpatialL2Flux

noncomputable section

open Filter MeasureTheory
open scoped ENNReal NNReal RealInnerProductSpace

variable {X V : Type*} [NormedAddCommGroup X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {measure : Measure X}

theorem composition_memLp (flux : X → V → V)
    (hcontinuous : Continuous (fun pair : X × V => flux pair.1 pair.2))
    (constant : ℝ≥0) (hlipschitz : ∀ point, LipschitzWith constant (flux point))
    (hzero : ∀ point, flux point 0 = 0) (field : Lp V 2 measure) :
    MemLp (fun point => flux point (field point)) 2 measure := by
  apply (Lp.memLp field).of_le_mul
    (hcontinuous.comp_aestronglyMeasurable
      (aestronglyMeasurable_id.prodMk (Lp.aestronglyMeasurable field)))
  exact Eventually.of_forall fun point => by
    have h := (hlipschitz point).norm_sub_le (field point) 0
    simpa only [hzero point, sub_zero, id_eq] using h

def lift (flux : X → V → V)
    (hcontinuous : Continuous (fun pair : X × V => flux pair.1 pair.2))
    (constant : ℝ≥0) (hlipschitz : ∀ point, LipschitzWith constant (flux point))
    (hzero : ∀ point, flux point 0 = 0) (field : Lp V 2 measure) : Lp V 2 measure :=
  (composition_memLp flux hcontinuous constant hlipschitz hzero field).toLp
    (fun point => flux point (field point))

theorem lift_ae (flux : X → V → V)
    (hcontinuous : Continuous (fun pair : X × V => flux pair.1 pair.2))
    (constant : ℝ≥0) (hlipschitz : ∀ point, LipschitzWith constant (flux point))
    (hzero : ∀ point, flux point 0 = 0) (field : Lp V 2 measure) :
    (lift flux hcontinuous constant hlipschitz hzero field : X → V) =ᵐ[measure]
      fun point => flux point (field point) :=
  (composition_memLp flux hcontinuous constant hlipschitz hzero field).coeFn_toLp

theorem lift_lipschitz (flux : X → V → V)
    (hcontinuous : Continuous (fun pair : X × V => flux pair.1 pair.2))
    (constant : ℝ≥0) (hlipschitz : ∀ point, LipschitzWith constant (flux point))
    (hzero : ∀ point, flux point 0 = 0) :
    LipschitzWith constant (lift (measure := measure) flux hcontinuous constant hlipschitz hzero) := by
  apply LipschitzWith.of_dist_le_mul
  intro first second
  rw [dist_eq_norm, dist_eq_norm]
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [lift_ae flux hcontinuous constant hlipschitz hzero first,
    lift_ae flux hcontinuous constant hlipschitz hzero second,
    Lp.coeFn_sub (lift flux hcontinuous constant hlipschitz hzero first)
      (lift flux hcontinuous constant hlipschitz hzero second),
    Lp.coeFn_sub first second] with point hfirst hsecond hflux hfield
  simp only [hflux, hfield, Pi.sub_apply, hfirst, hsecond]
  exact (hlipschitz point).norm_sub_le (first point) (second point)

theorem lift_monotone (flux : X → V → V)
    (hcontinuous : Continuous (fun pair : X × V => flux pair.1 pair.2))
    (constant : ℝ≥0) (hlipschitz : ∀ point, LipschitzWith constant (flux point))
    (hzero : ∀ point, flux point 0 = 0)
    (hmonotone : ∀ point first second,
      0 ≤ inner ℝ (flux point first - flux point second) (first - second))
    (first second : Lp V 2 measure) :
    0 ≤ inner ℝ (lift flux hcontinuous constant hlipschitz hzero first -
      lift flux hcontinuous constant hlipschitz hzero second) (first - second) := by
  rw [L2.inner_def]
  apply integral_nonneg_of_ae
  filter_upwards [lift_ae flux hcontinuous constant hlipschitz hzero first,
    lift_ae flux hcontinuous constant hlipschitz hzero second,
    Lp.coeFn_sub (lift flux hcontinuous constant hlipschitz hzero first)
      (lift flux hcontinuous constant hlipschitz hzero second),
    Lp.coeFn_sub first second] with point hfirst hsecond hflux hfield
  simp only [hflux, hfield, Pi.sub_apply, hfirst, hsecond]
  exact hmonotone point (first point) (second point)

end

end JSPPenrose.SpatialL2Flux
