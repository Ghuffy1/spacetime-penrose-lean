module

public import JSPPenrose.CoupledPrincipalBounds
public import JSPPenrose.CoupledProfileHeight
public import JSPPenrose.SpatialL2Flux

/-!
The concrete smooth profile at a prescribed continuous scalar field
gives a continuous monotone spatial flux with a uniform Lipschitz bound.
-/

@[expose] public section

namespace JSPPenrose.CoupledWarp

noncomputable section

open MeasureTheory
open scoped NNReal

variable {X V : Type*} [TopologicalSpace X]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

def profileSpatialFlux (scale : ℝ) (hscale : 0 < scale)
    (prescribed : X → ℝ) (point : X) (slope : V) : V :=
  scalarFlux (profileLapse scale) (profileHeight scale hscale) (prescribed point, slope)

theorem profileSpatialFlux_continuous (scale : ℝ) (hscale : 0 < scale)
    (prescribed : X → ℝ) (hprescribed : Continuous prescribed) :
    Continuous (fun pair : X × V => profileSpatialFlux scale hscale prescribed pair.1 pair.2) := by
  have hflux : Differentiable ℝ (scalarFlux (profileLapse scale) (profileHeight (V := V) scale hscale)) :=
    fun point => (hasFDerivAt_scalarFlux (profileLapse scale) (profileLapse_contDiff scale)
      (profileLapse_pos scale) (profileLapse_monotone hscale.le) (profileHeight scale hscale)
      (profileHeight_equation scale hscale) point).differentiableAt
  exact hflux.continuous.comp ((hprescribed.comp continuous_fst).prodMk continuous_snd)

omit [TopologicalSpace X] in
theorem profileSpatialFlux_zero (scale : ℝ) (hscale : 0 < scale)
    (prescribed : X → ℝ) (point : X) : profileSpatialFlux scale hscale prescribed point (0 : V) = 0 := by
  simp only [profileSpatialFlux, scalarFlux, normalizedSlope, smul_zero]

omit [TopologicalSpace X] in
theorem profileSpatialFlux_lipschitz (scale : ℝ) (hscale : 0 < scale)
    (prescribed : X → ℝ) (point : X) :
    LipschitzWith ⟨Real.exp 1, (Real.exp_pos 1).le⟩ (profileSpatialFlux (V:=V) scale hscale prescribed point) :=
  scalarFlux_slope_lipschitz (profileLapse scale) (profileLapse_contDiff scale)
    (profileLapse_pos scale) (profileLapse_monotone hscale.le) (profileHeight scale hscale)
    (profileHeight_equation scale hscale) (Real.exp 1) (Real.exp_pos 1).le
    (profileLapse_le_exp_one hscale) (prescribed point)

omit [TopologicalSpace X] in
theorem profileSpatialFlux_monotone (scale : ℝ) (hscale : 0 < scale)
    (prescribed : X → ℝ) (point : X) (first second : V) :
    0 ≤ inner ℝ (profileSpatialFlux scale hscale prescribed point first -
      profileSpatialFlux scale hscale prescribed point second) (first - second) :=
  scalarFlux_slope_monotone (profileLapse scale) (profileLapse_contDiff scale)
    (profileLapse_pos scale) (profileLapse_monotone hscale.le) (profileHeight scale hscale)
    (profileHeight_equation scale hscale) (prescribed point) first second

end

end JSPPenrose.CoupledWarp
