module

public import JSPPenrose.CoupledMetricFlux
public import JSPPenrose.CoupledBoundedSource

/-!
The actual tensor and prescribed-gradient source transported through a
continuous metric frame, including its volume density.
-/

@[expose] public section

namespace JSPPenrose.CoupledWarp

noncomputable section

open scoped RealInnerProductSpace

variable {X V : Type*} [TopologicalSpace X]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [FiniteDimensional ℝ V]

def frameTensor (tensor : V →L[ℝ] V →L[ℝ] ℝ) (frame : V →L[ℝ] V) :
    V →L[ℝ] V →L[ℝ] ℝ :=
  tensor.bilinearComp frame frame

theorem frameTensor_apply (tensor : V →L[ℝ] V →L[ℝ] ℝ) (frame : V →L[ℝ] V)
    (first second : V) :
    frameTensor tensor frame first second = tensor (frame first) (frame second) := rfl

theorem frameTensor_continuous (tensor : X → V →L[ℝ] V →L[ℝ] ℝ)
    (htensor : Continuous tensor) (frame : X → V →L[ℝ] V) (hframe : Continuous frame) :
    Continuous (fun point => frameTensor (tensor point) (frame point)) := by
  have hfirst : Continuous (fun point => (tensor point).comp (frame point)) :=
    htensor.clm_comp hframe
  have hflip : Continuous (fun point => ((tensor point).comp (frame point)).flip) :=
    (ContinuousLinearMap.flipₗᵢ ℝ V V ℝ).continuous.comp hfirst
  have hsecond := hflip.clm_comp hframe
  exact (ContinuousLinearMap.flipₗᵢ ℝ V V ℝ).continuous.comp hsecond

theorem frameTensor_norm_le (tensor : V →L[ℝ] V →L[ℝ] ℝ) (frame : V →L[ℝ] V) :
    ‖frameTensor tensor frame‖ ≤ ‖tensor‖ * ‖frame‖ ^ 2 := by
  unfold frameTensor ContinuousLinearMap.bilinearComp
  rw [ContinuousLinearMap.opNorm_flip]
  calc
    _ ≤ ‖(tensor.comp frame).flip‖ * ‖frame‖ :=
      ContinuousLinearMap.opNorm_comp_le _ _
    _ = ‖tensor.comp frame‖ * ‖frame‖ := by rw [ContinuousLinearMap.opNorm_flip]
    _ ≤ (‖tensor‖ * ‖frame‖) * ‖frame‖ :=
      mul_le_mul_of_nonneg_right (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
    _ = _ := by ring

def metricProfileSource (scale : ℝ) (hscale : 0 < scale)
    (frame : X → V →L[ℝ] V) (density prescribed : X → ℝ)
    (tensor : X → V →L[ℝ] V →L[ℝ] ℝ) (prescribedGradient : X → V)
    (point : X) (slope : V) : ℝ :=
  density point * profileTensorSource scale hscale prescribed
    (fun point => frameTensor (tensor point) (frame point))
    (fun point => frame point (prescribedGradient point)) point (frame point slope)

set_option maxHeartbeats 900000 in
theorem metricProfileSource_continuous (scale : ℝ) (hscale : 0 < scale)
    (frame : X → V →L[ℝ] V) (hframe : Continuous frame)
    (density prescribed : X → ℝ) (hdensity : Continuous density)
    (hprescribed : Continuous prescribed)
    (tensor : X → V →L[ℝ] V →L[ℝ] ℝ) (htensor : Continuous tensor)
    (prescribedGradient : X → V) (hgradient : Continuous prescribedGradient) :
    Continuous (fun pair : X × V =>
      metricProfileSource scale hscale frame density prescribed tensor prescribedGradient
        pair.1 pair.2) := by
  have hsource := profileTensorSource_continuous scale hscale prescribed hprescribed
    (fun point => frameTensor (tensor point) (frame point))
    (frameTensor_continuous tensor htensor frame hframe)
    (fun point => frame point (prescribedGradient point)) (hframe.clm_apply hgradient)
  have hargument : Continuous (fun pair : X × V => (pair.1, frame pair.1 pair.2)) :=
    continuous_fst.prodMk ((hframe.comp continuous_fst).clm_apply continuous_snd)
  have scaled : Continuous (fun pair : X × V => density pair.1) := hdensity.comp continuous_fst
  have composed := hsource.comp hargument
  exact scaled.mul composed

theorem metricProfileSource_bound (scale : ℝ) (hscale : 0 < scale)
    (frame : X → V →L[ℝ] V) (density prescribed : X → ℝ)
    (tensor : X → V →L[ℝ] V →L[ℝ] ℝ) (prescribedGradient : X → V)
    (frameBound densityBound tensorBound gradientBound : ℝ)
    (hframeBound : 0 ≤ frameBound) (hdensityBound : 0 ≤ densityBound)
    (htensorBound : 0 ≤ tensorBound) (hgradientBound : 0 ≤ gradientBound)
    (hframe : ∀ point, ‖frame point‖ ≤ frameBound)
    (hdensity : ∀ point, |density point| ≤ densityBound)
    (htensor : ∀ point, ‖tensor point‖ ≤ tensorBound)
    (hgradient : ∀ point, ‖prescribedGradient point‖ ≤ gradientBound)
    (point : X) (slope : V) :
    |metricProfileSource scale hscale frame density prescribed tensor prescribedGradient point slope| ≤
      densityBound * ((Module.finrank ℝ V + 1) * (tensorBound * frameBound ^ 2) +
        scale * (frameBound * gradientBound)) := by
  have htransportedTensor (other : X) :
      ‖frameTensor (tensor other) (frame other)‖ ≤ tensorBound * frameBound ^ 2 := by
    calc
      _ ≤ ‖tensor other‖ * ‖frame other‖ ^ 2 := frameTensor_norm_le _ _
      _ ≤ tensorBound * frameBound ^ 2 :=
        mul_le_mul (htensor other)
          (pow_le_pow_left₀ (norm_nonneg _) (hframe other) 2)
          (sq_nonneg _) htensorBound
  have htransportedGradient (other : X) :
      ‖frame other (prescribedGradient other)‖ ≤ frameBound * gradientBound :=
    ((frame other).le_opNorm _).trans
      (mul_le_mul (hframe other) (hgradient other) (norm_nonneg _) hframeBound)
  have hsource := profileTensorSource_bound scale hscale prescribed
    (fun other => frameTensor (tensor other) (frame other))
    (fun other => frame other (prescribedGradient other))
    (tensorBound * frameBound ^ 2) (frameBound * gradientBound)
    (mul_nonneg htensorBound (sq_nonneg _)) (mul_nonneg hframeBound hgradientBound)
    htransportedTensor htransportedGradient point (frame point slope)
  rw [metricProfileSource, abs_mul]
  exact mul_le_mul (hdensity point) hsource (abs_nonneg _) hdensityBound

end

end JSPPenrose.CoupledWarp
