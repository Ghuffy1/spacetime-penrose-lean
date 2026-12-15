module

public import JSPPenrose.CampanatoNormalization

/-!
The initial Hessian mean and RMS excess are controlled by the same
normalized L2 energy. This keeps the final Campanato constant uniform
over the solution family.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.CompactFlatHessian

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators Topology ContDiff RealInnerProductSpace Matrix.Norms.Elementwise

theorem hessian_initial_mean_and_excess_bound
    (function : SpatialPoint → ℝ) (region : Set SpatialPoint)
    [IsFiniteMeasure (volume.restrict region)] (hvolume : 0 < volume.real region)
    (hfunction : MemLp (frobeniusHessian function) 2 (volume.restrict region))
    (energyBound : ℝ)
    (henergy : (∫ point in region, hessianSquare function point) ≤ energyBound * volume.real region) :
    ‖hessianMean function region‖ ≤ Real.sqrt energyBound ∧
      hessianRmsExcess function region ≤ Real.sqrt energyBound := by
  have hidentity := hessian_energy_eq_normalized_mul_volume function region hvolume hfunction
  have hnormalized : hessianRmsExcess function region ^ 2 + ‖hessianMean function region‖ ^ 2 ≤ energyBound := by
    apply (mul_le_mul_iff_left₀ hvolume).mp
    rw [← hidentity]
    exact henergy
  have hboundNonnegative : 0 ≤ energyBound := le_trans (by positivity) hnormalized
  have hroot : Real.sqrt energyBound ^ 2 = energyBound := Real.sq_sqrt hboundNonnegative
  constructor
  · apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
    nlinarith only [hnormalized, sq_nonneg (hessianRmsExcess function region), hroot]
  · apply (sq_le_sq₀ (hessianRmsExcess_nonnegative function region) (Real.sqrt_nonneg _)).mp
    nlinarith only [hnormalized, sq_nonneg ‖hessianMean function region‖, hroot]

theorem hessian_initial_coupled_bound
    (function : SpatialPoint → ℝ) (region : Set SpatialPoint)
    [IsFiniteMeasure (volume.restrict region)] (hvolume : 0 < volume.real region)
    (hfunction : MemLp (frobeniusHessian function) 2 (volume.restrict region))
    (energyBound coupling sourceBound : ℝ) (hcoupling : 0 ≤ coupling)
    (henergy : (∫ point in region, hessianSquare function point) ≤ energyBound * volume.real region) :
    ‖hessianMean function region‖ + coupling * hessianRmsExcess function region + sourceBound ≤
      (1 + coupling) * Real.sqrt energyBound + sourceBound := by
  obtain ⟨hmean, herror⟩ := hessian_initial_mean_and_excess_bound function region hvolume hfunction energyBound henergy
  have hscaled := mul_le_mul_of_nonneg_left herror hcoupling
  nlinarith only [hmean, hscaled]

end

end JSPPenrose.CompactFlatHessian
