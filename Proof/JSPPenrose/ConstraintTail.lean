import JSPPenrose.TailOrder

/-! Error bounds on the original unscaled end. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 360000
namespace JSPPenrose.RestCorrection
open MeasureTheory Filter Set Metric Asymptotics
open scoped RealInnerProductSpace Matrix.Norms.Elementwise
open scoped Topology ContDiff ENNReal NNReal

local notation "E" => SpatialPoint
local notation "I" => SpatialIndex
local notation "∂ₑ" => partialDerivative

variable {A H : Field} {σ : ℝ}

theorem DecayPair.near (h : DecayPair A H σ) :
    ∃ r : ℝ, NearFlat (windowFilter (atTop : Filter ℝ))
      (fun t => powerRate (radii r) σ t.1)
      (fun t => restore (zoom (radii r t.1) 1 A))
      (fun t => zoom (radii r t.1) (radii r t.1) H) Prod.snd := by
  obtain ⟨r,_,hw⟩ := h.windows h.rate le_rfl
  obtain ⟨hu,hv⟩ := hw _ (radii_above r)
  exact ⟨r,near_window (powerRate_zero (radii_tendsto r) (by linarith [h.rate]))
    hu hv (fun _ => h.symm.zoomed _ _) (fun _ => h.symmK.zoomed _ _)⟩

theorem DecayPair.energy_tail (h : DecayPair A H σ) :
    TailOrder (σ+σ+2) (fun x =>
      2 * energyDensity (toTensor (restore A)) (toTensor H) x - linearScalar A x) := by
  obtain ⟨r,hw⟩ := h.near
  rw [show (2:ℝ) = ((2:ℕ):ℝ) by norm_num]
  apply tail_of_windows (m := 2) hw.energy_expansion.error
  intro t ht z
  dsimp only
  rw [scalar_restored (h.metric.zoomed _ _),zoom_scalar h.metric,rescale,
    restore_zoom,zoom_energy (restored_regular h.metric) _ ht,smul_inv_smul₀ ht.ne']
  ring

theorem DecayPair.momentum_tail (h : DecayPair A H σ) (i : I) :
    TailOrder (σ+σ+2) (fun x =>
      momentumDensity (toTensor (restore A)) (toTensor H) x i - linearMomentum H i x) := by
  obtain ⟨r,hw⟩ := h.near
  rw [show (2:ℝ) = ((2:ℕ):ℝ) by norm_num]
  apply tail_of_windows (m := 2) (hw.momentum_expansion i).error
  intro t ht z
  dsimp only
  rw [zoom_vector h.tensor,rescale,restore_zoom,zoom_momentum (restored_regular h.metric)
    h.tensor ht,smul_inv_smul₀ ht.ne',mul_sub]

end JSPPenrose.RestCorrection
