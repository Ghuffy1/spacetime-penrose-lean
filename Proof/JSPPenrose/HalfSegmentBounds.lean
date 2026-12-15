import JSPPenrose.UniformJet
import JSPPenrose.CorrectionFactor

/-! Derivative gain on half segments. The late weight cancels the coefficient on the derivative transferred by parts. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.RestCorrection
open MeasureTheory Filter Set Metric
open scoped RealInnerProductSpace
open scoped Topology ContDiff ENNReal NNReal

local notation "E" => SpatialPoint
local notation "I" => SpatialIndex
local notation "∂ₑ" => partialDerivative

variable {T : Type*} {B : T → ℝ}

variable {K : Set E} {D : T → Density} {F : T → Source} {P : (E × E) →L[ℝ] E}

theorem Factored.avg_early (h : Factored K (ContinuousLinearMap.fst ℝ E E) F D)
    (hk : IsCompact K) (hf : Estimate B (fun r => (F r).fn))
    {w : ℝ → ℝ} (hw : ContDiff ℝ ∞ w) (n : ℕ) :
    Jet B n (fun r => (D r).avg w) := by
  induction n generalizing D w with
  | zero =>
    exact ⟨fun r => (D r).smooth_avg hw,
      avg_estimate hk h.support (h.bound hk hf) hw.continuous⟩
  | succ n ih =>
    refine ⟨fun r => (D r).smooth_avg hw,
      avg_estimate hk h.support (h.bound hk hf) hw.continuous,fun i => ?_⟩
    have ht : Factored K (ContinuousLinearMap.fst ℝ E E) F (fun r => (D r).dz i) :=
      h.tangent hk.isClosed (v := (0,spatialDirection i)) rfl
    apply (ih ht (hw.mul smooth_stretch)).congr
    intro r y
    rw [Density.partial_avg_dz _ hw i]

theorem Factored.avg_first (h : Factored K (ContinuousLinearMap.snd ℝ E E) F D)
    (hk : IsCompact K) (hf : Jet B 1 (fun r => (F r).fn))
    {w : ℝ → ℝ} (hw : ContDiff ℝ ∞ w) :
    Jet B 1 (fun r => (D r).avg w) := by
  refine ⟨fun r => (D r).smooth_avg hw,
    avg_estimate hk h.support (h.bound hk hf.bound) hw.continuous,fun i => ?_⟩
  have he : Estimate B (fun r => ((D r).dz i).fn) :=
    h.partial_bound hk (v := (0,spatialDirection i)) (i := i) rfl hf.bound (hf.part i).bound
  refine ⟨fun r => smooth_partial ((D r).smooth_avg hw) i,?_⟩
  have hs : ∀ r, ((D r).dz i).OnPairs K :=
    fun r => (h.support r).tangent hk.isClosed (0,spatialDirection i)
  apply (avg_estimate hk hs he (hw.mul smooth_stretch).continuous).congr
  intro r y
  rw [Density.partial_avg_dz _ hw i]

theorem Factored.avg_late (h : Factored K (ContinuousLinearMap.snd ℝ E E) F D)
    (hk : IsCompact K) (hf : Jet B 1 (fun r => (F r).fn)) :
    Jet B 2 (fun r => (D r).avg id) := by
  refine ⟨fun r => (D r).smooth_avg contDiff_id,
    (h.avg_first hk hf contDiff_id).bound,fun i => ?_⟩
  have ht : Factored K (ContinuousLinearMap.snd ℝ E E) F (fun r => (D r).dx i) :=
    h.tangent hk.isClosed (v := (spatialDirection i,0)) rfl
  apply (ht.avg_first hk hf (contDiff_const (c := (1:ℝ)))).congr
  intro r y
  rw [Density.partial_avg_dx]

end JSPPenrose.RestCorrection
