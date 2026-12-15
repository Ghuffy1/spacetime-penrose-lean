import JSPPenrose.MatchedMoments
import JSPPenrose.CutoffSourceEstimates

/-! A quantitative correction of the scaled commutators. Both correction families have one fixed support each, and the residuals are smaller than inverse radius. -/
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

variable {H L : Field}

structure LinearRepair (R B : T → ℝ) (H L : Field) where
  a : T → Field
  b : T → Field
  err : T → ℝ
  metric : Correction (shell 1 4) B 2 a
  tensor : Correction (shell 1 4) B 1 b
  decay : ∀ l : Filter T, Tendsto R l atTop → Tendsto (fun t => R t * err t) l (𝓝 0)
  scalar : ∀ n, Jet err n (fun t x => scalarCom (zoom (R t) 1 H) x - linearScalar (a t) x)
  vector : ∀ i n, Jet err n (fun t x =>
    vectorCom (zoom (R t) (R t) L) i x - linearMomentum (b t) i x)

theorem Matched.corrections (m : Matched H L) {R : T → ℝ}
    (hH : ShellField B band 2 (fun t => zoom (R t) 1 H))
    (hL : ShellField B band 1 (fun t => zoom (R t) (R t) L)) :
    Nonempty (LinearRepair R B H L) := by
  let F := fun t => m.scalar (R t)
  let V := fun t => m.vector (R t)
  have hf : Jet B 1 (fun t => (F t).fn) := scalarCom_jet hH
  have hv (i : I) : Jet B 1 (fun t => (V t i).fn) := vectorCom_jet hL i
  have h₁ (t : T) : tsupport (F t).fn ⊆ band := scalarCom_support _
  have h₂ (t : T) (i : I) : tsupport (V t i).fn ⊆ band := vectorCom_support _ _
  obtain ⟨a,b,ha,hb,hs,ht⟩ := annular_linear_correction zero_le_one (by norm_num)
    compact_band band_inside h₁ h₂ hf hv (error_controls F V)
  exact ⟨⟨a,b,fun t => errorSize (F t) (V t),ha,hb,fun _ h => m.error_small.comp h,hs,ht⟩⟩

end JSPPenrose.RestCorrection
