import JSPPenrose.SpacelikePatch

/-! Agreement of parametrizations near a point identifies the full initial data at the point. -/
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

local notation "V" => World
local notation "∂ᵥ" => spacePart


variable {x : E} {Y : E → E} {m s r : ℝ}

variable {t : E → ℝ} {N : E → V}

variable {p : E} {γ : ℝ} {P : E → E}

variable {u : E → ℝ} {Z Q : E → E}

theorem tangent_germ (m : ℝ) (ht : t =ᶠ[𝓝 x] u) (hy : Y =ᶠ[𝓝 x] Z) (i : I) :
    paramT m t Y i =ᶠ[𝓝 x] paramT m u Z i := by
  filter_upwards [ht.eventuallyEq_nhds,hy.eventuallyEq_nhds] with z ht' hy'
  simp only [paramT,spacePart,hy'.eq_of_nhds,ht'.fderiv_eq,hy'.fderiv_eq]

theorem frame_germ (m γ : ℝ) (ht : t =ᶠ[𝓝 x] u) (hy : Y =ᶠ[𝓝 x] Z) (hp : P x = Q x) :
    (spaceFrame m γ t Y P).metric x = (spaceFrame m γ u Z Q).metric x ∧
    (spaceFrame m γ t Y P).form x = (spaceFrame m γ u Z Q).form x := by
  have h (i : I) := (tangent_germ m ht hy i).eq_of_nhds
  have d (i : I) := (tangent_germ m ht hy i).fderiv_eq (𝕜 := ℝ)
  constructor
  · ext i j
    simp only [SliceFrame.metric,spaceFrame,paramFrame,spinFrame,h]
  · ext i j
    simp only [SliceFrame.form,spaceFrame,paramFrame,spinFrame,SliceFrame.cov,spacePart,
      shiftNormal,timeField,spaceField,d,h,hp,hy.eq_of_nhds]

end JSPPenrose.RestCorrection
