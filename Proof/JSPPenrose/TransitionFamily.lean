import JSPPenrose.TimelikeSplice

/-! Compact families of rescaled first-order data with positive definite metric. -/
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


abbrev FirstData := CovariantTensor × CovariantTensor × (I → CovariantTensor)

def firstData (R : ℝ) (g k : TensorField) (x : E) : FirstData :=
  (g x,R • k x,fun a => Matrix.of fun i j => R * ∂ₑ a (fun z => g z i j) x)

structure PositiveFamily (S : Set FirstData) : Prop where
  compact : IsCompact S
  positive : ∀ d ∈ S, d.1.PosDef

variable {S T : Set FirstData} {g k u v : TensorField} {x : E}

theorem PositiveFamily.union (hs : PositiveFamily S) (ht : PositiveFamily T) :
    PositiveFamily (S ∪ T) := by
  refine ⟨hs.compact.union ht.compact,fun d hd => ?_⟩
  exact hd.elim (hs.positive d) (ht.positive d)

theorem firstData_congr (R : ℝ) (hg : g =ᶠ[𝓝 x] u) (hk : k x = v x) :
    firstData R g k x = firstData R u v x := by
  have h (i j : I) : (fun z => g z i j) =ᶠ[𝓝 x] fun z => u z i j :=
    hg.mono fun z hz => congrArg (fun A : CovariantTensor => A i j) hz
  simp only [firstData,hg.eq_of_nhds,hk,partialDerivative_congr (h _ _)]

theorem zoom_firstData {G K : Field} (h : Regular G) {R : ℝ} (hr : 0 < R) (z : E) :
    firstData R (toTensor (zoom R⁻¹ 1 G)) (toTensor (zoom R⁻¹ R⁻¹ K)) z =
      firstData 1 (toTensor G) (toTensor K) (R⁻¹ • z) := by
  apply Prod.ext
  · exact zoom_one _ _ _
  apply Prod.ext
  · ext i j
    change R * (R⁻¹ * K i j (R⁻¹ • z)) = 1 * K i j (R⁻¹ • z)
    rw [one_mul]
    exact mul_inv_cancel_left₀ hr.ne' _
  · funext a
    ext i j
    change R * ∂ₑ a (fun y => toTensor (zoom R⁻¹ 1 G) y i j) z =
      1 * ∂ₑ a (G i j) (R⁻¹ • z)
    rw [zoom_partial h,one_mul,one_mul,mul_inv_cancel_left₀ hr.ne']

end JSPPenrose.RestCorrection
