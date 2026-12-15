import JSPPenrose.SchwarzExampleBase
import JSPPenrose.SchwarzExampleOuter
import JSPPenrose.SchwarzExampleComplete
import JSPPenrose.SchwarzExampleEnergy
import JSPPenrose.SchwarzExampleCharges
import JSPPenrose.BrayExampleArea
import JSPPenrose.BrayExampleKruskal
import JSPPenrose.AMExampleScope
import JSPPenrose.PenroseOneEnd

/-! Sharpness of the connected inequality and the obstruction to disconnected rigidity. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace SchwarzExample
open scoped RealInnerProductSpace
local notation "V" => SpatialPoint
local notation "I₃" => 𝓡∂ 3
local notation "δ" => mvfderiv (I:=𝓡∂ 3)

variable {X : Type*} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]

namespace Base
variable (B : Base X) {p : X} {y : V}


theorem mass_two (q : ADMCharges (B.e.metricInCoordinates B.d) (B.e.tensorInCoordinates B.d)) :
    q.energy = 2 ∧ q.momentum = 0 ∧ q.mass = 2 := by
  obtain ⟨t,he,hp⟩ := B.charges
  have hE := (q.energy_unique t).trans he
  have hP := (q.momentum_unique t).trans hp
  refine ⟨hE,hP,?_⟩
  rw [ADMCharges.mass,invariantMass,hE,hP,norm_zero,zero_pow (by decide : 2 ≠ 0),
    sub_zero,Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]

theorem radius_eq : penroseAreaRadius (64 * Real.pi) = 2 := by
  have h : (64 * Real.pi) / (16 * Real.pi) = 2^2 := by
    field_simp
    ring
  rw [penroseAreaRadius,h,Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]

theorem radius_lower : 2 ≤ penroseAreaRadius B.d.minimumSmoothEnclosingArea := by
  have h := Real.sqrt_le_sqrt (div_le_div_of_nonneg_right B.area_lower
    (by positivity : 0 ≤ 16 * Real.pi))
  exact radius_eq.ge.trans h

/-- For the connected model, the lower bound from radial projection saturates
the Penrose inequality. The realization is obtained by applying rigidity. -/
theorem sharp [ConnectedSpace X] (q : ADMCharges (B.e.metricInCoordinates B.d)
    (B.e.tensorInCoordinates B.d)) :
    B.d.minimumSmoothEnclosingArea = 64 * Real.pi ∧
    q.mass = penroseAreaRadius B.d.minimumSmoothEnclosingArea ∧
    ∃ A, Robinson.Patch.Realizes B.d q.mass A := by
  obtain ⟨_,hle,hreal⟩ := (spacetime_penrose_nonempty B.d B.e B.complete B.decay
    B.integrable B.dominant B.horizon B.marginal B.outermost).2 q
  have he := (B.mass_two q).2.2
  have heq := le_antisymm (he.le.trans B.radius_lower) hle
  refine ⟨?_,heq,hreal heq⟩
  have ha : 0 ≤ B.d.minimumSmoothEnclosingArea :=
    le_trans (by positivity : (0:ℝ) ≤ 64 * Real.pi) B.area_lower
  rw [he,penroseAreaRadius] at heq
  have hs := Real.sq_sqrt (div_nonneg ha (by positivity : 0 ≤ 16 * Real.pi))
  rw [← heq] at hs
  have hh := (div_eq_iff (by positivity : 16 * Real.pi ≠ 0)).mp hs.symm
  linarith

/-- For the disconnected model no realization exists at the computed mass.
The lower area bound alone rules out the conjunction in the question. -/
theorem obstruction (h : B.Cᶜ.Nonempty)
    (q : ADMCharges (B.e.metricInCoordinates B.d) (B.e.tensorInCoordinates B.d)) :
    ¬ (penroseAreaRadius B.d.minimumSmoothEnclosingArea ≤ q.mass ∧
        (q.mass = penroseAreaRadius B.d.minimumSmoothEnclosingArea →
          SchwarzschildRealization B.d q.mass)) := by
  rintro ⟨hle,hr⟩
  have he := (B.mass_two q).2.2
  rcases hr (le_antisymm (he.le.trans B.radius_lower) hle) with ⟨hz,_⟩ | hs
  · linarith
  · exact B.no_kruskal h _ hs

end Base

end SchwarzExample

end JSPPenrose.FixedProfileJet.ExhaustionData
