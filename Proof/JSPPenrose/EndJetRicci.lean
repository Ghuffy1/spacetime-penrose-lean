import JSPPenrose.EndJetPowers
import JSPPenrose.EndJetBasis
import JSPPenrose.ConnectionDerivativeBounds

/-! Sharp little-oh rates for the curvature entries from the first derivatives of the connection. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.EndJet
open SmoothFlow Develop ContinuousLinearMap
open scoped Develop.Instances RealInnerProductSpace
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 155000

local notation "E" => SpatialPoint
local notation "P" => ℝ × SpatialPoint
local notation "D" => fderiv ℝ
variable {x y z v w : E} {r t s ε A C : ℝ}
variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  {F : E → P}


open Asymptotics
local notation "𝓕" => cocompact SpatialPoint
variable {f : E → G} {a b : E → ℝ}

open AsymptoticEnd Matrix
open scoped Matrix.Norms.Elementwise
variable {X : Type*} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
  {d : SmoothInitialData X} {e : AsymptoticEnd X}
  {R : Potentials d}

local notation "B" => Develop.Form SpatialPoint
variable {c : SmoothCoordinateChart X}
open SmoothInitialData


local notation "I₃" => SpatialIndex


lemma small_sum {ι : Type*} [Fintype ι] {t : ι → E → ℝ}
    (h : ∀ i, t i =o[𝓕] a) :
    (fun z => ∑ i, t i z) =o[𝓕] a := by
  have hh : (∑ i, t i) =o[𝓕] a := IsLittleO.sum fun i _ => h i
  exact hh.congr_left fun z => by rw [Finset.sum_apply]

lemma small_square (ha : a =o[𝓕] low) (hb : b =o[𝓕] low) :
    (fun z => a z * b z) =o[𝓕] high :=
  (ha.mul hb).trans_isBigO low_twice

lemma unit_mul {c : E → ℝ} (ha : a =O[𝓕] fun _ => (1:ℝ)) (hb : b =o[𝓕] c) :
    (fun z => a z * b z) =o[𝓕] c :=
  (ha.mul_isLittleO hb).congr_right fun _ => one_mul _

lemma christoffel (hd : e.HasRequiredDecay d) (i j k : I₃) :
    (fun z => coordinateChristoffel (e.metricInCoordinates d) z i j k) =o[𝓕] low ∧
    D (fun z => coordinateChristoffel (e.metricInCoordinates d) z i j k) =o[𝓕] high := by
  obtain ⟨q,hq,C,_,r,_,_,hb⟩ := e.exists_connection_derivative_decay d hd
  have h : ∀ᶠ y in 𝓕, r < ‖y‖ := tendsto_norm_cocompact_atTop.eventually_gt_atTop r
  constructor
  · apply power (C := C) hq low_power
    filter_upwards [h] with y hy
    rw [add_comm (1:ℝ) q]
    exact ((hb y hy).2.2 i j k).1
  apply power (C := C) hq high_power
  filter_upwards [h] with y hy
  rw [add_comm (2:ℝ) q]
  exact ((hb y hy).2.2 i j k).2

lemma ricci_decay (hd : e.HasRequiredDecay d) (i j : I₃) :
    (fun z => coordinateRicci (e.metricInCoordinates d) z i j) =o[𝓕] high := by
  have h₁ (i j k) := (christoffel hd i j k).1
  have h₂ (l i j k) :
      (fun z => partialDerivative l
        (fun y => coordinateChristoffel (e.metricInCoordinates d) y i j k) z) =o[𝓕] high :=
    apply_small (christoffel hd i j k).2 (spatialDirection l)
  unfold coordinateRicci
  exact (small_sum (fun l => (h₂ l l i j).sub (h₂ j l i l))).add
    (small_sum fun l => small_sum fun u =>
      (small_square (h₁ l l u) (h₁ u i j)).sub (small_square (h₁ l j u) (h₁ u i l)))

end Robinson.EndJet

end JSPPenrose.FixedProfileJet.ExhaustionData
