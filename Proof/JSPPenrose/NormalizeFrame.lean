import JSPPenrose.NormalizeStress
import JSPPenrose.NormalizeMomentum

/-! Construction of a smooth trace-reversed test with the prescribed spatial charge for every direction. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.Normalization
open SmoothFlow Develop ContinuousLinearMap Twist Mean RestCorrection
open scoped Develop.Instances RealInnerProductSpace
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 150000

local notation "E" => SpatialPoint
local notation "P" => ℝ × SpatialPoint
local notation "D" => fderiv ℝ
local notation "𝓕" => cocompact SpatialPoint
variable {x y z p v : E} {L t r c : ℝ}


open AsymptoticEnd EndJet SmoothInitialData Asymptotics
variable {X : Type*} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
  {d : SmoothInitialData X} {e : AsymptoticEnd X}
  {R : Potentials d}
local notation "𝐶" => e.toSmoothCoordinateChart
local notation "𝑢" => R.u ∘ e.chart.symm
local notation "𝑌" => e.toSmoothCoordinateChart.vectorInCoordinates R.Y
local notation "ρ" => e.toSmoothCoordinateChart.volumeDensity d
local notation "𝑔" => form e.toSmoothCoordinateChart d
local notation "𝑘" => tensorForm e.toSmoothCoordinateChart d


open Twist.FlatTest
variable [T2Space X]
attribute [local instance] normalMeasurable normalBorel

variable {V : SpatialVectorField X} {x₀ : X}
local notation "δ" => mvfderiv (I := 𝓡∂ 3)

variable {f g : X → ℝ} {a : E → ℝ}
local notation "C∞" => ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞

variable {U W : SpatialVectorField X} {p₀ : X}
local notation "I₃" => SpatialIndex


namespace Dyads

def dualFrame (d : SmoothInitialData X) (a : I₃ → X → ℝ) (i : I₃) :=
  d.gradient (a i)

def mix (d : SmoothInitialData X) (a : I₃ → X → ℝ) (b : I₃ → I₃ → X → ℝ) (i : I₃) :
    SpatialVectorField X := fun x => ∑ j, b i j x • dualFrame d a j x

lemma build (hd : e.HasRequiredDecay d) (p : E) : ∃ A : Dyads X,
    Matches e d A p := by
  obtain ⟨L,hL,J⟩ := ((eventually_gt_atTop (0:ℝ)).and (large_cutoffs hd)).exists
  let F := fun i => euclidean E (spatialDirection i)
  let a := fun i => endFunction e L (F i)
  let b := fun i j => endFunction e L (row p i j)
  have ha (i) : Scalar e (a i) (F i) := scalar hL J (F i).contDiff
  have hb (i j) : Scalar e (b i j) (row p i j) := scalar hL J (row_smooth p i j)
  have hl (i) : Regular (dualFrame d a i) := fun x => d.gradient_smooth ((ha i).smooth x)
  have hr (i) : Regular (mix d a b i) := fun x =>
    ContMDiffAt.sum_section fun j _ =>
      ((hb i j).smooth x).smul_section (hl j x)
  let A : Dyads X := ⟨dualFrame d a,mix d a b,hl,hr,fun i x hx => (ha i).gradient_zero d hx⟩
  refine ⟨A,?_⟩
  filter_upwards [eventually_all.mpr (fun i => (ha i).derivative),
    eventually_all.mpr (fun i => eventually_all.mpr (fun j => (hb i j).infinity))]
      with z hz hk v w
  let x := e.chart.symm z
  let I := 𝐶.inverseDifferential z
  have hleft (i : I₃) (u : E) : d.metric.inner x (A.left i x) (I u) = u i := by
    change d.metric.inner (𝐶.chart.symm z) (d.gradient (a i) (𝐶.chart.symm z))
      (𝐶.inverseDifferential z u) = _
    rw [d.gradient_pairing,hz i,(F i).fderiv]
    exact basis_inner u i
  have hright (i : I₃) (u : E) : d.metric.inner x (A.right i x) (I u) =
      (1/2:ℝ) * ⟪stress p (Mean.force 1 z) (spatialDirection i),u⟫ := by
    change d.metric.inner x (∑ j, b i j x • A.left j x) (I u) = _
    simp only [map_sum,sum_apply,map_smul,smul_apply,smul_eq_mul,hleft]
    rw [dot_components,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [show b i j x = _ from hk i j,row,mul_assoc]
  rw [formAt]
  refine Eq.trans ?_ (sym_pair p (Mean.force 1 z) v w)
  apply Finset.sum_congr rfl
  intro i _
  rw [hleft i v,hright i w,hright i v,hleft i w]

end Dyads
end Robinson.Normalization

end JSPPenrose.FixedProfileJet.ExhaustionData
