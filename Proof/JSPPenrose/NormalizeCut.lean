import JSPPenrose.NormalizeGreen

/-! Smooth scalar profiles on the entire initial manifold supported away from the compact core. -/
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

def endFunction (e : AsymptoticEnd X) (L : ℝ) (a : E → ℝ) (x : X) :=
  (1 - test e L x) * a (e.chart x)

structure Scalar (e : AsymptoticEnd X) (f : X → ℝ) (a : E → ℝ) : Prop where
  smooth : C∞ f
  near : ∀ x ∈ (𝓡∂ 3).boundary X, f =ᶠ[𝓝 x] fun _ => 0
  infinity : (f ∘ e.chart.symm) =ᶠ[𝓕] a

omit [T2Space X] in
lemma scalar (hL : 0 < L) (J : Plateau e (unitTest d) L) (ha : ContDiff ℝ ∞ a) :
    Scalar e (endFunction e L a) a := by
  have h := cap_test hL
  have he (x : X) (hx : x ∉ e.chart.source) :
      endFunction e L a =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [h.on_core J hx] with y hy
    rw [endFunction,test,hy,sub_self,zero_mul]
  constructor
  · intro x
    by_cases hx : x ∈ e.chart.source
    · exact (contMDiffAt_const.sub (h.reg J x)).mul (ha.contMDiff.contMDiffAt.comp x
        (e.chart_smooth.contMDiffAt (e.chart.open_source.mem_nhds hx)))
    exact contMDiffAt_const.congr_of_eventuallyEq (he x hx)
  · exact fun x hx => he x (by rw [e.chart_source]; exact notMem_compl_iff.mpr (e.boundary_subset hx))
  filter_upwards [far_target e,tendsto_norm_cocompact_atTop.eventually_gt_atTop (2*L)] with z hz hl
  simp only [Function.comp_apply,endFunction,test,(on_end (cap L) 1 (e := e)
    (e.chart.map_target hz)).self_of_nhds,e.chart.right_inv hz,cap,
    (rise_one hL hl).self_of_nhds,sub_self,sub_zero,one_mul]

omit [T2Space X] in
lemma Scalar.derivative (h : Scalar e f a) :
    ∀ᶠ z in 𝓕, ∀ w, δ f (𝐶.chart.symm z) (𝐶.inverseDifferential z w) = D a z w := by
  obtain ⟨K,hK,hh⟩ := mem_cocompact.mp h.infinity
  filter_upwards [far_target e,hK.compl_mem_cocompact] with z hz hk
  have he : (f ∘ e.chart.symm) =ᶠ[𝓝 z] a :=
    mem_of_superset (hK.isClosed.isOpen_compl.mem_nhds hk) hh
  intro w
  rw [← partial_scalar 𝐶 hz ((h.smooth _).mdifferentiableAt (by simp))]
  exact DFunLike.congr_fun he.fderiv_eq w

end Robinson.Normalization

end JSPPenrose.FixedProfileJet.ExhaustionData
