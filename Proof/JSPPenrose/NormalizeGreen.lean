import JSPPenrose.NormalizeGeneralFlux

/-! The limit of radial fluxes agrees with the physical integral of the divergence whenever the normal boundary term vanishes. -/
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

variable [ConnectedSpace X]

def test (e : AsymptoticEnd X) (L : ℝ) := lifted e (cap L) 1

omit [T2Space X] [ConnectedSpace X] in
lemma test_norm (e : AsymptoticEnd X) (L : ℝ) (x : X) : ‖test e L x‖ ≤ 1 := by
  rw [test,lifted]
  split
  · have h := rise_range L ‖e.chart x‖
    rw [cap,Real.norm_eq_abs,abs_le]
    constructor <;> linarith [h.1,h.2]
  simp

omit [T2Space X] [ConnectedSpace X] in
lemma test_one (e : AsymptoticEnd X) (x : X) : ∀ᶠ L in atTop, test e L x = 1 := by
  filter_upwards [eventually_gt_atTop ‖e.chart x‖] with L hL
  rw [test,lifted]
  split
  · exact (cap_test ((norm_nonneg _).trans_lt hL)).flat _ hL
  rfl

omit [ConnectedSpace X] in
lemma integral_cut (hd : e.HasRequiredDecay d) {f : X → ℝ} (hi : Integrable f d.volume) :
    Tendsto (fun L => ∫ x, test e L x * f x ∂d.volume) atTop (𝓝 (∫ x, f x ∂d.volume)) := by
  refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ hi.norm ?_
  · filter_upwards [large_cutoffs hd,eventually_gt_atTop (0:ℝ)] with L h hL
    exact ((cap_test hL).reg h).continuous.aestronglyMeasurable.mul hi.1
  · exact Eventually.of_forall fun L => Eventually.of_forall fun x => by
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (test_norm _ _ _)
  exact Eventually.of_forall fun x => tendsto_const_nhds.congr' ((test_one e x).mono fun L h =>
    by simp only [h,one_mul])

lemma green (e : AsymptoticEnd X) (hv : Regular V)
    (hb : ∀ x ∈ (𝓡∂ 3).boundary X, V x = 0)
    (J : Plateau e (unitTest d) L) (hL : 0 < L) (B : Twist.End e d) :
    Integrable (d.vectorGreenIntegrand V (test e L)) d.volume ∧
      (∫ x, d.vectorGreenIntegrand V (test e L) x ∂d.volume) = 0 := by
  have hf : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ (test e L) := (cap_test hL).reg J
  have hc : HasCompactSupport (test e L) := (cap_test hL).support B
  have hs : Regular (test e L • V) := fun x => (hf x).smul_section (hv x)
  have hk : IsCompact (closure {x | (test e L • V) x ≠ 0}) := by
    refine hc.of_isClosed_subset isClosed_closure (closure_mono ?_)
    intro x hx hz
    exact hx (show test e L x • V x = 0 by rw [hz,zero_smul])
  have he : d.vectorGreenIntegrand (test e L • V) (fun _ => 1) =
      d.vectorGreenIntegrand V (test e L) := by
    funext x
    simp only [vectorGreenIntegrand,mvfderiv_const,zero_apply,one_mul,zero_add]
    rw [d.vectorDivergence_smul ((hf x).mdifferentiableAt (by simp))
      ((hv x).mdifferentiableAt (by simp)),add_comm]
  obtain ⟨hi,_,ht⟩ := d.integral_vectorGreenIntegrand_eq_boundary e _ (fun _ => 1) hs hk
    contMDiff_const
  rw [he] at hi ht
  refine ⟨hi,?_⟩
  have hz : (∫ x in (𝓡∂ 3).boundary X, (1:ℝ) * d.boundaryNormalPairing (test e L • V) x
      ∂d.surfaceAreaMeasure) = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun x hx => ?_
    rw [boundaryNormalPairing,dite_eq_left hx,show (test e L • V) x = 0 by
      change test e L x • V x = 0; rw [hb x hx,smul_zero],map_zero,zero_apply,mul_zero]
  rwa [hz,neg_zero] at ht

end Robinson.Normalization

end JSPPenrose.FixedProfileJet.ExhaustionData
