import JSPPenrose.EndJetLapseEquation

/-! The physical end and the intrinsic stationary equations give a common constant limit with the required weighted falloff, before charge normalization. -/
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


local notation "𝑔" => e.metricInCoordinates d
local notation "𝑘" => e.tensorInCoordinates d
local notation "𝐶" => e.toSmoothCoordinateChart
local notation "𝑈" => pairField e.toSmoothCoordinateChart R

local notation "s₃" => spatialDirection
local notation "G₀" => e.toSmoothCoordinateChart.metricInCoordinates d
local notation "K₀" => e.toSmoothCoordinateChart.tensorInCoordinates d
local notation "x₀" => e.toSmoothCoordinateChart.chart.symm z
local notation "I₀" => e.toSmoothCoordinateChart.inverseDifferential z

lemma partial_second {f : E → ℝ} (hf : ContDiffAt ℝ 2 f z) (i j : I₃) :
    partialDerivative i (partialDerivative j f) z = D (D f) z (s₃ i) (s₃ j) := by
  have h := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  unfold partialDerivative
  rw [fderiv_clm_apply h (differentiableAt_const _)]
  simp

lemma lapse_control (hd : e.HasRequiredDecay d) (H : Twist.Equations R) :
    D (D (time 𝑈)) =o[𝓕] target 𝑈 := by
  apply basis_small (EuclideanSpace.basisFun I₃ ℝ)
  intro i
  apply basis_small (EuclideanSpace.basisFun I₃ ℝ)
  intro j
  rw [EuclideanSpace.basisFun_apply,EuclideanSpace.basisFun_apply]
  have ht := time_slope (coefficients hd R).regular
  have hb (l : I₃) : (fun z => partialDerivative l (R.u ∘ e.chart.symm) z) =O[𝓕] size 𝑈 :=
    fixed_big ht (s₃ l)
  have hg := small_sum fun l => mul_low 𝑈 (christoffel hd l i j).1 (hb l)
  apply ((force_rate hd H i j).add hg).congr' _ EventuallyEq.rfl
  filter_upwards [Twist.far_target e,(coefficients hd R).regular] with z hz hreg
  have hh := coordinate_equation H hz i j
  have hs : ContDiffAt ℝ 2 (R.u ∘ e.chart.symm) z := hreg.fst
  rw [coordinateHessian,partial_second hs] at hh
  exact (sub_eq_iff_eq_add.mp hh).symm

theorem system (hd : e.HasRequiredDecay d) (H : Twist.Equations R) (nn : ∀ x, 0 ≤ R.u x) :
    System 𝑈 := by
  have hc := (coefficients hd R).regular
  exact assemble hc (causal hd H nn) (combine hc (lapse_control hd H) (shift_control hd H))

theorem physical_limit (hd : e.HasRequiredDecay d) (H : Twist.Equations R) (nn : ∀ x, 0 ≤ R.u x) :
    ∃ (t : ℝ) (v : E), Twist.Falloff (R.u ∘ e.chart.symm) t ∧
      Twist.Falloff (𝐶.vectorInCoordinates R.Y) v := by
  obtain ⟨⟨t,v⟩,h⟩ := (system hd H nn).limit
  exact ⟨t,v,h.comp (contDiff_fst.contDiffAt),h.comp (contDiff_snd.contDiffAt)⟩

end Robinson.EndJet

end JSPPenrose.FixedProfileJet.ExhaustionData
