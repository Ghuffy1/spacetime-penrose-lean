import JSPPenrose.EndJetChart

/-! The raised second fundamental form and its quadratic term have the required end rates. -/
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

def raised (c : SmoothCoordinateChart X) (d : SmoothInitialData X) (v z : E) :=
  c.vectorInCoordinates (Twist.raised d (SmoothFlow.frame c v)) z

lemma raised_at (d : SmoothInitialData X) (hz : z ∈ c.chart.target) (v : E) :
    c.inverseDifferential z (raised c d v z) =
      Twist.shape d (c.chart.symm z) (c.inverseDifferential z v) := by
  rw [raised,c.inverseDifferential_vectorInCoordinates _ hz,Twist.raised,frame_at c v hz]

lemma raised_rate (hd : e.HasRequiredDecay d) (v : E) : raised 𝐶 d v =o[𝓕] low := by
  apply (raise_big (form_regular hd).1 _).trans_isLittleO
  apply (apply_small (tensor_rates hd).1 v).congr' _ EventuallyEq.rfl
  filter_upwards [Twist.far_target e] with z hz
  ext1 w
  rw [form_at,tensor_at,raised_at d hz,Twist.shape_pair]

lemma quadratic_rate (hd : e.HasRequiredDecay d) (v w : E) :
    (fun z => tensorForm 𝐶 d z (raised 𝐶 d v z) w) =o[𝓕] high := by
  have h := little_big (tensor_rates hd).1 (raised_rate hd v).isBigO
  exact (apply_small h w).trans_isBigO low_twice

lemma causal (hd : e.HasRequiredDecay d) (H : Twist.Equations R) (nn : ∀ x, 0 ≤ R.u x) :
    ∀ᶠ z in 𝓕, ‖𝑈 z‖ ≤ 2 * (𝑈 z).1 := by
  filter_upwards [Twist.far_target e,coercive (form_regular hd).1] with z hz hg
  have hn := (H.active (𝐶.chart.symm z)).2.1
  have he := hg (𝐶.vectorInCoordinates R.Y z)
  rw [form_at,𝐶.inverseDifferential_vectorInCoordinates _ hz] at he
  have hu := nn (𝐶.chart.symm z)
  rw [Prod.norm_def]
  change max ‖R.u (𝐶.chart.symm z)‖ ‖𝐶.vectorInCoordinates R.Y z‖ ≤ 2 * R.u (𝐶.chart.symm z)
  rw [Real.norm_of_nonneg hu]
  refine max_le (by linarith) (le_of_sq_le_sq ?_ (by positivity))
  unfold Potentials.N at hn
  nlinarith only [he,hn,sq_nonneg (R.u (𝐶.chart.symm z))]

end Robinson.EndJet

end JSPPenrose.FixedProfileJet.ExhaustionData
