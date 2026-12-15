import JSPPenrose.EndJetMatter
import JSPPenrose.EndJetTensorLie
import JSPPenrose.EndJetShape

/-! Each lower order term in the stationary lapse equation is small relative to the first jet. -/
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

def currentMetric (c : SmoothCoordinateChart X) (R : Potentials d) (v z : E) :=
  form c d z (c.vectorInCoordinates R.Y z) v

lemma metric_big (hd : e.HasRequiredDecay d) (v : E) :
    currentMetric 𝐶 R v =O[𝓕] dataSize 𝑈 := by
  have h : form 𝐶 d =O[𝓕] fun _ => (1:ℝ) := by
    apply IsBigO.of_bound (‖euclidean E‖ + 1)
    filter_upwards [(form_regular hd).1.norm.eventually_le_const (lt_add_one _)] with z hz
    rw [norm_one,mul_one]
    exact hz
  have hv := shift_bound 𝑈
  have hm := (bilinear_big (form 𝐶 d) (shift 𝑈)).trans (h.norm_left.mul hv.norm_left)
  exact (fixed_big hm v).congr_right fun z => one_mul _

lemma lie_small (hd : e.HasRequiredDecay d) (v w : E) :
    (fun z => tensorLie 𝑈 (tensorForm 𝐶 d) z v w) =o[𝓕] target 𝑈 := by
  have H := coefficients hd R
  have ht := H.regular
  have A := shift_slope ht
  have hv := fixed_big A v
  have hw := fixed_big A w
  have h₁ := apply_small (apply_small (little_big H.dk (shift_bound 𝑈)) v) w
  rw [weight_cancel] at h₁
  exact (h₁.add (apply_small (little_big H.k0 hv) w)).add (little_big (apply_small H.k0 v) hw)

def bulk (e : AsymptoticEnd X) (d : SmoothInitialData X) (i j : I₃) (z : E) :=
  coordinateRicci (e.metricInCoordinates d) z i j +
    JSPPenrose.tensorTrace (e.metricInCoordinates d) (e.tensorInCoordinates d) z *
      tensorForm e.toSmoothCoordinateChart d z (spatialDirection i) (spatialDirection j) -
    2 * tensorForm e.toSmoothCoordinateChart d z
      (raised e.toSmoothCoordinateChart d (spatialDirection i) z) (spatialDirection j)

lemma bulk_rate (hd : e.HasRequiredDecay d) (i j : I₃) : bulk e d i j =o[𝓕] high :=
  ((ricci_decay hd i j).add (small_square (trace_rate hd) (apply_small
    (apply_small (tensor_rates hd).1 (spatialDirection i)) (spatialDirection j)))).sub
  ((quadratic_rate hd (spatialDirection i) (spatialDirection j)).const_mul_left 2)

def currentTerm (e : AsymptoticEnd X) (R : Potentials d) (i j : I₃) (z : E) :=
  currentMetric e.toSmoothCoordinateChart R (spatialDirection i) z *
    momentumDensity (e.metricInCoordinates d) (e.tensorInCoordinates d) z j

lemma current_rate (hd : e.HasRequiredDecay d) (H : Twist.Equations R)
    (i j : I₃) : currentTerm e R i j =o[𝓕] target 𝑈 := by
  have he := mul_high 𝑈 (momentum hd (fun x => (H.active x).1) j)
    (metric_big (R := R) hd (spatialDirection i))
  exact he.congr_left fun z => mul_comm _ _

def forceTerm (e : AsymptoticEnd X) (R : Potentials d) (i j : I₃) (z : E) :=
  R.u (e.chart.symm z) * bulk e d i j z +
    (currentTerm e R i j z + currentTerm e R j i z) / 2 -
    tensorLie (pairField e.toSmoothCoordinateChart R)
      (tensorForm e.toSmoothCoordinateChart d) z (spatialDirection i) (spatialDirection j)

lemma force_rate (hd : e.HasRequiredDecay d) (H : Twist.Equations R)
    (i j : I₃) : forceTerm e R i j =o[𝓕] target 𝑈 := by
  have hh := mul_high 𝑈 (bulk_rate hd i j) (time_bound 𝑈)
  have hm := ((current_rate hd H i j).add (current_rate hd H j i)).const_mul_left (1/2)
  have hl := lie_small (R := R) hd (spatialDirection i) (spatialDirection j)
  refine ((hh.add hm).sub hl).congr_left fun z => ?_
  change bulk e d i j z * R.u (e.chart.symm z) + (1/2) *
    (currentTerm e R i j z + currentTerm e R j i z) - _ = _
  unfold forceTerm
  ring

end Robinson.EndJet

end JSPPenrose.FixedProfileJet.ExhaustionData
