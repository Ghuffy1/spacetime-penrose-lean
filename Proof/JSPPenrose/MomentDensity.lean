import JSPPenrose.MomentReadout

/-! Scalar and covector density identities for all compact interior tests on one physical neighborhood. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.Moments
open Separation SmoothInitialData SmoothFlow FiberBundle Module Twist

variable {X : Type*} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
  {d : SmoothInitialData X} {R : Potentials d}
  {x y : X} {V W : SpatialVectorField X} {f g w : X → ℝ}
attribute [local instance] Separation.cutMeasurable Separation.cutBorel
local notation "δ" => mvfderiv (I := 𝓡∂ 3)
local notation "C∞" => ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞

variable {e : AsymptoticEnd X} {M : Separation.State (Slots d)}
open Normalization

namespace Local
open Patch
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 140000
local notation "E" => SpatialPoint
local notation "J" => SpatialIndex
local notation "Half" => Set.range (𝓡∂ 3)
local notation "Ω" => interior (Set.range (𝓡∂ 3))
variable {o : X} {z : E} {u v : E → ℝ} {i j k : J}
local notation "C" => extChartAt (𝓡∂ 3) o
local notation "D" => fderiv ℝ

namespace Window
variable (P : Window o)


variable {a : X → ℝ} {p : ∀ x : X, SpatialTangent x →L[ℝ] ℝ}
open ContinuousLinearMap
open JetRegularity (Lower Test)


local notation "I₀" => interiorSmoothCoordinateChart o
local notation "U₀" => SmoothCoordinateChart.chart (interiorSmoothCoordinateChart o)

variable {r : ℝ} {P}

variable {b : Option J → E → ℝ}

lemma integrable_restore (d : SmoothInitialData X) (hv : ContDiff ℝ ∞ v) (hf : InteriorTest f)
    (hu : ∀ y ∈ tsupport f, P.Room r y) :
    Integrable (fun x => f x * P.restore d v x) d.volume := by
  let : IsLocallyFiniteMeasure d.volume := d.volume_isLocallyFinite
  refine Continuous.integrable_of_hasCompactSupport (continuous_iff_continuousAt.mpr ?_)
    (hf.2.1.mul_right)
  intro x
  by_cases h : x ∈ tsupport f
  · exact hf.1.continuous.continuousAt.mul (((hu x h).1.restore_reg d hv).continuousAt)
  apply (continuousAt_const (y := (0:ℝ))).congr_of_eventuallyEq
  filter_upwards [(isClosed_tsupport f).isOpen_compl.mem_nhds h] with y hy
  simp [image_eq_zero_of_notMem_tsupport hy]

omit [T2Space X] in
lemma Matches.pair (h : P.Matches d b R x) (f a : X → ℝ) (p : ∀ y : X, SpatialTangent y →L[ℝ] ℝ) :
    f x * a x * P.restore d (b none) x +
      ∑ i, f x * P.coefficient d p i x * P.restore d (b (some i)) x =
        f x * (R.u x * a x + p x (R.Y x)) := by
  rw [h.scalar,h.vector,map_sum,mul_add,Finset.mul_sum]
  apply congrArg₂ (· + ·)
  · ring
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul,smul_eq_mul,coefficient]
  ring

lemma Readout.identity (B : P.Readout M w r b) (hf : InteriorTest f)
    (hu : ∀ y ∈ tsupport f, P.Room r y) (hr : ∀ y ∈ tsupport f, P.Matches d b R y)
    (ha : C∞ a) (hp : smoothCovector p) :
    M.L (test w a p f) = ∫ x, f x * (R.u x * a x + p x (R.Y x)) ∂d.volume := by
  have ht := multiply_test hf ha
  have ht' (i : J) := multiply_test hf (P.coefficient_reg d hp i)
  have hi (i : J) (_ : i ∈ Finset.univ) := integrable_restore d (B.smooth (some i))
    (ht' i).1 (fun y hy => hu _ ((ht' i).2 hy))
  have hv := integrable_restore d (B.smooth none) ht.1 (fun y hy => hu _ (ht.2 hy))
  rw [P.expand d w a f p (fun y hy => (hu _ hy).1),map_add,map_sum,
    B.scalar_value ht.1 (fun y hy => hu _ (ht.2 hy))]
  simp_rw [B.coefficient_value hf hu hp]
  rw [← integral_finsetSum _ hi,← integral_add hv (integrable_finsetSum _ hi)]
  apply integral_congr_ae
  refine Eventually.of_forall fun x => ?_
  by_cases h : x ∈ tsupport f
  · exact (hr x h).pair f a p
  simp [image_eq_zero_of_notMem_tsupport h]

end Window
end Local
end Robinson.Moments

end JSPPenrose.FixedProfileJet.ExhaustionData
