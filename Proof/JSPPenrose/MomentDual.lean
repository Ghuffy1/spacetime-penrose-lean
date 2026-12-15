import JSPPenrose.MomentFrame

/-! The cutoff coordinates and fields give dual frames wherever the cutoff is locally one. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.Moments
open Separation SmoothInitialData SmoothFlow FiberBundle Module Twist

variable {X : Type*} [TopologicalSpace X]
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


open ContinuousLinearMap

def dual (P : Window o) (d : SmoothInitialData X) (i : J) := d.gradient (P.slot i)

lemma dual_reg (d : SmoothInitialData X) (i : J) : Regular (P.dual d i) :=
  fun x => d.gradient_smooth (P.slot_reg i x)

variable {P}

lemma Flat.dual_frame (h : P.Flat x) (d : SmoothInitialData X) (v : SpatialTangent x) :
    ∑ i, d.metric.inner x (P.field i x) v • P.dual d i x = v := by
  let : RiemannianBundle (SpatialTangent : X → Type _) := ⟨d.metric.toRiemannianMetric⟩
  apply ext_inner_right ℝ
  intro z
  change d.metric.inner x (∑ i, d.metric.inner x (P.field i x) v • P.dual d i x) z =
    d.metric.inner x v z
  have he := congrArg (fun y => d.metric.inner x y v) (h.frame z)
  change d.metric.inner x (∑ i, δ (P.slot i) x z • P.field i x) v = d.metric.inner x z v at he
  rw [d.metric.symm x v z,← he]
  simp only [map_sum,map_smul,_root_.sum_apply,smul_apply,smul_eq_mul,dual,d.gradient_pairing,mul_comm]

lemma Flat.covector (h : P.Flat x) (d : SmoothInitialData X) (v : SpatialTangent x)
    (p : SpatialTangent x →L[ℝ] ℝ) :
    ∑ i, p (P.dual d i x) * d.metric.inner x (P.field i x) v = p v := by
  have he := congrArg p (h.dual_frame d v)
  simpa only [map_sum,map_smul,smul_eq_mul,mul_comm] using he

lemma Flat.gradient (h : P.Flat x) (d : SmoothInitialData X) (f : X → ℝ) :
    ∑ i, δ f x (P.field i x) • P.dual d i x = d.gradient f x := by
  have he := h.dual_frame d (d.gradient f x)
  simpa only [d.metric.symm x _ (d.gradient f x),d.gradient_pairing] using he

end Window
end Local
end Robinson.Moments

end JSPPenrose.FixedProfileJet.ExhaustionData
