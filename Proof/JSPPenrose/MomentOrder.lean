import JSPPenrose.MomentComponents
import JSPPenrose.MomentDerivative

/-! Active contact slots give order zero actions on the chart, including compact sets meeting the boundary. -/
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

lemma contraction_bound (z : Ray d) (V : SpatialVectorField X) :
    |d.metric.inner z.base (V z.base) z.v| ≤ 1 + pair d V V z.base := by
  have h := d.metric_nonneg z.base (V z.base - z.v)
  have h' := d.metric_nonneg z.base (V z.base + z.v)
  simp only [map_sub,sub_apply,map_add,add_apply,d.metric.symm z.base z.v (V z.base)] at h h'
  unfold pair
  rw [abs_le]
  constructor <;> linarith only [h,h',z.unit,d.metric_nonneg z.base (V z.base)]

lemma load_bound (hw : C∞ w) (hpos : ∀ x, 0 < w x) (i : Option J) :
    Bdd (P.load d w i) := by
  let V := P.field (i.getD 0)
  let H := fun x => |P.χ x / w x| * (1 + pair d V V x)
  have hv := P.field_reg (i.getD 0)
  have hH : Continuous H := (P.reg.continuous.div hw.continuous
      (fun x => (hpos x).ne')).abs.mul (continuous_const.add (pair_reg d hv hv).continuous)
  obtain ⟨c,hc⟩ := P.compact.isCompact.exists_bound_of_continuousOn hH.continuousOn
  refine ⟨max c 0,?_⟩
  rintro (_|z)
  · cases i <;> simp [load,test]
  by_cases hz : z.base ∈ tsupport P.χ
  · apply le_trans _ (le_max_left _ _)
    apply le_trans _ (hc z.base hz)
    rw [Real.norm_eq_abs]
    apply le_trans _ (le_abs_self _)
    have h : |P.load d w i (some z)| ≤ |P.χ z.base / w z.base| * (1 + pair d V V z.base) := by
      cases i with
      | none =>
        simp only [load,test,Pi.zero_apply,zero_apply,add_zero,mul_one]
        exact le_mul_of_one_le_right (abs_nonneg _) (le_add_of_nonneg_right (d.metric_nonneg _ _))
      | some j =>
        simp only [load,test,zero_add,mul_div_right_comm,abs_mul]
        exact mul_le_mul_of_nonneg_left (contraction_bound z V) (abs_nonneg _)
    exact h
  · cases i <;> simp [load,test,image_eq_zero_of_notMem_tsupport hz]

theorem actions (M : Separation.State (Slots d)) (hw : C∞ w) (hpos : ∀ x, 0 < w x) (i : Option J) :
    Nonempty (JetRegularity.ValueAction P.grid (P.response M w i)) := by
  have : CompactSpace (↥(tsupport P.χ)) := isCompact_iff_compactSpace.mp P.compact
  have : Nonempty (↥(tsupport P.χ)) := ⟨⟨o,P.center⟩⟩
  exact M.observation (point o) P.grid (P.load_bound hw hpos i) (P.sampled w i)

end Window
end Local
end Robinson.Moments

end JSPPenrose.FixedProfileJet.ExhaustionData
