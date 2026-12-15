import JSPPenrose.MomentExpansion

/-! Boundedness for general scalar and covector tests on a window where the cutoff is one. -/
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


omit [T2Space X] [IsManifold (𝓡∂ 3) ∞ X] in
lemma multiply_test (hf : InteriorTest f) (ha : C∞ a) :
    InteriorTest (fun y => f y * a y) ∧ tsupport (fun y => f y * a y) ⊆ tsupport f := by
  have hs : tsupport (fun y => f y * a y) ⊆ tsupport f := by
    apply closure_mono
    intro y hy he
    exact hy (by simp [show f y = 0 from he])
  exact ⟨⟨hf.1.mul ha,hf.2.1.of_isClosed_subset (isClosed_tsupport _) hs,hs.trans hf.2.2⟩,hs⟩

omit [T2Space X] in
lemma bounded_product (hf : InteriorTest f) (h : Bdd (test (d := d) w a p P.χ))
    (hs : ∀ y ∈ tsupport f, P.Flat y) :
    Bdd (test (d := d) w a p f) := by
  obtain ⟨c,hc⟩ := h
  obtain ⟨b,hb⟩ := hf.2.1.isCompact.exists_bound_of_continuousOn hf.1.continuous.continuousOn
  refine ⟨max (b*c) 0,?_⟩
  rintro (_|z)
  · simp [test]
  by_cases hy : z.base ∈ tsupport f
  · have hy' := hc (some z)
    rw [test,(hs _ hy).2.self_of_nhds,one_mul] at hy'
    rw [test,mul_div_assoc,abs_mul]
    have hh : |f z.base| ≤ b := hb z.base hy
    exact (mul_le_mul hh hy' (abs_nonneg _) ((abs_nonneg _).trans hh)).trans (le_max_left _ _)
  simp [test,image_eq_zero_of_notMem_tsupport hy]

omit [T2Space X] in
lemma bounded (d : SmoothInitialData X) (hw : C∞ w) (hpos : ∀ x, 0 < w x)
    (ha : C∞ a) (hp : smoothCovector p) (hf : InteriorTest f) (hs : ∀ y ∈ tsupport f, P.Flat y) :
    Bdd (test (d := d) w a p f) := by
  rw [P.expand d w a f p hs]
  apply Bdd.add
  · obtain ⟨ht,hh⟩ := multiply_test hf ha
    exact P.bounded_product ht (P.load_bound (d := d) hw hpos none) (fun y hy => hs _ (hh hy))
  · apply (Separation.space (ι := Slots d)).sum_mem
    intro i _
    obtain ⟨ht,hh⟩ := multiply_test hf (P.coefficient_reg d hp i)
    exact P.bounded_product ht (P.load_bound (d := d) hw hpos (some i)) (fun y hy => hs _ (hh hy))

end Window
end Local
end Robinson.Moments

end JSPPenrose.FixedProfileJet.ExhaustionData
