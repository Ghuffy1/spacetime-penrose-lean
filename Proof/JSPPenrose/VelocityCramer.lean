import JSPPenrose.VelocityLocal

/-! Solving a varying pointwise nondegenerate linear system preserves all local scalar jets. -/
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

namespace Velocity
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 110000

open Feasible Parallel ContinuousLinearMap
variable {n : ℕ} {F G : ℝ → X → ℝ} {a b c : X → ℝ}
local notation "SD" => ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞

omit [T2Space X]
variable {ι : Type*} {U : ι → ℝ → X → ℝ} {u : ι → X → ℝ}

lemma Jet.sum (s : Finset ι) (h : ∀ i, Jet (U i) (u i)) :
    Jet (fun t y => ∑ i ∈ s, U i t y) (fun y => ∑ i ∈ s, u i y) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact Jet.const 0
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih

lemma Admits.sum (s : Finset ι) (h : ∀ i, Admits x (U i)) :
    Admits x (fun t y => ∑ i ∈ s, U i t y) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact Admits.const _ 0
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih

lemma Admits.prod (s : Finset ι) (h : ∀ i, Admits x (U i)) :
    Admits x (fun t y => ∏ i ∈ s, U i t y) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    exact Admits.const _ 1
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (h i).mul ih

variable [Fintype ι] [DecidableEq ι] {L : ℝ → X → Matrix ι ι ℝ}
  {v b₁ : ℝ → X → ι → ℝ}

lemma Admits.det (h : ∀ i j, Admits x (fun t y => L t y i j)) :
    Admits x (fun t y => (L t y).det) := by
  simp_rw [Matrix.det_apply']
  apply Admits.sum
  intro σ
  apply Admits.mul (Admits.const _ _)
  apply Admits.prod
  exact fun _ => h _ _

lemma Admits.cramer (h : ∀ i j, Admits x (fun t y => L t y i j))
    (hb : ∀ i, Admits x (fun t y => b₁ t y i)) (i : ι) :
    Admits x (fun t y => (L t y).cramer (b₁ t y) i) := by
  simp_rw [Matrix.cramer_apply]
  apply Admits.det
  intro j k
  by_cases hk : k = i
  · simpa only [Matrix.updateCol_apply,if_pos hk] using hb j
  simpa only [Matrix.updateCol_apply,if_neg hk] using h j k

open Matrix in
lemma Admits.solve (h : ∀ i j, Admits x (fun t y => L t y i j))
    (hb : ∀ i, Admits x (fun t y => b₁ t y i))
    (he : ∀ᶠ y in 𝓝 x, ∀ t, (L t y).det ≠ 0 ∧ L t y *ᵥ v t y = b₁ t y)
    (i : ι) : Admits x (fun t y => v t y i) := by
  have hn := he.mono fun _ hy t => (hy t).1
  apply (((Admits.det h).inv hn).mul (Admits.cramer h hb i)).local_eq
  filter_upwards [he] with y hy t
  rw [← (hy t).2,cramer_eq_adjugate_mulVec,mulVec_mulVec,adjugate_mul,smul_mulVec,
    one_mulVec,Pi.smul_apply,smul_eq_mul,inv_mul_cancel_left₀ (hy t).1]

end Velocity
end Robinson.Moments

end JSPPenrose.FixedProfileJet.ExhaustionData
