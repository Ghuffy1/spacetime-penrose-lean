import JSPPenrose.AreaRigidity
import JSPPenrose.CutEndArea

/-! Smooth symmetric quadratic probes bounded on the unit tangent bundle. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.Cuts
open AMOuter.Minimum
open scoped RealInnerProductSpace
variable {X : Type*} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
    {d D : SmoothInitialData X} {E K : Set X} {f g u v : X → ℝ} {x : X} {t a b ε : ℝ}
attribute [local instance] AMOuter.Minimum.minMeasurable AMOuter.Minimum.minBorel
local notation "C∞" => ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞
local notation "∂₃" => mvfderiv (I := 𝓡∂ 3)

variable {η : X → ℝ}

open SmoothPositivePartApproximation

variable {G H : Set X} {F Q : ℕ → X → ℝ}
    {κ : ℕ → ℝ}

variable {Z : ℕ → Set X} {W : CompactExhaustion X} {φ : ℕ → ℕ}


variable {C : ClosedSurface X} {e : AsymptoticEnd X}
variable {R : EndEnclosure C ((𝓡∂ 3).boundary X) e}
    {U : Set X} {r : ℝ}

open scoped Classical


variable {p p' : Filled e} {P : ℕ → Filled e}
open Moments Moments.Parallel Moments.Velocity Moments.Velocity.AreaChange
open ContinuousLinearMap
variable {A L : Operator X} {M : ℝ}

def Controls (d : SmoothInitialData X) (A : Operator X) (M : ℝ) :=
  ∀ (x : X) (v : SpatialTangent x), d.metric.inner x v v = 1 →
    |d.metric.inner x (A x v) v| ≤ M

def tests (d : SmoothInitialData X) : Submodule ℝ (Operator X) where
  carrier := {A | SmoothOp A ∧ Dust.Symmetric d A ∧ ∃ M ≥ 0, Controls d A M}
  zero_mem' := ⟨Dust.reg_zero,Dust.sym_zero d,0,le_rfl,by
    intro x v hv
    simp⟩
  add_mem' := by
    rintro A L ⟨ha,hs,c,hc,h⟩ ⟨hl,ht,b,hb,k⟩
    refine ⟨Directions.add_reg ha hl,Directions.add_symmetric hs ht,c+b,add_nonneg hc hb,?_⟩
    intro x v hv
    simp only [Pi.add_apply,add_apply,map_add]
    exact (abs_add_le _ _).trans (add_le_add (h x v hv) (k x v hv))
  smul_mem' := by
    rintro c A ⟨ha,hs,b,hb,h⟩
    refine ⟨Directions.scaled_reg c ha,Directions.scaled_symmetric c hs,|c| * b,
      mul_nonneg (abs_nonneg _) hb,?_⟩
    intro x v hv
    simp only [Pi.smul_apply,smul_apply,map_smul,smul_eq_mul,abs_mul]
    exact mul_le_mul_of_nonneg_left (h x v hv) (abs_nonneg _)

lemma compact_test (ha : SmoothOp A) (hs : Dust.Symmetric d A)
    (hz : ∀ᶠ x in cocompact X, A x = 0) : A ∈ tests d := by
  obtain ⟨K,hK,h⟩ := mem_cocompact.mp hz
  have hr : SmoothOp (Polynomial.product A) := fun V hv => ha _ (ha V hv)
  obtain ⟨a,ha'⟩ := hK.exists_bound_of_continuousOn (trace_reg d hr).continuous.continuousOn
  refine ⟨ha,hs,max 1 a,zero_le_one.trans (le_max_left _ _),?_⟩
  intro x v hv
  refine pair_bound ((square_bound hs hv).trans ?_) (hv.le.trans (le_max_left _ _))
  by_cases hx : x ∈ K
  · exact (le_abs_self _).trans ((ha' x hx).trans (le_max_right _ _))
  rw [Dust.trace,Polynomial.product,h hx,zero_comp,Dust.tr_nil]
  exact zero_le_one.trans (le_max_left _ _)

omit [T2Space X] in
lemma conformal_test (d : SmoothInitialData X) (hf : C∞ f) (hb : ∀ x, |f x| ≤ M) :
    Directions.Conformal.metric f ∈ tests d := by
  have H := Directions.Conformal.good d hf
  refine ⟨H.metric_reg,H.metric_symm,2*|M|,by positivity,?_⟩
  intro x v hv
  rw [Directions.Conformal.metric_apply,map_smul,smul_apply,smul_eq_mul,hv,mul_one,
    abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  exact mul_le_mul_of_nonneg_left ((hb x).trans (le_abs_self _)) (by norm_num)


end Robinson.Cuts

end JSPPenrose.FixedProfileJet.ExhaustionData
