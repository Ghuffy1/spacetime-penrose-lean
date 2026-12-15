import JSPPenrose.CutFirstMap
import JSPPenrose.CutFilledCompact

/-! The full collection of bounded first variations takes values in a fixed compact product on near minimizers. -/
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

def radius (d : SmoothInitialData X) (A : Operator X) : ℝ :=
  (project_mem d A).2.2.choose

omit [T2Space X] in
lemma radius_spec (d : SmoothInitialData X) (A : Operator X) :
    0 ≤ radius d A ∧ Controls d (project d A) (radius d A) :=
  (project_mem d A).2.2.choose_spec

lemma response_bound (d : SmoothInitialData X) (A : Operator X) (p : Filled e) :
    |response d p A| ≤ (radius d A + radius d A) * Filled.area d p := by
  let Y := p.cut.embedded
  let μ := Y.inducedAreaMeasure d
  let : IsFiniteMeasure μ := finite Y d
  have ha := project_mem d A
  have ht : Integrable (fun z => tangent Y d z (project d A)) μ :=
    AreaChange.integrable Y d ha.1 ha.2.1
  have hv (z) : |tangent Y d z (project d A)| ≤ radius d A + radius d A := by
    have h := (radius_spec d A).2
    exact (abs_add_le _ _).trans (add_le_add
      (h _ _ (diag Y d z 0)) (h _ _ (diag Y d z 1)))
  have hh := integral_mono ht.abs (integrable_const (radius d A + radius d A)) hv
  have hm : (∫ _z, radius d A + radius d A ∂μ) =
      (radius d A + radius d A) * Filled.area d p := by
    change _ = _ * Y.realArea d
    rw [area_one,integral_const,integral_const,smul_eq_mul,smul_eq_mul]
    unfold μ
    ring
  rw [hm] at hh
  exact abs_integral_le_integral_abs.trans hh

def boxRadius (d : SmoothInitialData X) (A : Operator X) :=
  (radius d A + radius d A) * (d.minimumSmoothEnclosingArea + 1)

def box (d : SmoothInitialData X) : Set (Operator X → ℝ) :=
  Set.pi univ (fun A => Icc (-(boxRadius d A)) (boxRadius d A))

lemma compact_box (d : SmoothInitialData X) : IsCompact (box d) :=
  isCompact_univ_pi fun _ => isCompact_Icc

lemma into_box (h : Filled.area d p ≤ d.minimumSmoothEnclosingArea + 1) :
    (response d p : Operator X → ℝ) ∈ box d := by
  intro A _
  have hn := (radius_spec d A).1
  exact abs_le.mp ((response_bound d A p).trans (mul_le_mul_of_nonneg_left h (add_nonneg hn hn)))


end Robinson.Cuts

end JSPPenrose.FixedProfileJet.ExhaustionData
