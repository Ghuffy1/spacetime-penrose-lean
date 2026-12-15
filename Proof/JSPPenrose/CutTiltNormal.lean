import JSPPenrose.CutTilt
import JSPPenrose.CutPlaneRate
import JSPPenrose.CutJointCalibration

/-! A pointwise estimate for the change of the weighted tangent trace in terms of the signed flux. -/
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

open TopologicalSpace

namespace Joint

variable {s t : joint d e W}


def normal (D : SmoothInitialData X) (p : Filled e) (x : X) :=
  D.surfaceNormalExtension p.cut (p.domain.outwardNormal D) x

def weight (D : SmoothInitialData X) (g f : X → ℝ) (x : X) := f x / speed D g x

def onLevel (D : SmoothInitialData X) (A : Operator X) (g f : X → ℝ) (x : X) :=
  f x * rateAt D A x (D.unitGradient g x)

def onCut (D : SmoothInitialData X) (p : Filled e) (A : Operator X) (f : X → ℝ) (x : X) :=
  f x * field D p.cut (p.domain.outwardNormal D) A x

lemma normal_unit (D : SmoothInitialData X) (p : Filled e) (hx : x ∈ p.cut.carrier) :
    D.metric.inner x (normal D p x) (normal D p x) = 1 := by
  rw [normal,SmoothInitialData.surfaceNormalExtension,dite_eq_left hx]
  exact ((p.domain.outwardNormal D).isUnitNormal ⟨x,hx⟩).1

lemma weight_pair (D : SmoothInitialData X) (p : Filled e) (g f : X → ℝ) (x : X) :
    f x * D.metric.inner x (D.unitGradient g x) (normal D p x) =
      weight D g f x * flux D p.domain g x := by
  rw [D.unitGradient_pairing,weight,div_eq_mul_inv,mul_assoc]
  rfl

lemma onCut_bound (h : Controls d A M) (p : Filled e) (hx : x ∈ p.cut.carrier) :
    |field d p.cut (p.domain.outwardNormal d) A x| ≤ M + M := by
  let Y := p.cut.embedded
  let z : p.cut.carrier := ⟨x,hx⟩
  rw [field_value d p.cut (p.domain.outwardNormal d) A z,tangent]
  exact (abs_add_le _ _).trans (add_le_add
    (h _ _ (diag Y d z 0)) (h _ _ (diag Y d z 1)))

lemma tilt_point (h : Controls d A M) (hm : 0 ≤ M) (ha : 0 < a)
    (hf : SmoothUnit f) (hr : ∀ x ∈ tsupport f, ∂₃ g x ≠ 0)
    (p : Filled e) (hx : x ∈ p.cut.carrier) :
    |onCut d p A f x - onLevel d A g f x| ≤ 2*M*a +
      M/a * (f x - weight d g f x * flux d p.domain g x) := by
  by_cases hz : f x = 0
  · simp only [onCut,onLevel,weight,hz,zero_div,zero_mul,sub_self,mul_zero,add_zero,abs_zero]
    positivity
  have hb := h.tilt hm ha (d.unitGradient_unit (hr x (subset_closure hz))) (normal_unit d p hx)
  have he : |onCut d p A f x - onLevel d A g f x| =
      f x * |d.metric.inner x (A x (d.unitGradient g x)) (d.unitGradient g x) -
      d.metric.inner x (A x (normal d p x)) (normal d p x)| := by
    change |f x * rateAt d A x (normal d p x) - f x * rateAt d A x (d.unitGradient g x)| = _
    rw [← mul_sub,abs_mul,abs_of_nonneg (hf.2 x).1,rateAt,rateAt,sub_sub_sub_cancel_left]
  rw [he,← weight_pair]
  refine (mul_le_mul_of_nonneg_left hb (hf.2 x).1).trans ?_
  have hl := mul_le_of_le_one_left (by positivity : 0 ≤ 2*M*a) (hf.2 x).2
  linarith only [hl]
end Joint


end Robinson.Cuts

end JSPPenrose.FixedProfileJet.ExhaustionData
