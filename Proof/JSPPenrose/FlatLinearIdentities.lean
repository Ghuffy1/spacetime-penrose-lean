import JSPPenrose.ConnectionFirstOrder

/-! Flat contractions of the differentiated connection and tensor divergence agree with the linear operators used in the annulus. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 360000
namespace JSPPenrose.RestCorrection
open MeasureTheory Filter Set Metric Asymptotics
open scoped RealInnerProductSpace Matrix.Norms.Elementwise
open scoped Topology ContDiff ENNReal NNReal

local notation "E" => SpatialPoint
local notation "I" => SpatialIndex
local notation "∂ₑ" => partialDerivative

def linearRicci (A : Field) (i j : I) (x : E) : ℝ :=
  ∑ a, (∂ₑ a (connectionTerms A i j a) x / 2 - ∂ₑ j (connectionTerms A i a a) x / 2)

variable {A : Field}

theorem regular_flat_trace (h : Regular A) : ContDiff ℝ ∞ (traceFlat A) :=
  ContDiff.sum fun i _ => h i i

theorem flat_linear_vector (h : Regular A) (i : I) (x : E) :
    linearMomentum A i x =
      (∑ j, ∂ₑ j (A i j) x) - ∂ₑ i (traceFlat A) x := by
  have he (j : I) : ∂ₑ j (traceChange 1 A i j) x =
      ∂ₑ j (A i j) x - if i = j then ∂ₑ i (traceFlat A) x else 0 := by
    by_cases hij : i = j
    · subst j
      unfold traceChange
      simp only [↓reduceIte,one_mul]
      exact part_sub (h i i) (regular_flat_trace h) i x
    · unfold traceChange
      simp [hij]
  unfold linearMomentum
  simp_rw [he]
  rw [Finset.sum_sub_distrib]
  simp

theorem flat_linear_scalar (h : Regular A) (x : E) :
    linearScalar A x = ∑ i, ∑ a,
      (∂ₑ i (∂ₑ a (A i a)) x - ∂ₑ i (∂ₑ i (A a a)) x) := by
  unfold linearScalar doubleDiv
  apply Finset.sum_congr rfl
  intro i _
  have he : (fun y => ∑ j, ∂ₑ j (traceChange 1 A i j) y) =
      fun y => (∑ j, ∂ₑ j (A i j) y) - ∂ₑ i (traceFlat A) y :=
    funext (flat_linear_vector h i)
  have ht : ∂ₑ i (traceFlat A) = (fun y => ∑ j, ∂ₑ i (A j j) y) :=
    funext (part_sum (s := Finset.univ) (F := fun j => A j j) (fun j => h j j) i)
  have hu (j : I) := smooth_partial (h i j) j
  have hv (j : I) := smooth_partial (h j j) i
  rw [← part_sum (F := fun j => ∂ₑ j (traceChange 1 A i j))
    (fun j => smooth_partial (h.trace 1 i j) j),he,ht,
    part_sub (ContDiff.sum (s := Finset.univ) fun j _ => hu j)
      (ContDiff.sum (s := Finset.univ) fun j _ => hv j),
    part_sum hu,part_sum hv,Finset.sum_sub_distrib]

theorem flat_ricci_contract (h : Regular A) (x : E) :
    (∑ i, linearRicci A i i x) = linearScalar A x := by
  let F := fun i a => ∂ₑ i (∂ₑ a (A i a)) x - ∂ₑ i (∂ₑ i (A a a)) x
  have he (i a : I) : ∂ₑ a (connectionTerms A i i a) x / 2 -
      ∂ₑ i (connectionTerms A i a a) x / 2 = (F i a + F a i)/2 := by
    rw [terms_deriv h,terms_deriv h,part_symm (h i a) a i]
    unfold F
    ring
  rw [flat_linear_scalar h]
  change (∑ i, linearRicci A i i x) = ∑ i, ∑ a, F i a
  simp only [linearRicci,he,← Finset.sum_div,Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i a => F a i)]
  ring

end JSPPenrose.RestCorrection
