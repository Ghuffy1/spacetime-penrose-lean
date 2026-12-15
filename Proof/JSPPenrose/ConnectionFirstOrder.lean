import JSPPenrose.FlatRowContraction

/-! The Christoffel symbols and their first derivatives at a varying point. All errors from replacing inverse metric entries by Euclidean entries are quadratic. -/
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

variable {T : Type*} {l : Filter T} {b : T → ℝ}

variable {G K : T → Field} {x : T → E}

def connectionTerms (A : Field) (i j k : I) (y : E) : ℝ :=
  ∂ₑ i (A k j) y + ∂ₑ j (A i k) y - ∂ₑ k (A i j) y

theorem terms_smooth {A : Field} (ha : Regular A) (i j k : I) :
    ContDiff ℝ ∞ (connectionTerms A i j k) :=
  ((smooth_partial (ha k j) i).add (smooth_partial (ha i k) j)).sub
    (smooth_partial (ha i j) k)

theorem terms_deriv {A : Field} (ha : Regular A) (a i j k : I) (y : E) :
    ∂ₑ a (connectionTerms A i j k) y =
      ∂ₑ a (∂ₑ i (A k j)) y + ∂ₑ a (∂ₑ j (A i k)) y - ∂ₑ a (∂ₑ k (A i j)) y := by
  have hu := smooth_partial (ha k j) i
  have hv := smooth_partial (ha i k) j
  unfold connectionTerms
  rw [part_sub (hu.add hv) (smooth_partial (ha i j) k),part_add hu hv]

theorem directional_half {f : E → ℝ} {y : E} (hf : DifferentiableAt ℝ f y) (i : I) :
    ∂ₑ i (fun z => f z / 2) y = ∂ₑ i f y / 2 := by
  simp only [partialDerivative,div_eq_mul_inv]
  rw [fderiv_fun_mul hf (differentiableAt_const _)]
  simp [mul_comm]

variable (h : NearFlat l b G K x)
include h

theorem NearFlat.terms_order (i j k : I) :
    (fun t => connectionTerms (G t) i j k (x t)) =O[l] b :=
  ((h.first i k j).add (h.first j i k)).sub (h.first k i j)

theorem NearFlat.terms_deriv_order (a i j k : I) :
    (fun t => ∂ₑ a (connectionTerms (G t) i j k) (x t)) =O[l] b :=
  (((h.second a i k j).add (h.second a j i k)).sub (h.second a k i j)).congr
    (fun t => (terms_deriv (h.metric t) a i j k _).symm) (fun _ => rfl)

theorem NearFlat.gamma_order (k i j : I) :
    (fun t => coordinateChristoffel (toTensor (G t)) (x t) k i j) =O[l] b := by
  have he := h.row_order (u := fun t => connectionTerms (G t) i j) (h.terms_order i j) k
  apply (he.const_mul_left (2:ℝ)⁻¹).congr _ (fun _ => rfl)
  intro t
  change 2⁻¹ * raiseRow (G t) k (connectionTerms (G t) i j) (x t) =
    raiseRow (G t) k (connectionTerms (G t) i j) (x t) / 2
  ring

theorem NearFlat.gamma_deriv (a k i j : I) :
    FirstOrder l b
      (fun t => ∂ₑ a (fun z => coordinateChristoffel (toTensor (G t)) z k i j) (x t))
      (fun t => ∂ₑ a (connectionTerms (G t) i j k) (x t) / 2) := by
  have he := h.row_deriv (u := fun t => connectionTerms (G t) i j)
    (fun t => terms_smooth (h.metric t) i j) (h.terms_order i j) a k (h.terms_deriv_order a i j)
  apply (he.div 2).congr _ (fun _ => rfl)
  filter_upwards [h.det_eventually] with t ht
  exact (directional_half (row_differentiable (h.metric t) ht k
    (terms_smooth (h.metric t) i j)) a).symm

end JSPPenrose.RestCorrection
