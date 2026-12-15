import JSPPenrose.AMOuterPlane
import JSPPenrose.AMOuterContractions

/-! Euclidean frame identities for a graph expressed in two tangent coordinates. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace JSPPenrose.AMOuter.Curvature

def num (L : Plane) (X : V₁) : ℝ := L.a - d₁ L.v X
def conormal (L : Plane) (X : V₁) : V₁ := fun k => L.n k - ∑ i, X i * L.U i k
def axes (L : Plane) (X : V₁) : V₂ := fun i => L.U i + X i • L.n
def coaxes (L : Plane) (p : V₁) : V₂ := fun i => L.U i - L.v i • p
def graphSlope (L : Plane) (X p : V₁) : Prop :=
  ∀ i, d₁ (L.U i) p + L.v i + X i * (d₁ L.n p + L.a) = 0

variable {L : Plane} {p X : V₁}

theorem Plane.decomp (L : Plane) (p : V₁) (k : I) :
    p k = (d₁ L.n p + L.a) * L.n k + ∑ i, (d₁ (L.U i) p + L.v i) * L.U i k := by
  simp only [add_mul,Finset.sum_add_distrib,L.mix]
  have he : ∑ i, d₁ (L.U i) p * L.U i k = p k - d₁ L.n p * L.n k := by
    simp only [d₁,Finset.sum_mul]
    rw [Finset.sum_comm]
    have hi (j : I) : ∑ i, L.U i j * p j * L.U i k =
        eye j k * p j - L.n j * p j * L.n k := by
      calc
        _ = (∑ i, L.U i j * L.U i k) * p j := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun _ _ => by ring
        _ = _ := by rw [L.dual]; ring
    simp only [hi,Finset.sum_sub_distrib]
    simp [eye]
  rw [he]
  ring

theorem Plane.time_decomp (L : Plane) (p : V₁) :
    1 = L.a * (d₁ L.n p + L.a) + ∑ i, L.v i * (d₁ (L.U i) p + L.v i) := by
  have he : ∑ i, L.v i * d₁ (L.U i) p = -L.a * d₁ L.n p := by
    simp only [d₁,Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp_rw [← mul_assoc,← Finset.sum_mul,L.mix]
    ring
  simp only [mul_add,Finset.sum_add_distrib,he]
  have hz := L.vert
  unfold d₁ at hz
  linarith

theorem graphSlope.inverse (h : graphSlope L X p) :
    num L X * (d₁ L.n p + L.a) = 1 := by
  have hi (i : I) : d₁ (L.U i) p + L.v i = -(X i * (d₁ L.n p + L.a)) :=
    eq_neg_of_add_eq_zero_left (h i)
  have he := L.time_decomp p
  simp only [hi,mul_neg,← mul_assoc,Finset.sum_neg_distrib] at he
  unfold num
  rw [sub_mul]
  change _ - (∑ i, L.v i * X i) * _ = _
  rw [Finset.sum_mul]
  linarith [he]

theorem graphSlope.normal (h : graphSlope L X p) : conormal L X = num L X • p := by
  ext k
  have hi (i : I) : (d₁ (L.U i) p + L.v i) * L.U i k =
      -(d₁ L.n p + L.a) * (X i * L.U i k) := by
    linear_combination L.U i k * h i
  have he := L.decomp p k
  simp only [hi,← Finset.mul_sum] at he
  change L.n k - (∑ i, X i * L.U i k) = num L X * p k
  rw [he]
  linear_combination -(L.n k - ∑ i, X i * L.U i k) * h.inverse

theorem graphSlope.dual (h : graphSlope L X p) : Dual (coaxes L p) (axes L X) := by
  intro i j
  have he (k : I) : coaxes L p k i * axes L X k j =
      L.U k i * L.U k j + X k * L.U k i * L.n j -
        p i * (L.v k * L.U k j) - p i * (L.v k * X k) * L.n j := by
    simp [coaxes,axes]; ring
  simp only [he,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.sum_mul,
    ← Finset.mul_sum,L.dual,L.mix]
  have hi : L.n i - ∑ k, X k * L.U k i = (L.a - ∑ k, L.v k * X k) * p i :=
    congrFun h.normal i
  linear_combination -L.n j * hi

end JSPPenrose.AMOuter.Curvature
