import JSPPenrose.AMOuterCovector

/-! Normal length and mixed entries of the ambient inverse metric. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace JSPPenrose.AMOuter.Curvature

theorem bil_smul_left (G : V₂) (r : ℝ) (x y : V₁) :
    bil G (r • x) y = r * bil G x y := d₁_smul_left _ _ _

theorem bil_smul_right (G : V₂) (r : ℝ) (x y : V₁) :
    bil G x (r • y) = r * bil G x y := by
  have he : mv G (r • y) = r • mv G y := by ext; exact d₁_smul_right _ _ _
  rw [bil,bil,he,d₁_smul_right]

theorem bil_sub_left (G : V₂) (x y z : V₁) :
    bil G (x - y) z = bil G x z - bil G y z := d₁_sub_left _ _ _

theorem bil_sub_right (G : V₂) (x y z : V₁) :
    bil G x (y - z) = bil G x y - bil G x z := by
  have he : mv G (y - z) = mv G y - mv G z := by ext; exact d₁_sub_right _ _ _
  rw [bil,bil,bil,he,d₁_sub_right]

theorem bil_sub (G H : V₂) (x y : V₁) :
    bil (G - H) x y = bil G x y - bil H x y := by
  unfold bil; rw [mv_sub,d₁_sub_right]

theorem bil_ot (x y z t : V₁) : bil (ot z t) x y = d₁ x z * d₁ y t := by
  rw [bil,mv_ot,d₁_smul_right,d₁_comm t,mul_comm]

theorem bil_eye (x y : V₁) : bil eye x y = d₁ x y := by rw [bil,mv_eye]

theorem bil_sum (G : V₂) (x y : V₁) :
    bil G x y = ∑ k, ∑ l, G k l * x k * y l := by
  simp only [bil,mv,d₁,Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring

theorem Sym.bilinear {G : V₂} (h : Sym G) (x y : V₁) :
    bil G x y = bil G y x := by rw [bil,bil,h.mv,d₁_comm]

variable (L : Plane) (X : V₁)

theorem Plane.normal_pair (y : V₁) (b : ℝ) :
    d₁ (conormal L X) y + num L X * b =
      d₁ L.n y + L.a * b - ∑ i, X i * (d₁ (L.U i) y + L.v i * b) := by
  have he : d₁ (conormal L X) y = d₁ L.n y - ∑ i, X i * d₁ (L.U i) y := by
    simp only [conormal,d₁,sub_mul,Finset.sum_sub_distrib,Finset.sum_mul,Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_assoc _ _ _
  simp only [he,mul_add,Finset.sum_add_distrib,← mul_assoc,← Finset.sum_mul]
  unfold num
  rw [d₁_comm L.v X]
  unfold d₁
  ring

theorem Plane.normal_unit :
    d₁ (conormal L X) L.n + num L X * L.a = 1 := by
  rw [L.normal_pair]
  simp only [L.perp,mul_zero,Finset.sum_const_zero,sub_zero]
  simpa [sq] using L.unit

theorem Plane.normal_mixed (i : I) :
    d₁ (L.U i) (conormal L X) + num L X * L.v i = -X i := by
  rw [d₁_comm,L.normal_pair,d₁_comm L.n,mul_comm L.a,L.perp]
  simp [L.basis,eye]

theorem Plane.normal_length :
    d₁ (conormal L X) (conormal L X) + num L X ^ 2 = 1 + d₁ X X := by
  rw [sq,L.normal_pair,d₁_comm L.n,mul_comm L.a,L.normal_unit]
  simp_rw [mul_comm (L.v _) (num L X),L.normal_mixed]
  simp [d₁]

def Wsq (G : V₂) (p : V₁) := 1 + bil G p p
def ambientLength (L : Plane) (X : V₁) (G : V₂) :=
  (1 + d₁ X X) + bil (G - eye) (conormal L X) (conormal L X)
def ambientMixed (L : Plane) (X : V₁) (G : V₂) (i : I) :=
  bil (G - eye) (L.U i) (conormal L X) - X i

variable {L X} {p : V₁}

theorem graphSlope.length (H : graphSlope L X p) (G : V₂) :
    ambientLength L X G = num L X ^ 2 * Wsq G p := by
  unfold ambientLength Wsq
  rw [bil_sub,bil_eye,← L.normal_length,H.normal,bil_smul_left,bil_smul_right]
  ring

theorem graphSlope.mixed (H : graphSlope L X p) (G : V₂) (i : I) :
    ambientMixed L X G i = num L X * (bil G (L.U i) p + L.v i) := by
  have h := L.normal_mixed X i
  unfold ambientMixed
  rw [bil_sub,bil_eye,H.normal,bil_smul_right]
  rw [H.normal] at h
  linarith

end JSPPenrose.AMOuter.Curvature
