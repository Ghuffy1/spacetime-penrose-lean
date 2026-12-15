import JSPPenrose.AMOuterBilinear

/-! Transformation of the graph inverse metric and of the tangential vertical vector. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace JSPPenrose.AMOuter.Curvature

def graphInv (G : V₂) (p : V₁) : V₂ :=
  G - (Wsq G p)⁻¹ • ot (mv G p) (mv G p)

def projVert (G : V₂) (p : V₁) : V₁ := (-(Wsq G p)⁻¹) • mv G p

def tangentInv (L : Plane) (X : V₁) (G : V₂) : V₂ := fun i j =>
  eye i j + bil (G - eye) (L.U i) (L.U j) -
    (ambientLength L X G)⁻¹ * (ambientMixed L X G i * ambientMixed L X G j)

def vertTang (L : Plane) (X : V₁) (G : V₂) : V₁ := fun i =>
  L.v i - num L X * ((ambientLength L X G)⁻¹ * ambientMixed L X G i)

theorem bil_graphInv (G : V₂) (p x y : V₁) :
    bil (graphInv G p) x y = bil G x y - (Wsq G p)⁻¹ * (bil G x p * bil G y p) := by
  rw [graphInv,bil_sub]
  change _ - d₁ x (mv _ y) = _
  rw [mv_smul,d₁_smul_right]
  change _ - _ * bil _ x y = _
  rw [bil_ot]; rfl

variable {L : Plane} {p X : V₁} {G : V₂}

theorem coaxes_dot (G : V₂) (L : Plane) (p : V₁) (i : I) :
    bil G (coaxes L p i) p = bil G (L.U i) p + L.v i - L.v i * Wsq G p := by
  unfold coaxes Wsq
  rw [bil_sub_left,bil_smul_left]
  ring

theorem coaxes_pair (hg : Sym G) (L : Plane) (p : V₁) (i j : I) :
    bil G (coaxes L p i) (coaxes L p j) =
      bil G (L.U i) (L.U j) - L.v j * bil G (L.U i) p - L.v i * bil G (L.U j) p +
        L.v i * L.v j * (Wsq G p - 1) := by
  unfold coaxes Wsq
  rw [bil_sub_right,bil_sub_left,bil_smul_left,bil_smul_right,bil_sub_left,
    bil_smul_left,hg.bilinear p (L.U j)]
  ring

theorem graphSlope.tangent (h : graphSlope L X p) (hg : Sym G)
    (hw : 0 < Wsq G p) : tangentInv L X G = reframe (coaxes L p) (graphInv G p) := by
  have hd : num L X ≠ 0 := left_ne_zero_of_mul_eq_one h.inverse
  ext i j
  unfold tangentInv reframe
  rw [h.length,h.mixed G i,h.mixed G j,bil_sub,bil_eye,← L.basis i j,
    bil_graphInv,coaxes_dot,coaxes_dot,coaxes_pair hg]
  field_simp
  ring

theorem graphSlope.vert (h : graphSlope L X p) (G : V₂) (hw : 0 < Wsq G p) :
    vertTang L X G = mv (coaxes L p) (projVert G p) := by
  have hd : num L X ≠ 0 := left_ne_zero_of_mul_eq_one h.inverse
  ext i
  unfold vertTang mv projVert
  rw [h.length,h.mixed,d₁_smul_right]
  change _ = _ * bil G (coaxes L p i) p
  rw [coaxes_dot]
  field_simp
  ring

theorem graphSlope.vertical_remainder (h : graphSlope L X p) (hg : Sym G) (hw : 0 < Wsq G p)
    (i j : I) :
    reframe (coaxes L p) G i j =
      tangentInv L X G i j + Wsq G p * vertTang L X G i * vertTang L X G j := by
  rw [h.tangent hg hw,h.vert G hw]
  unfold reframe
  rw [bil_graphInv]
  change _ = _ + _ * d₁ (coaxes L p i) (projVert G p) * d₁ (coaxes L p j) (projVert G p)
  unfold projVert
  rw [d₁_smul_right,d₁_smul_right]
  change _ = _ + _ * (_ * bil G (coaxes L p i) p) * (_ * bil G (coaxes L p j) p)
  field_simp
  ring

end JSPPenrose.AMOuter.Curvature
