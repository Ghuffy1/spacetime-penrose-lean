import JSPPenrose.AMOuterGraphInverse

/-! Transformation of the viscosity term under the change of graph frame. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace JSPPenrose.AMOuter.Curvature

def baseOp (G : V₂) (p : V₁) (ν : ℝ) : V₂ :=
  graphInv G p + (ν * Real.sqrt (Wsq G p)) • G

def frameOp (L : Plane) (X : V₁) (G : V₂) (ν : ℝ) : V₂ := fun i j =>
  tangentInv L X G i j +
    (ν / num L X ^ 1 * Real.sqrt (ambientLength L X G) * tangentInv L X G i j +
    ν / num L X ^ 3 * Real.sqrt (ambientLength L X G) * ambientLength L X G *
      vertTang L X G i * vertTang L X G j)

theorem bil_add (G H : V₂) (x y : V₁) :
    bil (G + H) x y = bil G x y + bil H x y := by
  have he : mv (G + H) y = mv G y + mv H y := by ext; exact d₁_add_left _ _ _
  unfold bil
  rw [he,d₁_add_right]

theorem bil_smul (G : V₂) (x y : V₁) (r : ℝ) :
    bil (r • G) x y = r * bil G x y := by unfold bil; rw [mv_smul,d₁_smul_right]

theorem reframe_add (C G H : V₂) : reframe C (G + H) = reframe C G + reframe C H :=
  funext fun _ => funext fun _ => bil_add _ _ _ _

theorem reframe_sub (C G H : V₂) : reframe C (G - H) = reframe C G - reframe C H :=
  funext fun _ => funext fun _ => bil_sub _ _ _ _

theorem reframe_smul (C G : V₂) (r : ℝ) : reframe C (r • G) = r • reframe C G :=
  funext fun _ => funext fun _ => bil_smul _ _ _ _

variable {L : Plane} {p X : V₁} {G : V₂}

theorem graphSlope.weight (h : graphSlope L X p) (G : V₂) (hd : 0 < num L X) :
    Real.sqrt (ambientLength L X G) = num L X * Real.sqrt (Wsq G p) := by
  rw [h.length,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hd.le]

theorem graphSlope.principal (h : graphSlope L X p) (hg : Sym G) (hw : 0 < Wsq G p)
    (hd : 0 < num L X) (ν : ℝ) :
    frameOp L X G ν = reframe (coaxes L p) (baseOp G p ν) := by
  rw [baseOp,reframe_add,reframe_smul,← h.tangent hg hw]
  ext i j
  simp only [frameOp,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  rw [h.vertical_remainder hg hw,h.weight G hd,h.length]
  field_simp

def solves (G K H : V₂) (p : V₁) (ν t : ℝ) : Prop :=
  d₂ (baseOp G p ν) H = Real.sqrt (Wsq G p) * (d₂ (graphInv G p) K + t)

theorem graphSlope.pde (h : graphSlope L X p) (hg : Sym G) (hw : 0 < Wsq G p)
    (hd : 0 < num L X) {ν t : ℝ} {K H : V₂} (he : solves G K H p ν t) (r : ℝ) :
    d₂ (frameOp L X G ν) ((-r * num L X) • reframe (axes L X) H) =
      0 - Real.sqrt (ambientLength L X G) *
        (d₂ (tangentInv L X G) (r • reframe (axes L X) K) + r * t) := by
  rw [h.principal hg hw hd,h.weight G hd,h.tangent hg hw,d₂_smul_right,d₂_smul_right,
    h.dual.pair₂,h.dual.pair₂]
  unfold solves at he
  rw [he]
  ring

end JSPPenrose.AMOuter.Curvature
