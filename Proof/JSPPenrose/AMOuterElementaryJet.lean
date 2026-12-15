import JSPPenrose.AMOuterSecondJet

/-! Elementary nonlinear functions of convergent jets. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace JSPPenrose.AMOuter.Curvature

open Filter Set
open scoped Topology ContDiff

variable {p : SpatialPoint} {F : Field} {f : Seq} {a : ℝ} {x : V₁} {M : V₂}

theorem Germ.nonzero (h : Germ F p) (hn : F p ≠ 0) : ∀ᶠ z in 𝓝 p, F z ≠ 0 :=
  h.smooth.continuousAt.eventually_ne hn

theorem Germ.inv (h : Germ F p) (hn : F p ≠ 0) : Germ (fun z => (F z)⁻¹) p :=
  (h.and (h.nonzero hn)).mono fun _ he => he.1.inv he.2

theorem Germ.log (h : Germ F p) (hn : F p ≠ 0) : Germ (fun z => Real.log (F z)) p :=
  (h.and (h.nonzero hn)).mono fun _ he => he.1.log he.2

theorem Germ.exp (h : Germ F p) : Germ (fun z => Real.exp (F z)) p :=
  h.mono fun _ he => he.exp

theorem J₁.nz (h : J₁ f a x) (ha : a ≠ 0) : ∀ᶠ n in atTop, f n 0 ≠ 0 := h.val.eventually_ne ha

theorem J₁.inv (h : J₁ f a x) (ha : a ≠ 0) :
    J₁ (fun n z => (f n z)⁻¹) a⁻¹ (-(a^2)⁻¹ • x) := by
  refine h.unary (φ:=fun _ r => r⁻¹) (r:=fun n => -((f n 0)^2)⁻¹)
    ((h.reg.and (h.nz ha)).mono fun _ he => he.1.inv he.2) (h.val.inv₀ ha)
    ((h.nz ha).mono fun _ hn => hasDerivAt_inv hn) ?_
  exact ((h.val.pow 2).inv₀ (pow_ne_zero _ ha)).neg

theorem J₁.exp (h : J₁ f a x) :
    J₁ (fun n z => Real.exp (f n z)) (Real.exp a) (Real.exp a • x) := by
  exact h.unary (φ:=fun _ => Real.exp) (r:=fun n => Real.exp (f n 0))
    (h.reg.mono fun _ he => he.exp) h.val.rexp
    (Eventually.of_forall fun _ => Real.hasDerivAt_exp _) h.val.rexp

theorem J₂.exp (h : J₂ f a x M) :
    J₂ (fun n z => Real.exp (f n z)) (Real.exp a) (Real.exp a • x)
      (Real.exp a • M + Real.exp a • ot x x) := by
  exact h.unary (φ:=fun _ => Real.exp) (d:=fun n z => Real.exp (f n z))
    (h.reg.mono fun _ he => he.exp) h.val.rexp
    (Eventually.of_forall fun _ => Eventually.of_forall fun _ => Real.hasDerivAt_exp _) h.toJ₁.exp

theorem J₂.log (h : J₂ f a x M) (ha : a ≠ 0) :
    J₂ (fun n z => Real.log (f n z)) (Real.log a) (a⁻¹ • x)
      (a⁻¹ • M + -(a^2)⁻¹ • ot x x) := by
  refine h.unary (φ:=fun _ => Real.log) (d:=fun n z => (f n z)⁻¹)
    ((h.reg.and (h.toJ₁.nz ha)).mono fun _ he => he.1.log he.2) (h.val.log ha) ?_ (h.toJ₁.inv ha)
  filter_upwards [h.reg,h.toJ₁.nz ha] with n hn hz
  exact (hn.nonzero hz).mono fun _ he => Real.hasDerivAt_log he

theorem J₂.inv (h : J₂ f a x M) (ha : a ≠ 0) :
    J₂ (fun n z => (f n z)⁻¹) a⁻¹ (-(a^2)⁻¹ • x)
      (-(a^2)⁻¹ • M + (2 * (a^3)⁻¹) • ot x x) := by
  refine h.unary (φ:=fun _ r => r⁻¹) (d:=fun n z => -((f n z)^2)⁻¹)
    ((h.reg.and (h.toJ₁.nz ha)).mono fun _ he => he.1.inv he.2) (h.val.inv₀ ha) ?_ ?_
  · filter_upwards [h.reg,h.toJ₁.nz ha] with n hn hz
    exact (hn.nonzero hz).mono fun _ he => hasDerivAt_inv he
  · have he := (J₁.fixed 0).sub ((h.toJ₁.mul h.toJ₁).inv (mul_ne_zero ha ha))
    apply (he.rewrite (by simp [sq]) ?_).congr
    · exact Eventually.of_forall fun n => Eventually.of_forall fun z => by simp [sq]
    · ext i
      simp
      field_simp
      ring

end JSPPenrose.AMOuter.Curvature
