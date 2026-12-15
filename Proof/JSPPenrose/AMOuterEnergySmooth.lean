import JSPPenrose.AMOuterEnergyBounds

/-! Smoothness of the pointwise weighted curvature expression. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace JSPPenrose.AMOuter.Curvature

open Filter Set
open scoped Topology ContDiff

variable {x : SpatialPoint} {f : Field}

theorem germ_d₁ {F G : SpatialPoint → V₁}
    (h : ∀ i, Germ (fun z => F z i) x) (k : ∀ i, Germ (fun z => G z i) x) :
    Germ (fun z => d₁ (F z) (G z)) x := germ_sum fun i => (h i).mul (k i)

theorem germ_bil {M : SpatialPoint → V₂} {F G : SpatialPoint → V₁}
    (hm : ∀ i j, Germ (fun z => M z i j) x) (h : ∀ i, Germ (fun z => F z i) x)
    (k : ∀ i, Germ (fun z => G z i) x) : Germ (fun z => bil (M z) (F z) (G z)) x :=
  germ_sum fun i => (h i).mul (germ_sum fun j => (hm i j).mul (k j))

theorem germ_invEye (hf : Germ f x) (i j : I) :
    Germ (fun z => graphInv eye (grad f z) i j) x := by
  have hw : Germ (fun z => Wsq eye (grad f z)) x := by
    simp_rw [Wsq_eye]
    exact (germ_const _ _).add (germ_d₁ (F:=grad f) (G:=grad f) hf.pdiff hf.pdiff)
  simp only [graphInv,mv_eye,ot,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  exact (germ_const _ _).sub ((hw.inv (Wsq_eye_pos _).ne').mul ((hf.pdiff i).mul (hf.pdiff j)))

theorem germ_origCurv (hf : Germ f x) : Germ (origCurv f) x := by
  have hw : Germ (fun z => Wsq eye (grad f z)) x := by
    simp_rw [Wsq_eye]
    exact (germ_const _ _).add (germ_d₁ (F:=grad f) (G:=grad f) hf.pdiff hf.pdiff)
  have hh (i j : I) : Germ (fun z => compose (graphInv eye (grad f z)) (hess f z) i j) x :=
    germ_sum fun k => (germ_invEye hf i k).mul ((hf.pdiff k).pdiff j)
  exact (hw.inv (Wsq_eye_pos _).ne').mul
    (germ_sum fun i => germ_sum fun j => (hh i j).mul (hh j i))

theorem germ_origGrad (hf : Germ f x) : Germ (origGrad f) x :=
  germ_bil (M:=fun z => graphInv eye (grad f z)) (F:=grad (heightLog f)) (G:=grad (heightLog f))
    (germ_invEye hf) (heightLog_germ hf).pdiff (heightLog_germ hf).pdiff

theorem germ_origAxial (hf : Germ f x) : Germ (origAxial f) x := by
  have hw : Germ (fun z => Wsq eye (grad f z)) x := by
    simp_rw [Wsq_eye]
    exact (germ_const _ _).add (germ_d₁ (F:=grad f) (G:=grad f) hf.pdiff hf.pdiff)
  have hc := (germ_const x 0).sub (hw.inv (Wsq_eye_pos _).ne')
  simp only [zero_sub] at hc
  unfold origAxial
  simp only [projVert,mv_eye]
  exact germ_sum fun i => (hc.mul (hf.pdiff i)).mul ((heightLog_germ hf).pdiff i)

theorem germ_energy (hf : Germ f x) {e : ℝ} (he : 0 < e) : Germ (energy e f) x := by
  have hl := heightLog_germ hf
  have hs := ((germ_const x e).mul hl).exp
  have hd := (germ_const x e).add hs
  have hz : e + Real.exp (e * heightLog f x) ≠ 0 := by positivity
  have ht := (germ_const x 1).sub (hs.mul (hd.inv hz))
  have hu := ((germ_const x 0).sub ((hd.log hz).mul (germ_const x e⁻¹))).exp
  have hw := (germ_const x 3).mul (ht.mul ht)
  have ha := germ_origAxial hf
  have hx := hu.mul (((germ_origGrad hf).add (hw.mul (ha.mul ha))).add
    ((germ_const x (3/7)).mul (germ_origCurv hf)))
  unfold energy
  simpa only [weight,blend,tilt,sq,div_eq_mul_inv,zero_sub] using hx

end JSPPenrose.AMOuter.Curvature
