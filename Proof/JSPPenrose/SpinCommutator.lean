import JSPPenrose.SpinDerivative

/-! Direct curvature calculation by differentiating the frame connection. -/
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

local notation "V" => World
local notation "∂ᵥ" => spacePart


variable {x : E} {A B : E → E} {U W : E → V}
variable {N : E → V} {T : I → E → V} {J : StaticJet}

def spinFrame (T : I → E → V) (N : E → V) (A B : E → E) : SliceFrame :=
  ⟨T,N,fun i z => spin (A z) (B z) (T i z)⟩

structure SpinAt (T : I → E → V) (A B : E → E) (x : E) (J : StaticJet) : Prop where
  left : A x = J.a • J.y
  right : B x = J.b • J.y
  smoothA : ContDiffAt ℝ ∞ A x
  smoothB : ContDiffAt ℝ ∞ B x
  da : ∀ i, ∂ᵥ i A x = radialLin J.y J.a₀ J.a₁ (T i x)
  db : ∀ i, ∂ᵥ i B x = radialLin J.y J.b₀ J.b₁ (T i x)

theorem SpinAt.read (h : SpinAt T A B x J) (N : E → V) (i : I) (Y : E → V) :
    (spinFrame T N A B).cov i Y x =
      ∂ᵥ i Y x + J.C (T i x) (Y x) := by
  simp only [SliceFrame.cov,spinFrame,h.left,h.right,StaticJet.C]

theorem SpinAt.twice (h : SpinAt T A B x J) (N : E → V)
    (hs : ∀ i, ContDiffAt ℝ ∞ (T i) x) (i j k : I) :
    (spinFrame T N A B).twice i j k x = ∂ᵥ i (∂ᵥ j (T k)) x +
      (J.D (T i x) (T j x) (T k x) + J.C (∂ᵥ i (T j) x) (T k x) +
        J.C (T j x) (∂ᵥ i (T k) x)) +
      (J.C (T i x) (∂ᵥ j (T k) x) + J.C (T i x) (J.C (T j x) (T k x))) := by
  rw [SliceFrame.twice,h.read,h.read]
  have hd (l : I) := (hs l).differentiableAt (by simp)
  unfold SliceFrame.cov spinFrame
  dsimp only
  simp only [space_add ((space_smooth (hs k) j).differentiableAt (by simp))
    ((spin_smooth h.smoothA h.smoothB (hs j) (hs k)).differentiableAt (by simp)),
    spin_deriv (h.smoothA.differentiableAt (by simp)) (h.smoothB.differentiableAt (by simp))
      (hd j) (hd k),h.da,h.db,h.left,h.right,StaticJet.C,StaticJet.D,spin_right_add]

theorem SpinAt.commutes (h : SpinAt T A B x J) (hr : SliceCompatible (spinFrame T N A B) x) :
    CommutesAt (spinFrame T N A B) x J.curve := by
  intro i j k
  have hs : ∀ a, ContDiffAt ℝ ∞ (T a) x := hr.tangent
  have ht := hr.torsion i j
  change (spinFrame T N A B).cov i (T j) x = (spinFrame T N A B).cov j (T i) x at ht
  rw [h.read,h.read] at ht
  have he := congrArg (fun v => J.C v (T k x)) ht
  have ha (v w z : V) : J.C (v+w) z = J.C v z + J.C w z := spin_left_add _ _ _ _ _
  rw [ha,ha] at he
  change (spinFrame T N A B).curvature i j k x = J.curve (T i x) (T j x) (T k x)
  rw [SliceFrame.curvature,h.twice N hs,h.twice N hs,space_symm (hs k) i j,StaticJet.curve,
    show J.C (∂ᵥ i (T j) x) (T k x) = _ from eq_sub_of_add_eq he]
  abel

theorem SpinAt.vacuum (h : SpinAt T A B x J) (hr : RegularSlice (spinFrame T N A B) x)
    (hv : RicciFlat J.curve) :
    energyDensity (spinFrame T N A B).metric (spinFrame T N A B).form x = 0 ∧
    ∀ i, momentumDensity (spinFrame T N A B).metric (spinFrame T N A B).form x i = 0 :=
  hr.vacuum hv (h.commutes hr.here)

end JSPPenrose.RestCorrection
