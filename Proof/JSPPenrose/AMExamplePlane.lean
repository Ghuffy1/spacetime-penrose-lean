import JSPPenrose.SchwarzExampleBase
import JSPPenrose.WallExteriorAtlas
import JSPPenrose.SmoothMetricPullback
import JSPPenrose.EndCompactification
import Mathlib.Geometry.Manifold.Riemannian.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! An open half-space model of Euclidean three-space, with a single smooth global chart. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 120000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace SchwarzExample
open scoped RealInnerProductSpace
local notation "V" => SpatialPoint
local notation "I₃" => 𝓡∂ 3
local notation "δ" => mvfderiv (I:=𝓡∂ 3)


local notation "Iₑ" => 𝓘(ℝ,SpatialPoint)
local notation "I₁" => 𝓘(ℝ,ℝ)
local notation "H₃" => EuclideanHalfSpace 3
open scoped Classical

namespace Solid

def upper : TopologicalSpace.Opens H₃ :=
  ⟨{p : H₃ | 0 < p.val 0},isOpen_lt continuous_const
    ((EuclideanSpace.proj (𝕜:=ℝ) (ι:=Fin 3) 0).continuous.comp continuous_subtype_val)⟩

abbrev Plane := ↥upper

def move (f : ℝ → ℝ) (x : V) := x + (f (x 0) - x 0) • spatialDirection 0

lemma move_zero (f : ℝ → ℝ) (x : V) : move f x 0 = f (x 0) := by
  simp [move,spatialDirection]


lemma move_inverse (f g : ℝ → ℝ) (x : V) (h : f (g (x 0)) = x 0) :
    move f (move g x) = x := by
  unfold move at *
  have he : (x + (g (x 0) - x 0) • spatialDirection 0) 0 = g (x 0) := move_zero g x
  rw [he,h,add_assoc,← add_smul]
  simp

lemma move_smooth {f : ℝ → ℝ} {x : V} (h : ContDiffAt ℝ ∞ f (x 0)) :
    ContDiffAt ℝ ∞ (move f) x := by
  have h₀ : ContDiffAt ℝ ∞ (fun y : V => y 0) x :=
    (EuclideanSpace.proj (𝕜:=ℝ) (ι:=Fin 3) 0).contDiff.contDiffAt
  exact contDiffAt_id.add (((h.comp x h₀).sub h₀).smul contDiffAt_const)

def project (p : Plane) : V := move Real.log p.val.val

def lift (x : V) : Plane :=
  ⟨⟨move Real.exp x,(show 0 < move Real.exp x 0 by rw [move_zero]; exact Real.exp_pos _).le⟩,
    show 0 < move Real.exp x 0 by rw [move_zero]; exact Real.exp_pos _⟩

lemma project_smooth : ContMDiff I₃ Iₑ ∞ project := by
  intro p
  have hp : 0 < p.val.val 0 := p.property
  have hs : ContMDiff I₃ Iₑ ∞ (fun p : Plane => p.val.val) :=
    (I₃).contMDiff.comp contMDiff_subtype_val
  exact (move_smooth (f:=Real.log) (x:=p.val.val) (Real.contDiffAt_log.mpr hp.ne')).contMDiffAt.comp p (hs p)

lemma lift_smooth : ContMDiff Iₑ I₃ ∞ lift := by
  apply (ContMDiff.subtypeVal_comp_iff upper lift).mp
  have he : Subtype.val ∘ lift = (I₃).symm ∘ move Real.exp := by
    funext x
    exact ((I₃).left_inv (lift x).val).symm
  rw [he]
  exact (I₃).contMDiffOn_symm.comp_contMDiff
    (fun x => (move_smooth (x:=x) Real.contDiff_exp.contDiffAt).contMDiffAt)
    (fun x => ⟨(lift x).val,rfl⟩)

def plane : Plane ≃ₘ⟮I₃,Iₑ⟯ V where
  toFun := project
  invFun := lift
  left_inv p := Subtype.ext (Subtype.ext (move_inverse Real.exp Real.log p.val.val
    (Real.exp_log (show 0 < p.val.val 0 from p.property))))
  right_inv x := move_inverse Real.log Real.exp x (Real.log_exp _)
  contMDiff_toFun := project_smooth
  contMDiff_invFun := lift_smooth

lemma inside (p : Plane) : (I₃).IsInteriorPoint p :=
  ((plane.isLocalDiffeomorph p).isInteriorPoint_iff (by simp)).mpr
    BoundarylessManifold.isInteriorPoint

end Solid

end SchwarzExample
end JSPPenrose.FixedProfileJet.ExhaustionData
