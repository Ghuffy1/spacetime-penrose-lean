import JSPPenrose.AMOuterAligned

/-! Rescaling of the adapted graph and its jets. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace JSPPenrose.AMOuter.Curvature

open Filter Set
open scoped Topology ContDiff

def dilate (r : ℝ) (f : Field) : Field := fun z => f (r • z)
def dilateHeight (r : ℝ) (f : Field) : Field := fun z => r⁻¹ * f (r • z)

variable {g : Field} {r : ℝ} {p : SpatialPoint} {L : Plane}

theorem germ_dilate (hg : Germ g (r • p)) : Germ (dilate r g) p := by
  have hs : ContDiff ℝ ∞ (fun z : SpatialPoint => r • z) := by fun_prop
  filter_upwards [hs.continuous.continuousAt.eventually hg] with z hz
  exact hz.comp z hs.contDiffAt

theorem pd_dilate (hg : Germ g (r • p)) (i : I) :
    pd i (dilate r g) p = r * pd i g (r • p) := by
  have hd : HasFDerivAt (fun z : SpatialPoint => r • z) (r • ContinuousLinearMap.id ℝ SpatialPoint) p :=
    (hasFDerivAt_id p).const_smul r
  change fderiv ℝ (g ∘ fun z => r • z) p _ = _
  rw [(hg.diff.hasFDerivAt.comp p hd).fderiv]
  simp [pd,partialDerivative]

theorem pd_dilateHeight (hr : r ≠ 0) (hg : Germ g (r • p)) (i : I) :
    pd i (dilateHeight r g) p = pd i g (r • p) := by
  change pd i (fun z => r⁻¹ * dilate r g z) p = _
  rw [pd_mul (germ_const _ _) (germ_dilate hg),pd_const,pd_dilate hg,zero_mul,zero_add,
    inv_mul_cancel_left₀ hr]

theorem pull_near (r : ℝ) (hg : Germ g 0) :
    ∀ᶠ z in 𝓝 (0:SpatialPoint), Germ g (r • z) := by
  have hc : ContinuousAt (fun z : SpatialPoint => r • z) 0 :=
    by fun_prop
  exact hc.eventually (by simpa using hg.near)

theorem hess_dilate (r : ℝ) (hg : Germ g 0) :
    hess (dilate r g) 0 = r • r • hess g 0 := by
  ext i j
  have he : pd i (dilate r g) =ᶠ[𝓝 0] fun z => r * dilate r (pd i g) z :=
    (pull_near r hg).mono fun _ hz => pd_dilate hz i
  have hi : Germ (pd i g) (r • (0:SpatialPoint)) := by simpa using hg.pdiff i
  refine (pd_congr he j).self_of_nhds.trans ?_
  rw [pd_mul (germ_const _ _) (germ_dilate hi),pd_const,pd_dilate hi,zero_mul,zero_add,smul_zero]
  rfl

def third (g : Field) : V₃ := fun i => hess (pd i g) 0

theorem pd_dilateHeight_near (hr : r ≠ 0) (hg : Germ g 0) (i : I) :
    pd i (dilateHeight r g) =ᶠ[𝓝 0] dilate r (pd i g) :=
  (pull_near r hg).mono fun _ hz => pd_dilateHeight hr hz i

theorem hess_dilateHeight (hr : r ≠ 0) (hg : Germ g 0) :
    hess (dilateHeight r g) 0 = r • hess g 0 := by
  ext i j
  refine (pd_congr (pd_dilateHeight_near hr hg i) j).self_of_nhds.trans ?_
  have hi : Germ (pd i g) (r • (0:SpatialPoint)) := by simpa using hg.pdiff i
  rw [pd_dilate hi,smul_zero]; rfl

theorem third_dilateHeight (hr : r ≠ 0) (hg : Germ g 0) :
    third (dilateHeight r g) = r • r • third g := by
  ext i j k
  refine (pd_congr (pd_congr (pd_dilateHeight_near hr hg i) j) k).self_of_nhds.trans ?_
  exact congrFun (congrFun (hess_dilate r (hg.pdiff i)) j) k

theorem logNum_dilateHeight (hr : r ≠ 0) (hg : Germ g 0) (L : Plane) :
    logNum L (dilateHeight r g) =ᶠ[𝓝 0] dilate r (logNum L g) := by
  have he : ∀ᶠ z in 𝓝 (0:SpatialPoint),
      numerator L (dilateHeight r g) z = numerator L g (r • z) := by
    filter_upwards [pull_near r hg] with z hz
    exact congrArg (num L) (funext (pd_dilateHeight hr hz))
  filter_upwards [he] with z hz
  simp only [logNum,dilate,hz,he.self_of_nhds,smul_zero]

end JSPPenrose.AMOuter.Curvature
