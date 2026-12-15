import JSPPenrose.StaticVacuum

/-! Spatial differentiation of the maps defining the moving frame. -/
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

variable {Y Z : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
variable {x : E} {f g : E → Y} {u : E → ℝ}

theorem space_smooth (hf : ContDiffAt ℝ ∞ f x) (i : I) :
    ContDiffAt ℝ ∞ (∂ᵥ i f) x :=
  (hf.fderiv_right (by simp)).clm_apply contDiffAt_const

theorem space_second (hf : ContDiffAt ℝ ∞ f x) (i j : I) :
    ∂ᵥ i (∂ᵥ j f) x = fderiv ℝ (fderiv ℝ f) x (spatialDirection i) (spatialDirection j) := by
  have hd : ContDiffAt ℝ ∞ (fderiv ℝ f) x := hf.fderiv_right (by simp)
  unfold spacePart
  rw [fderiv_clm_apply (hd.differentiableAt (by simp)) (differentiableAt_const (spatialDirection j))]
  simp

theorem space_symm (hf : ContDiffAt ℝ ∞ f x) (i j : I) :
    ∂ᵥ i (∂ᵥ j f) x = ∂ᵥ j (∂ᵥ i f) x := by
  rw [space_second hf,space_second hf]
  exact (hf.isSymmSndFDerivAt (by simp)).eq _ _

theorem space_add (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (i : I) :
    ∂ᵥ i (fun y => f y + g y) x = ∂ᵥ i f x + ∂ᵥ i g x := by
  simp only [spacePart,fderiv_fun_add hf hg,add_apply]

theorem space_sub (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (i : I) :
    ∂ᵥ i (fun y => f y - g y) x = ∂ᵥ i f x - ∂ᵥ i g x := by
  simp only [spacePart,fderiv_fun_sub hf hg,sub_apply]

theorem space_smul (hu : DifferentiableAt ℝ u x) (hf : DifferentiableAt ℝ f x) (i : I) :
    ∂ᵥ i (fun y => u y • f y) x = ∂ᵥ i u x • f x + u x • ∂ᵥ i f x := by
  simp only [spacePart,fderiv_fun_smul hu hf,add_apply,smul_apply,
    ContinuousLinearMap.smulRight_apply,add_comm]

theorem space_mul {v : E → ℝ} (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) (i : I) :
    ∂ᵥ i (fun y => u y * v y) x = ∂ᵥ i u x * v x + u x * ∂ᵥ i v x :=
  partialDerivative_mul hu hv i

theorem space_pair {k : E → Z} (hf : DifferentiableAt ℝ f x) (hk : DifferentiableAt ℝ k x) (i : I) :
    ∂ᵥ i (fun y => (f y,k y)) x = (∂ᵥ i f x, ∂ᵥ i k x) := by
  rw [spacePart,(hf.hasFDerivAt.prodMk hk.hasFDerivAt).fderiv]
  rfl

theorem space_first {k : E → Y × Z} (hk : DifferentiableAt ℝ k x) (i : I) :
    ∂ᵥ i (fun y => (k y).1) x = (∂ᵥ i k x).1 := by
  rw [spacePart,hk.hasFDerivAt.fst.fderiv]
  rfl

theorem space_second_proj {k : E → Y × Z} (hk : DifferentiableAt ℝ k x) (i : I) :
    ∂ᵥ i (fun y => (k y).2) x = (∂ᵥ i k x).2 := by
  rw [spacePart,hk.hasFDerivAt.snd.fderiv]
  rfl

theorem space_inner {v w : E → E} (hv : DifferentiableAt ℝ v x)
    (hw : DifferentiableAt ℝ w x) (i : I) :
    ∂ᵥ i (fun y => ⟪v y,w y⟫) x = ⟪∂ᵥ i v x,w x⟫ + ⟪v x,∂ᵥ i w x⟫ := by
  unfold spacePart
  rw [(hv.hasFDerivAt.inner ℝ hw.hasFDerivAt).fderiv]
  simp [fderivInnerCLM_apply,add_comm]

end JSPPenrose.RestCorrection
