import JSPPenrose.ParametricFrame

/-! Differentiate in the spatial direction while retaining regularity in both mass and position. -/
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

local notation "U" => ℝ × E
variable {m : ℝ} {x : E}

theorem joint_space {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    {f : ℝ → E → D} (hf : ContDiffAt ℝ ∞ (Function.uncurry f) (m,x)) (i : I) :
    ContDiffAt ℝ ∞ (fun c : U => ∂ᵥ i (f c.1) c.2) (m,x) := by
  have hd : ContDiffAt ℝ ∞ (fderiv ℝ (Function.uncurry f)) (m,x) :=
    hf.fderiv_right (by simp)
  have he := hd.clm_apply (contDiffAt_const (c := ((0:ℝ),spatialDirection i)))
  apply he.congr_of_eventuallyEq
  have he₂ : ∀ᶠ z in 𝓝 (m,x), ContDiffAt ℝ 1 (Function.uncurry f) z :=
    (show ContDiffAt ℝ 1 (Function.uncurry f) (m,x) from hf.of_le (by simp)).eventually (by simp)
  filter_upwards [he₂] with z hz
  have h := ((hz.differentiableAt (by simp)).hasFDerivAt).comp z.2
    ((hasFDerivAt_const (𝕜 := ℝ) z.1 z.2).prodMk (hasFDerivAt_id (𝕜 := ℝ) z.2))
  change fderiv ℝ ((Function.uncurry f) ∘ (fun y => (z.1,id y))) z.2 (spatialDirection i) = _
  rw [h.fderiv]
  rfl

theorem joint_lor {f g : U → V} (hf : ContDiffAt ℝ ∞ f (m,x))
    (hg : ContDiffAt ℝ ∞ g (m,x)) :
    ContDiffAt ℝ ∞ (fun z => lor (f z) (g z)) (m,x) :=
  (hf.snd.inner ℝ hg.snd).sub (hf.fst.mul hg.fst)

theorem joint_spin {a b : U → E} {f g : U → V}
    (ha : ContDiffAt ℝ ∞ a (m,x)) (hb : ContDiffAt ℝ ∞ b (m,x))
    (hf : ContDiffAt ℝ ∞ f (m,x)) (hg : ContDiffAt ℝ ∞ g (m,x)) :
    ContDiffAt ℝ ∞ (fun z => spin (a z) (b z) (f z) (g z)) (m,x) :=
  (hf.fst.mul (ha.inner ℝ hg.snd)).prodMk
    ((((hf.fst.mul hg.fst).smul ha).add ((hb.inner ℝ hg.snd).smul hf.snd)).sub
      ((hf.snd.inner ℝ hg.snd).smul hb))

end JSPPenrose.RestCorrection
