import JSPPenrose.BoostCharges
import JSPPenrose.DerivativeDecay
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-! Smooth dependence on inverse scale near infinity and the profile of a derivative. -/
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


variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
variable {f : E → Y} {P : ℝ → E → Y} {d : ℕ}

def SmoothProfile (P : ℝ → E → Y) : Prop :=
  ∀ x : E, x ≠ 0 → ContDiffAt ℝ ∞ (Function.uncurry P) (0,x)

structure EndProfile (d : ℕ) (f : E → Y) (P : ℝ → E → Y) : Prop where
  smooth : SmoothProfile P
  scaled : ∃ r : ℝ, 0 < r ∧ ∀ t : ℝ, 0 < t → ∀ x : E, r*t < ‖x‖ →
    f (t⁻¹ • x) = (t^d) • P t x

theorem SmoothProfile.derivative (h : SmoothProfile P) :
    SmoothProfile (fun t => fderiv ℝ (P t)) := by
  intro x hx
  let z : ℝ × E := (0,x)
  have he : ContDiffAt ℝ ∞
      (Function.uncurry (fun w : ℝ × E => P w.1)) (z,z.2) :=
    (h x hx).comp (z,z.2) (contDiffAt_fst.fst.prodMk contDiffAt_snd)
  exact he.fderiv contDiffAt_snd (by simp)

theorem EndProfile.derivative (h : EndProfile d f P) :
    EndProfile (d+1) (fderiv ℝ f) (fun t => fderiv ℝ (P t)) := by
  obtain ⟨r,hr,hq⟩ := h.scaled
  refine ⟨h.smooth.derivative,r,hr,?_⟩
  intro t ht x hx
  let S : Y ≃L[ℝ] Y := ContinuousLinearEquiv.smulLeft (Units.mk0 (t^d) (pow_pos ht d).ne')
  let T : E ≃L[ℝ] E := ContinuousLinearEquiv.smulLeft (Units.mk0 t⁻¹ (inv_pos.mpr ht).ne')
  have he : f ∘ T =ᶠ[𝓝 x] S ∘ P t := coordinate_tail_germ (r*t) (hq t ht) hx
  have hd := he.fderiv_eq (𝕜 := ℝ)
  rw [T.comp_right_fderiv,S.comp_fderiv] at hd
  ext v
  have hh := DFunLike.congr_fun hd (t • v)
  change fderiv ℝ f (t⁻¹ • x) (t⁻¹ • t • v) = t^d • fderiv ℝ (P t) x (t • v) at hh
  rw [inv_smul_smul₀ ht.ne',map_smul,smul_smul,← pow_succ] at hh
  exact hh

theorem zeroth_derivative {P : ℝ → E → Y} (h : ∀ x : E, x ≠ 0 → P 0 x = 0) :
    ∀ x : E, x ≠ 0 → fderiv ℝ (P 0) x = 0 := by
  intro x hx
  have he : P 0 =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [isOpen_compl_singleton.mem_nhds hx] with y hy
    exact h y hy
  rw [he.fderiv_eq]
  simp

end JSPPenrose.RestCorrection
