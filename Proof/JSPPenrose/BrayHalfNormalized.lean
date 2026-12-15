import JSPPenrose.BrayHalfSource

/-! Normalize the conformal metric on the selected end to test its asymptotic geometry. -/
noncomputable section
namespace JSPPenrose.BrayHalf
open MeasureTheory Filter Set Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold
open scoped ContDiff Manifold

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  {D : SmoothInitialData M} {Ω : Set M} {f : M → ℝ}

local instance BrayHalfNormalizedMeas : MeasurableSpace M := borel M
local instance BrayHalfNormalizedBorel : BorelSpace M := ⟨rfl⟩
open scoped Matrix.Norms.Elementwise

open Function TopologicalSpace
namespace Diffuse

variable {U V F θ w : M → ℝ}

open FixedProfileJet FixedProfileJet.ExhaustionData FixedProfileJet.Exterior OuterAtlas
variable {c b : SmoothCoordinateChart M} {p : M} {r R q : ℝ}


variable {a : ℝ}

omit [T2Space M] in
theorem conformal_decay
    (hE : EndOfHalf Ω c) (hq : 0 < q)
    (hg : TensorDecay 2 q (fun z => c.metricInCoordinates D z - 1))
    (hu : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ U) (hp : ∀ x, 0 < U x)
    (hd : Decays c q 1 U) :
    TensorDecay 2 q (fun z => c.metricInCoordinates (D.conformal U hu hp) z - 1) := by
  obtain ⟨r,hr⟩ := hE.target
  let u := fun z => U (c.chart.symm z)
  have hs (z : SpatialPoint) (hz : r < ‖z‖) : ContDiffAt ℝ 2 u z :=
    (c.scalar_contDiffAt U hu (hr z hz)).of_le (by simp)
  have hm (z : SpatialPoint) (hz : r < ‖z‖) :
      ContDiffAt ℝ 2 (c.metricInCoordinates D) z :=
    (c.metricInCoordinates_contDiffAt D (hr z hz)).of_le (by simp)
  have h₀ : DerivativeDecay 2 q (fun z => c.metricInCoordinates D z - 1) := hg
  have hb : DerivativeDecay 2 0 (c.metricInCoordinates D) := by
    simpa only [sub_add_cancel] using h₀.add_const_of_nonneg hq.le (1:CovariantTensor) r
      (fun z hz => (hm z hz).sub contDiffAt_const)
  have h₁ := DerivativeDecay.pow_sub_one hd hq.le r hs 4
  have h₂ : DerivativeDecay 2 q (fun z => (u z ^ 4 - 1) • c.metricInCoordinates D z) := by
    simpa only [add_zero] using h₁.smul hb r
      (fun z hz => ((hs z hz).pow 4).sub contDiffAt_const) hm
  have h₃ := h₂.add h₀ r
    (fun z hz => (((hs z hz).pow 4).sub contDiffAt_const).smul (hm z hz))
    (fun z hz => (hm z hz).sub contDiffAt_const)
  have he : (fun z => c.metricInCoordinates (D.conformal U hu hp) z - 1) =
      (fun z => (u z ^ 4 - 1) • c.metricInCoordinates D z) +
        (fun z => c.metricInCoordinates D z - 1) := by
    funext z
    change u z ^ 4 • c.metricInCoordinates D z - 1 = _
    simp only [Pi.add_apply]
    module
  rw [tensorDecay_iff_derivativeDecay,he]
  exact h₃

def Source.normalized (h : Source D Ω c q a F) (ha : 0 < a) :=
  (h.physical ha).conformal (fun _ => a⁻¹) contMDiff_const (fun _ => inv_pos.mpr ha)

theorem Source.normalized_decay (h : Source D Ω c q a F) (ha : 0 < a)
    (hE : EndOfHalf Ω c) (hq : 0 < q)
    (hg : TensorDecay 2 q (fun z => c.metricInCoordinates D z - 1)) :
    TensorDecay 2 q (fun z => c.metricInCoordinates (h.normalized ha) z - 1) := by
  let u := fun x => a⁻¹ * factor F x
  have hu : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ u := contMDiff_const.mul h.factor_smooth
  have hp (x : M) : 0 < u x := mul_pos (inv_pos.mpr ha) (h.factor_positive ha x)
  have hd : Decays c q 1 u := by
    have he : u = fun x => a⁻¹ + (-a⁻¹) * F x := by ext; unfold u factor; ring
    rw [he,← show a⁻¹ + (-a⁻¹)*(1-a) = 1 by field_simp; ring]
    exact h.decay.linear hE h.smooth _ _
  have ht := conformal_decay hE hq hg hu hp hd
  have he : c.metricInCoordinates (h.normalized ha) = c.metricInCoordinates (D.conformal u hu hp) := by
    ext z i j
    change a⁻¹ ^ 4 * (factor F (c.chart.symm z) ^ 4 * c.metricInCoordinates D z i j) =
      (a⁻¹ * factor F (c.chart.symm z)) ^ 4 * c.metricInCoordinates D z i j
    rw [mul_pow,mul_assoc]
  rwa [he]
end Diffuse

end JSPPenrose.BrayHalf

