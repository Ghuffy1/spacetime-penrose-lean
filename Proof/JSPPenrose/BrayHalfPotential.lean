import JSPPenrose.BrayHalfChartEnergy
import JSPPenrose.BrayHalfPadRegular

/-! A single smooth capacitary cutoff gives one Euclidean potential
with uniform extension cost independent of its source. -/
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

local instance BrayHalfPotentialMeas : MeasurableSpace M := borel M
local instance BrayHalfPotentialBorel : BorelSpace M := ⟨rfl⟩
open scoped Matrix.Norms.Elementwise

open Function TopologicalSpace
namespace Diffuse

variable {U V F θ w : M → ℝ}

open FixedProfileJet FixedProfileJet.ExhaustionData FixedProfileJet.Exterior OuterAtlas
variable {c b : SmoothCoordinateChart M} {p : M} {r R q : ℝ}


variable {d C ε t : ℝ}

theorem pad_level [SigmaCompactSpace M]
    (hi : ∀ x : M, (𝓡∂ 3).IsInteriorPoint x) (ho : IsOpen Ω)
    (hR : 0 < R) (hd : 0 ≤ d)
    (hg : ∀ z : SpatialPoint, R < ‖z‖ → Distortion D c d z)
    (hf : EndCutoff Ω f) (hs : Subharmonic D f)
    (hC : charge D f ≤ 4*Real.pi*C) (hε : 0 < ε) (ht : t ∈ Ioc (0:ℝ) 1) :
    ∃ H : SpatialPoint → ℝ, Integrable H ∧ (∀ z, 0 ≤ H z) ∧
      (∀ z, padded (guard R) (f ∘ c.chart.symm) z < t →
        ‖fderiv ℝ (padded (guard R) (f ∘ c.chart.symm)) z‖^2 ≤ H z) ∧
      (∫ z, H z) ≤ 4*Real.pi*(padCost R ε + (1+ε)*d*C)*t := by
  obtain ⟨G,hG,hG₀,hgb,hgi⟩ := chart_energy hi ho hg hd hf hs ht.1
  have ht₀ := ht.1
  let H := fun z => (1+ε)*G z + (4*(1+ε⁻¹)*t)*padDensity R z
  have hI := padDensity_integrable hR
  have h₁ := hG.const_mul (1+ε)
  have h₂ := hI.const_mul (4*(1+ε⁻¹)*t)
  refine ⟨H,h₁.add h₂,fun z => add_nonneg (mul_nonneg (by positivity) (hG₀ z))
      (mul_nonneg (by positivity) (sq_nonneg _)),fun z hz => ?_,?_⟩
  · have hr : R < ‖z‖ := by
      by_contra! hn
      have hz' := hz.trans_le ht.2
      rw [padded,guard_one (hn.trans (le_add_of_nonneg_right zero_le_one))] at hz'
      norm_num at hz'
    have he : DifferentiableAt ℝ (f ∘ c.chart.symm) z :=
      (c.scalar_contDiffAt f hf.smooth (hg z hr).target).differentiableAt (by simp)
    have hb : (f ∘ c.chart.symm) z ∈ Icc (0:ℝ) 1 := hf.bounds _
    have hsub := (padded_range (guard_range R z) hb).2.1.trans hz.le
    exact (padded_energy (guard_range _ _) hb
        ((guard_smooth hR).differentiable (by simp) _) he hε hz.le).trans
      (add_le_add_left (mul_le_mul_of_nonneg_left (hgb z hr hsub) (by positivity)) _)
  unfold H
  rw [integral_add h₁ h₂,integral_const_mul,integral_const_mul]
  refine (add_le_add_left (mul_le_mul_of_nonneg_left
    (hgi.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hC ht₀.le) hd))
    (show 0 ≤ 1+ε by positivity)) _).trans ?_
  unfold padCost
  field_simp
  exact le_of_eq (by ring)

theorem potential_on_end [SigmaCompactSpace M]
    (hi : ∀ x : M, (𝓡∂ 3).IsInteriorPoint x) (ho : IsOpen Ω)
    (hR : 0 < R) (hd : 0 ≤ d)
    (hg : ∀ z : SpatialPoint, R < ‖z‖ → Distortion D c d z)
    (hf : EndCutoff Ω f) (hs : Subharmonic D f)
    (hlim : Tendsto (f ∘ c.chart.symm) (cocompact SpatialPoint) (𝓝 1))
    (hgrad : ∀ᶠ z in cocompact SpatialPoint, ‖fderiv ℝ (f ∘ c.chart.symm) z‖ ≤ 1)
    (hC : charge D f ≤ 4*Real.pi*C) (hε : 0 < ε) :
    ∃ L : ℝ≥0, Potential (padCost R ε + (1+ε)*d*C) L (padded (guard R) (f ∘ c.chart.symm)) := by
  have hv (z : SpatialPoint) (hz : R < ‖z‖) : ContDiffAt ℝ ∞ (f ∘ c.chart.symm) z :=
    c.scalar_contDiffAt f hf.smooth (hg _ hz).target
  exact potential_of_smooth (pad_smooth hR hv)
    (fun z => (padded_range (guard_range R z) (hf.bounds _)).1) (pad_decay _ hlim)
    (pad_gradient hR hv hgrad) (fun _ ht => pad_level hi ho hR hd hg hf hs hC hε ht)
end Diffuse

end JSPPenrose.BrayHalf

