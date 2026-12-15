import JSPPenrose.BrayHalfCharge
import JSPPenrose.BrayHalfHarmonicDecay

/-! Two derivatives of decay for the convexly regularized capacitary potential. -/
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

local instance BrayHalfRiseEstimatesMeas : MeasurableSpace M := borel M
local instance BrayHalfRiseEstimatesBorel : BorelSpace M := ⟨rfl⟩
open scoped Matrix.Norms.Elementwise

open Function TopologicalSpace
namespace Diffuse

variable {U V F θ w : M → ℝ}

open FixedProfileJet FixedProfileJet.ExhaustionData FixedProfileJet.Exterior OuterAtlas
variable {c b : SmoothCoordinateChart M} {p : M} {r R q : ℝ}

namespace Capacity
open SmoothPositivePartApproximation

variable {W K L : Set M} {g h : M → ℝ} {a t δ : ℝ}

open ManifoldMixedGraph ManifoldMixedGraph.IntrinsicLocalPDE
open EllipticPdes.Sobolev EllipticPdes.Embedding EllipticPdes.Regularity

variable {u : ℕ → M → ℝ} {A V₀ : Set M}


omit [T2Space M] in
theorem decays_of_harmonic (D : SmoothInitialData M)
    (he : EndOfHalf Ω c) (hq : 0 < q) {B : ℝ} (hB : 0 < B)
    (hg : TensorDecay 2 q (fun z => c.metricInCoordinates D z - 1))
    (hs : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ g)
    (ht : ∀ᶠ z in cocompact SpatialPoint, |g (c.chart.symm z) - a| ≤ B * radial q z ∧
      D.laplacian g (c.chart.symm z) = 0) : Decays c q a g := by
  obtain ⟨r,hr⟩ := he.target
  have h₁ : ∀ᶠ z in cocompact SpatialPoint, z ∈ c.chart.target :=
    (tendsto_norm_cocompact_atTop.eventually_gt_atTop r).mono hr
  apply harmonic_decay hq hB hg
  · exact h₁.mono fun _ h => ⟨c.metricInCoordinates_contDiffAt D h,
      c.metricInCoordinates_posDef D h⟩
  let v := fun x => g x - a
  have hv : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ v := hs.sub contMDiff_const
  filter_upwards [h₁,ht] with z hz h
  refine ⟨c.scalar_contDiffAt v hv hz,h.1,?_⟩
  change coordinateLaplacian (c.metricInCoordinates D) (v ∘ c.chart.symm) z = 0
  rw [← c.laplacian_eq_coordinates D v hv hz]
  have heq : v = fun x => -a + 1 * g x := by ext; unfold v; ring
  rw [heq,D.laplacian_affine _ hs,h.2,mul_zero]

theorem Equilibrium.rise_decays [SigmaCompactSpace M] (hf : Equilibrium D W c q f)
    (ho : IsOpen W) (he : EndOfHalf Ω c) (hq : 0 < q)
    (hg : TensorDecay 2 q (fun z => c.metricInCoordinates D z - 1))
    (ha : a ∈ Ioo (0:ℝ) (1/2)) : Decays c q 1 (rise a ∘ f) := by
  obtain ⟨B,hB,R,hR⟩ := hf.tail
  obtain ⟨r,hr⟩ := he.target
  have hp := normalizer_pos ha
  apply decays_of_harmonic D he hq (div_pos hB hp) hg (hf.rise_smooth ho ha.1)
  have hl : Tendsto (fun z => B * radial q z) (cocompact SpatialPoint) (𝓝 0) := by
    simpa using (radial_zero hq).const_mul B
  filter_upwards [tendsto_norm_cocompact_atTop.eventually_gt_atTop R,
    tendsto_norm_cocompact_atTop.eventually_gt_atTop r,
    hl.eventually_lt_const (show 0 < 1 - 2*a by linarith only [ha.2])] with z hz hz' h
  have ht := hr z hz'
  have hx : c.chart.symm z ∈ chartOuterTail c R :=
    ⟨c.chart.map_target ht,by rwa [mem_ofPred_eq,c.chart.right_inv ht]⟩
  have h₁ := (hR _ hx).2
  rw [c.chart.right_inv ht] at h₁
  have h₂ := (sub_lt_sub_iff_left _).mp (h₁.trans_lt h)
  refine ⟨?_,(hf.rise_lap ho ha _).2 h₂⟩
  rw [comp_apply,abs_of_nonpos (sub_nonpos.mpr
    ((rise_mono ha (hf.bounds _).2).trans_eq (rise_one ha))),
    rise_linear ha h₂]
  calc
    _ = (1 - f (c.chart.symm z)) / normalizer a := by ring
    _ ≤ B * radial q z / normalizer a := div_le_div_of_nonneg_right h₁ hp.le
    _ = _ := by ring

end Capacity
end Diffuse

end JSPPenrose.BrayHalf

