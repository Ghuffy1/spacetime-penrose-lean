import JSPPenrose.BrayHalfFluxTest

/-! Outside the source the weighted radial flux is identically the total charge. -/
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

local instance BrayHalfFluxIdentityMeas : MeasurableSpace M := borel M
local instance BrayHalfFluxIdentityBorel : BorelSpace M := ⟨rfl⟩
open scoped Matrix.Norms.Elementwise

open Function TopologicalSpace
namespace Diffuse

variable {U V F θ w : M → ℝ}

open FixedProfileJet FixedProfileJet.ExhaustionData FixedProfileJet.Exterior OuterAtlas
variable {c b : SmoothCoordinateChart M} {p : M} {r R q : ℝ}

namespace Capacity
open SmoothPositivePartApproximation

variable {W K L : Set M} {g h : M → ℝ} {a t δ : ℝ}


theorem charge_on_spheres [SigmaCompactSpace M] (D : SmoothInitialData M)
    (hi : ∀ p : M, (𝓡∂ 3).IsInteriorPoint p)
    (ho : IsOpen Ω) (he : EndOfHalf Ω c)
    (hf : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ f)
    (hs : tsupport f ⊆ Ω) (hk : HasCompactSupport (D.laplacian f)) :
    ∀ᶠ r in atTop, coordinateSphereIntegral r
      (radialContraction (c.scalarFlux D f)) = charge D f := by
  obtain ⟨u,hu⟩ := escape he hk
  obtain ⟨v,hv⟩ := he.proper
  obtain ⟨s,hs'⟩ := he.tail
  obtain ⟨t,ht⟩ := he.target
  let R := max 1 (max (max u v) (max s t))
  have hR : 0 < R := zero_lt_one.trans_le (le_max_left _ _)
  have hr : max (max u v) (max s t) ≤ R := le_max_right _ _
  have hu' := (le_max_left u v).trans ((le_max_left _ _).trans hr)
  have hv' := (le_max_right u v).trans ((le_max_left _ _).trans hr)
  have hs'' := (le_max_left s t).trans ((le_max_right _ _).trans hr)
  have ht' := (le_max_right s t).trans ((le_max_right _ _).trans hr)
  have hm : chartOuterTail c R ⊆ Ω := (tail_mono c hs'').trans hs'
  have hout : ∀ x ∉ c.chart.source, ∀ᶠ y in 𝓝 x, y ∉ chartOuterTail c R :=
    fun x hx => (hv x hx).mono fun _ hy h => hy (tail_mono c hv' h)
  have hc (z : SpatialPoint) (hz : R < ‖z‖) := ht z (ht'.trans_lt hz)
  have hfl := FluxCutoff.sphere_continuous hR.le (fun z hz =>
    flux_continuous D hf (hc z hz) (hR.trans hz))
  filter_upwards [eventually_gt_atTop R] with r hr'
  apply tendsto_nhds_unique (FluxCutoff.limit_average hr' hfl)
  apply tendsto_const_nhds.congr'
  filter_upwards [self_mem_nhdsWithin] with d hd
  have hd' : 0 < d := hd
  have htr := radialTest_transition he hm hout hR hr' hd'
  have hsup := radialTest_support hr' hd' hout
  have hw : Datum Ω (Diffuse.radialTest c r d) := ⟨htr.smooth,hsup.trans hm,htr.tail⟩
  have hl : ∀ x ∈ tsupport (Diffuse.radialTest c r d), D.laplacian f x = 0 := by
    intro x hx
    exact image_eq_zero_of_notMem_tsupport fun h =>
      interior_subset (hu h) (tail_mono c hu' (hsup hx))
  exact (charge_pair D hi ho hf hs hw hl).trans
    (integral_flux D hi hf htr.smooth (fun _ h => (hsup h).1) hR hr' hd' hc)

end Capacity
end Diffuse

end JSPPenrose.BrayHalf

