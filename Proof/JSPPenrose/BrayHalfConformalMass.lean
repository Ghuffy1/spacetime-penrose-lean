import JSPPenrose.BrayHalfFluxIdentity
import JSPPenrose.BrayHalfFluxDefect
import JSPPenrose.BrayHalfScalarEnergy

/-! ADM mass of the metric normalized at the selected end. -/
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

local instance BrayHalfConformalMassMeas : MeasurableSpace M := borel M
local instance BrayHalfConformalMassBorel : BorelSpace M := ⟨rfl⟩
open scoped Matrix.Norms.Elementwise

open Function TopologicalSpace
namespace Diffuse

variable {U V F θ w : M → ℝ}

open FixedProfileJet FixedProfileJet.ExhaustionData FixedProfileJet.Exterior OuterAtlas
variable {c b : SmoothCoordinateChart M} {p : M} {r R q : ℝ}

namespace Capacity
open SmoothPositivePartApproximation

variable {W K L : Set M} {g h : M → ℝ} {a t δ : ℝ}


variable {E Q : ℝ}

theorem shifted_charge [SigmaCompactSpace M] (D : SmoothInitialData M)
    (hi : ∀ p : M, (𝓡∂ 3).IsInteriorPoint p)
    (ho : IsOpen Ω) (he : EndOfHalf Ω c)
    (hf : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ f)
    (hs : tsupport (fun x => f x - a) ⊆ Ω) (hk : HasCompactSupport (D.laplacian f)) :
    ∀ᶠ r in atTop, coordinateSphereIntegral r
      (radialContraction (c.scalarFlux D f)) = charge D f := by
  let g := fun x => f x - a
  have hg : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ g := hf.sub contMDiff_const
  have hl : D.laplacian g = D.laplacian f := by
    have heq : g = fun x => -a + 1 * f x := by ext; unfold g; ring
    ext x
    rw [heq,D.laplacian_affine _ hf,one_mul]
  have heq : c.scalarFlux D g = c.scalarFlux D f := by
    ext z i
    simp only [SmoothCoordinateChart.scalarFlux,laplacianFluxVector,partialDerivative,
      comp_def,g,fderiv_sub_const]
  have h := charge_on_spheres D hi ho he hg hs (by rwa [hl])
  unfold charge at h ⊢
  rwa [hl,heq] at h

omit [T2Space M] in
theorem defect_identity (D : SmoothInitialData M)
    (hu : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ U) (hp : ∀ x, 0 < U x)
    (hR : 0 < R) (ht : ∀ z : SpatialPoint, R < ‖z‖ → z ∈ c.chart.target) (hr : R < r) :
    coordinateSphereIntegral r (fluxDefect (c.metricInCoordinates D) (U ∘ c.chart.symm)) =
      coordinateSphereIntegral r (energyFluxIntegrand
        (c.metricInCoordinates (D.conformal U hu hp))) -
      coordinateSphereIntegral r (energyFluxIntegrand (c.metricInCoordinates D)) +
      8 * coordinateSphereIntegral r (radialContraction (c.scalarFlux D U)) := by
  have hi (G : SmoothInitialData M) := integrable_on_coordinateSphere
    (f:=energyFluxIntegrand (c.metricInCoordinates G)) (innerRadius:=R)
    (fun z hz => (energy_cont (c.metricInCoordinates_contDiffAt G (ht z hz))
      (hR.trans hz)).continuousWithinAt) (hR.trans hr) hr
  have hj := integrable_on_coordinateSphere (f:=radialContraction (c.scalarFlux D U))
    (innerRadius:=R) (fun z hz => (flux_continuous D hu (ht z hz) (hR.trans hz)).continuousWithinAt)
    (hR.trans hr) hr
  let G := D.conformal U hu hp
  have h : fluxDefect (c.metricInCoordinates D) (U ∘ c.chart.symm) = fun z =>
      energyFluxIntegrand (c.metricInCoordinates G) z - energyFluxIntegrand (c.metricInCoordinates D) z +
        8 * radialContraction (c.scalarFlux D U) z := by
    have heq : c.metricInCoordinates G = fun y => (U ∘ c.chart.symm) y ^ 4 •
        c.metricInCoordinates D y := by ext y i j; rfl
    rw [heq]
    rfl
  have hi' : Integrable (fun x : SpatialUnitSphere =>
      energyFluxIntegrand (c.metricInCoordinates G) (r • (x:SpatialPoint)) -
        energyFluxIntegrand (c.metricInCoordinates D) (r • (x:SpatialPoint))) unitSphereArea :=
    (hi G).sub (hi D)
  simp only [h,coordinateSphereIntegral]
  rw [integral_add hi' (hj.const_mul 8),integral_sub (hi G) (hi D),
    integral_const_mul]
  ring

omit [T2Space M] in
theorem conformal_mass (D : SmoothInitialData M)
    (he : EndOfHalf Ω c) (hq : 1/2 < q)
    (hg : TensorDecay 2 q (fun z => c.metricInCoordinates D z - 1))
    (hu : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ U) (hp : ∀ x, 0 < U x)
    (hd : Decays c q 1 U)
    (hm : Tendsto (admEnergyFlux (c.metricInCoordinates D)) atTop (𝓝 E))
    (hQ : ∀ᶠ r in atTop, coordinateSphereIntegral r
      (radialContraction (c.scalarFlux D U)) = Q) :
    Tendsto (admEnergyFlux (c.metricInCoordinates (D.conformal U hu hp))) atTop
      (𝓝 (E - Q / (2*Real.pi))) := by
  obtain ⟨r,hr⟩ := he.target
  have hR : 0 < max 1 r := zero_lt_one.trans_le (le_max_left _ _)
  have ht (z : SpatialPoint) (hz : max 1 r < ‖z‖) := hr z ((le_max_right _ _).trans_lt hz)
  have hl := defect_limit hg (u:=U ∘ c.chart.symm) hd hq (R:=max 1 r)
    (fun z hz => ⟨(c.metricInCoordinates_contDiffAt D (ht z hz)).of_le (by simp),
      (c.scalar_contDiffAt U hu (ht z hz)).of_le (by simp)⟩)
  have h := (hm.sub_const (Q / (2*Real.pi))).add (hl.div_const (16*Real.pi))
  rw [zero_div,add_zero] at h
  refine h.congr' ?_
  filter_upwards [hQ,eventually_gt_atTop (max 1 r)] with t hq' ht'
  rw [defect_identity D hu hp hR ht ht',hq',admEnergyFlux,admEnergyFlux]
  field_simp
  ring

end Capacity
end Diffuse

end JSPPenrose.BrayHalf

