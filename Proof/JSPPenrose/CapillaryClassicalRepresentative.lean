import JSPPenrose.CapillaryTraceCoordinates
import JSPPenrose.PrescribedWeakCoordinateTrace
import CapillaryFirstGradient

/-! The intrinsic weak equation gives the same classical equation in every
interior chart whenever its representative has two interior derivatives. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.ChartComparison
open Filter Set Metric Manifold MeasureTheory CoupledWarp ManifoldMixedGraph IntrinsicH1
open scoped Topology ContDiff Manifold RealInnerProductSpace Matrix.Norms.Elementwise

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
local instance classicalCapillaryRepMeasurableSpace : MeasurableSpace M := borel M
local instance classicalCapillaryRepBorelSpace : BorelSpace M := ⟨rfl⟩

theorem classical_capillary_of_weak_C2 (data : SmoothInitialData M) (D : Set M)
    (hc : IsCompact (closure (interior D))) (unique : UniqueMDiffOn (𝓡∂ 3) D)
    (inside : closure (interior D) ⊆ D) (hinterior : ∀ p ∈ interior D, (𝓡∂ 3).IsInteriorPoint p)
    (scale : ℝ) (hs : 0 < scale) (Z : M → ℝ) (hZ : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ Z)
    (ν τ : ℝ) (u : IntrinsicH1 data (interior D) hc)
    (weak : ∀ v : IntrinsicH1 data (interior D) hc,
      profileFluxFunctional data hc scale hs Z hZ.continuous u v + ν * dirichletForm data hc u v +
        τ * inner ℝ (valueMap data hc u) (valueMap data hc v) =
        inner ℝ (profileSourceWithin data hc D unique inside scale hs Z
          ((hZ.of_le (by simp)).contMDiffOn) u) (valueMap data hc v))
    (F : M → ℝ) (hC2 : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 F (interior D))
    (hrep : F =ᵐ[data.volume.restrict (interior D)] valueMap data hc u) :
    ClassicalCapillaryFirstOn data D Z F scale ν τ := by
  have intrinsic (p : M) (hp : p ∈ interior D) :
      CapillaryTrace.traceValue data Z F scale hs p + ν * data.laplacian F p = τ * F p := by
    let e := interiorSmoothCoordinateChart p
    let x := e.chart p
    have src : p ∈ e.chart.source := mem_interiorSmoothCoordinateChart_source (hinterior p hp)
    have target : x ∈ e.chart.target := e.chart.map_source src
    have inverse : e.chart.symm x = p := e.chart.left_inv src
    have regular : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 F (e.chart.symm x) := by
      rw [inverse]
      exact (hC2 p hp).contMDiffAt (isOpen_interior.mem_nhds hp)
    obtain ⟨r, hr, _, _, _, _, _, _, equation⟩ :=
      prescribed_weak_classical_coordinate_neighborhood data isOpen_interior hc D unique inside
        Subset.rfl u scale hs Z hZ ν τ weak F (hC2.mono inter_subset_left) hrep p ⟨hp, hinterior p hp⟩
    have pointEquation := equation x (mem_ball_self hr)
    have trace := e.capillary_trace_eq_chart data Z F scale hs target regular
    have lap := e.laplacian_eq_coordinates_of_contMDiffAt_two data F target regular
    rw [← inverse]
    rw [trace, lap]
    simpa only [coordinateLaplacian, tensorTrace, Function.comp_apply] using pointEquation
  intro e
  let g := e.metricInCoordinates data
  let f := F ∘ e.chart.symm
  let height := fun x => profileHeight scale hs
    (Z (e.chart.symm x), positiveMatrixFrame ((g x)⁻¹) (gradient f x))
  refine ⟨height, ?_⟩
  intro x hx hi
  have reg := (hC2 _ hi).contMDiffAt (isOpen_interior.mem_nhds hi)
  refine ⟨e.scalar_contDiffAt_of_contMDiffAt_two F hx reg, ?_, ?_⟩
  · have h := profileHeight_equation scale hs
        (Z (e.chart.symm x), positiveMatrixFrame ((g x)⁻¹) (gradient f x))
    rw [frame_coordinate_norm_sq g f (e.metricInCoordinates_posDef data hx)] at h
    exact h
  · have h := intrinsic _ hi
    rw [e.capillary_trace_eq_chart data Z F scale hs hx reg,
        e.laplacian_eq_coordinates_of_contMDiffAt_two data F hx reg] at h
    simpa only [coordinateLaplacian, tensorTrace, Function.comp_apply] using h

end JSPPenrose.ChartComparison
