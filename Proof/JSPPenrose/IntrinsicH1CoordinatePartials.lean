module

public import JSPPenrose.IntrinsicH1LocalCoordinates

/-!
The weak derivative components of a local coordinate graph agree with
the classical coordinate derivatives of every smooth intrinsic generator.
The proof uses the actual value representative and uniqueness of weak
derivatives. The enhanced local map retains the map already constructed
by the intrinsic H1 coordinate theorem.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.ManifoldMixedGraph

noncomputable section

open Filter Manifold MeasureTheory Metric Set
open scoped Topology ContDiff Manifold ENNReal
open EllipticPdes.Sobolev EllipticPdes.Embedding

theorem coordinate_partials_eq_of_mem_W12
    {region : Set SpatialPoint} (hregion : IsOpen region)
    (graph : H1amb region) (hgraph : graph ∈ W12 region)
    (scalar : SpatialPoint → ℝ) (hscalar : ContDiffOn ℝ 1 scalar region)
    (hvalue : (graph 0 : SpatialPoint → ℝ) =ᵐ[volume.restrict region] scalar) :
    ∀ direction : SpatialIndex,
      (graph direction.succ : SpatialPoint → ℝ) =ᵐ[volume.restrict region]
        partialD direction scalar := by
  have hweak : HasWeakGradOn region scalar
      (fun direction => (graph direction.succ : SpatialPoint → ℝ)) :=
    (EllipticPdes.Extension.hasWeakGradOn_of_mem_W12 hgraph).congr_ae
      hvalue (fun _ => Filter.EventuallyEq.rfl)
  have hclassical := hasWeakGradOn_of_coordinate_contDiffOn hregion hscalar
  intro direction
  have hcomponent : LocallyIntegrableOn
      (graph direction.succ : SpatialPoint → ℝ) region volume :=
    locallyIntegrableOn_of_locallyIntegrable_restrict
      ((Lp.memLp (graph direction.succ)).locallyIntegrable (by norm_num))
  have hpartial : ContinuousOn (partialD direction scalar) region :=
    (hscalar.continuousOn_fderiv_of_isOpen hregion le_rfl).clm_apply continuousOn_const
  exact HasWeakDerivAlong.ae_eq hregion hcomponent
    (hpartial.locallyIntegrableOn hregion.measurableSet)
    ((hasWeakGradOn_iff.mp hweak) direction)
    ((hasWeakGradOn_iff.mp hclassical) direction)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [T2Space M] {domain : Set M}

local instance coordinatePartialsMeasurableSpace : MeasurableSpace M := borel M
local instance coordinatePartialsBorelSpace : BorelSpace M := ⟨rfl⟩

theorem IntrinsicH1.exists_interior_local_coordinate_map_with_generator_partials
    (data : SmoothInitialData M) (hcompact : IsCompact (closure domain))
    (center : M) (hcenter : (𝓡∂ 3).IsInteriorPoint center) :
    let chart := interiorSmoothCoordinateChart center
    ∃ radius : ℝ, 0 < radius ∧ closedBall (chart.chart center) radius ⊆ chart.chart.target ∧
      ∃ inverse : SpatialPoint → M, ∃ hinverse : Measurable inverse,
        (∀ point ∈ ball (chart.chart center) radius, inverse point = chart.chart.symm point) ∧
        ∃ measureBound : ℝ≥0∞, ∃ hmeasureBound : measureBound ≠ ⊤,
          ∃ hdomination : Measure.map inverse (volume.restrict (ball (chart.chart center) radius)) ≤
            measureBound • data.volume,
            ∃ localGraph : IntrinsicH1 data domain hcompact →L[ℝ]
                H1amb (ball (chart.chart center) radius),
              (∀ function, localGraph function ∈ W12 (ball (chart.chart center) radius)) ∧
              (∀ function, localGraph function 0 =
                ChartLpTransfer.pullback inverse hinverse measureBound hmeasureBound
                  hdomination (IntrinsicH1.valueMap data hcompact function)) ∧
              (∀ function, (localGraph function 0 : SpatialPoint → ℝ)
                =ᵐ[volume.restrict (ball (chart.chart center) radius)]
                  (IntrinsicH1.valueMap data hcompact function : M → ℝ) ∘ chart.chart.symm) ∧
              (∀ function, HasWeakGradOn (ball (chart.chart center) radius)
                (localGraph function 0) (fun direction => localGraph function direction.succ)) ∧
              ∃ constant : ℝ, 0 ≤ constant ∧
                (∀ function (direction : SpatialIndex),
                  ‖localGraph function direction.succ‖ ≤ constant * ‖function‖) ∧
                ∀ (generator : EnergyGenerator data domain hcompact) (direction : SpatialIndex),
                  (localGraph (generator : IntrinsicH1 data domain hcompact) direction.succ :
                    SpatialPoint → ℝ) =ᵐ[volume.restrict (ball (chart.chart center) radius)]
                    partialD direction
                      ((EnergyGenerator.toSmooth data hcompact generator : M → ℝ) ∘ chart.chart.symm) := by
  dsimp only
  let chart := interiorSmoothCoordinateChart center
  obtain ⟨radius, hradius, htarget, inverse, hinverse, hinverseEq, measureBound, hmeasureBound,
    hdomination, localGraph, hgraph, hvalue, hrepresentative, hweak, constant, hconstant, hbound⟩ :=
      IntrinsicH1.exists_interior_local_coordinate_map data hcompact center hcenter
  refine ⟨radius, hradius, htarget, inverse, hinverse, hinverseEq, measureBound, hmeasureBound,
    hdomination, localGraph, hgraph, hvalue, hrepresentative, hweak, constant, hconstant, hbound, ?_⟩
  intro generator direction
  let scalar : M → ℝ := EnergyGenerator.toSmooth data hcompact generator
  have hscalar : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ scalar :=
    (EnergyGenerator.toSmooth data hcompact generator).property.1
  have hcoordinate : ContDiffOn ℝ 1 (scalar ∘ chart.chart.symm)
      (ball (chart.chart center) radius) := by
    intro point hpoint
    exact ((chart.scalar_contDiffAt scalar hscalar (htarget (ball_subset_closedBall hpoint))).of_le
      (by norm_num : (1 : ℕ∞ω) ≤ ((⊤ : ℕ∞) : ℕ∞ω))).contDiffWithinAt
  have hquasi : QuasiMeasurePreserving inverse
      (volume.restrict (ball (chart.chart center) radius)) data.volume :=
    ⟨hinverse.aemeasurable, Measure.absolutelyContinuous_of_le_smul hdomination⟩
  have hscalarPullback := hquasi.ae_eq_comp (EnergyGenerator.valueLp_ae data hcompact generator)
  have hlocalRepresentative := hrepresentative (generator : IntrinsicH1 data domain hcompact)
  rw [IntrinsicH1.valueMap_coe] at hlocalRepresentative
  have hlocalValue :
      (localGraph (generator : IntrinsicH1 data domain hcompact) 0 : SpatialPoint → ℝ)
        =ᵐ[volume.restrict (ball (chart.chart center) radius)] scalar ∘ chart.chart.symm := by
    filter_upwards [hlocalRepresentative, hscalarPullback,
      ae_restrict_mem isOpen_ball.measurableSet] with point hlocal hscalarAt hpoint
    change localGraph (generator : IntrinsicH1 data domain hcompact) 0 point =
      scalar (chart.chart.symm point)
    rw [hlocal]
    change EnergyGenerator.valueLp data hcompact generator (chart.chart.symm point) =
      scalar (chart.chart.symm point)
    have hscalarAt' : EnergyGenerator.valueLp data hcompact generator (inverse point) =
        scalar (inverse point) := hscalarAt
    rwa [hinverseEq point hpoint] at hscalarAt'
  exact coordinate_partials_eq_of_mem_W12 isOpen_ball
    (localGraph (generator : IntrinsicH1 data domain hcompact))
    (hgraph (generator : IntrinsicH1 data domain hcompact))
    (scalar ∘ chart.chart.symm) hcoordinate hlocalValue direction

end

end JSPPenrose.ManifoldMixedGraph
