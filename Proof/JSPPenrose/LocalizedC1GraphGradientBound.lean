module

public import JSPPenrose.LocalizedGraphValue
public import JSPPenrose.IntrinsicRepresentativeGradientPointwise
public import JSPPenrose.CoordinateRepresentativeAE
public import JSPPenrose.ProfileSphereH01
public import JSPPenrose.InteriorMetricWeakModel

/-! A C1 bounded-gradient intrinsic representative bounds its localized Dirichlet graph. -/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.ManifoldMixedGraph.ArtificialDirichlet

noncomputable section

open Bundle Filter Manifold MeasureTheory Metric Set
open scoped ENNReal NNReal BigOperators ContDiff Manifold Topology RealInnerProductSpace
open EllipticPdes.Sobolev EllipticPdes.Embedding
open NonlinearEvans

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

local instance localizedC1GradientMeasurableSpace : MeasurableSpace M := borel M
local instance localizedC1GradientBorelSpace : BorelSpace M := ⟨rfl⟩

theorem exists_localized_C1_graph_gradient_bound
    {domain : Set M} (data : SmoothInitialData M)
    (hcompact : IsCompact (closure domain))
    (regularDomain : Set M) (hregularDomain : IsOpen regularDomain)
    (chart : SmoothCoordinateChart M)
    (hinterior : ∀ point ∈ chart.chart.source, (𝓡∂ 3).IsInteriorPoint point)
    (region : Set SpatialPoint) (hregion : IsOpen region)
    (compactSet : Set SpatialPoint) (hcompactSet : IsCompact compactSet)
    (hnonempty : compactSet.Nonempty) (hsubset : region ⊆ compactSet)
    (htarget : compactSet ⊆ chart.chart.target)
    (hinside : ∀ point ∈ region, chart.chart.symm point ∈ regularDomain)
    (cutoff : M → ℝ) (hcutoff : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ cutoff)
    (hsupport : HasCompactSupport cutoff) (hsource : tsupport cutoff ⊆ chart.chart.source)
    (hrange : ∀ point, cutoff point ∈ Icc (0 : ℝ) 1)
    (localGraph : IntrinsicH1 data domain hcompact →L[ℝ] H1amb region)
    (hgraph : ∀ function, localGraph function ∈ W12 region)
    (hgenerators : ∀ generator : EnergyGenerator data domain hcompact,
      localGraph generator = restrictAmbientH1 region
        (interiorGeneratorGraph chart cutoff hcutoff hsupport hsource
          (EnergyGenerator.toSmooth data hcompact generator)))
    (inverse : SpatialPoint → M) (hinverse : Measurable inverse)
    (hinverseEq : EqOn inverse chart.chart.symm region)
    (measureBound : ℝ≥0∞) (hmeasureBound : measureBound ≠ ⊤)
    (hdomination : Measure.map inverse (volume.restrict region) ≤ measureBound • data.volume) :
    ∃ constant ≥ (0 : ℝ), ∀ function : IntrinsicH1 data domain hcompact,
      ∀ representative : M → ℝ,
        ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) 1 representative regularDomain →
        (representative =ᵐ[data.volume.restrict regularDomain] IntrinsicH1.valueMap data hcompact function) →
        ∀ heightBound slopeBound : ℝ, 0 ≤ heightBound → 0 ≤ slopeBound →
          (∀ point ∈ regularDomain, |representative point| ≤ heightBound) →
          (∀ point ∈ regularDomain, data.tangentNorm point (data.gradient representative point) ≤ slopeBound) →
          ∀ᵐ point ∂volume.restrict region,
            ‖vectorOfClasses (fun index => localGraph function index.succ) point‖ ≤
              constant * (heightBound + slopeBound) := by
  obtain ⟨ellipticity, hellipticity, hcoercive⟩ :=
    chart.principal_uniformlyElliptic_on_compact data compactSet hcompactSet hnonempty htarget
  let comparison := ellipticity⁻¹
  obtain ⟨cutoffBound, hcutoffBound, hcutoffGradient⟩ :=
    data.exists_global_gradient_bound_of_compact_support cutoff hcutoff hsupport
  let constant := Real.sqrt comparison * (cutoffBound + 1)
  have hconstant : 0 ≤ constant := by dsimp only [constant]; positivity
  refine ⟨constant, hconstant, ?_⟩
  intro function representative hsmooth hvalue heightBound slopeBound hheightBound hslopeBound hheight hslope
  let scalar := fun point => cutoff (chart.chart.symm point) * representative (chart.chart.symm point)
  have hregular (point : SpatialPoint) (hp : point ∈ region) :
      MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) representative (chart.chart.symm point) :=
    ((hsmooth _ (hinside point hp)).contMDiffAt (hregularDomain.mem_nhds (hinside point hp))).mdifferentiableAt (by simp)
  have hscalar : ContDiffOn ℝ 1 scalar region := by
    intro point hp
    have hrep := (hsmooth _ (hinside point hp)).contMDiffAt (hregularDomain.mem_nhds (hinside point hp))
    have hproduct : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 1 (fun other => cutoff other * representative other)
        (chart.chart.symm point) :=
      (hcutoff.contMDiffAt.of_le (by simp)).mul hrep
    exact (chart.scalar_contDiffAt_of_contMDiffAt_one (fun other => cutoff other * representative other)
      (htarget (hsubset hp)) hproduct).contDiffWithinAt
  have hlocalValue := localized_graph_value_ae data hcompact chart region hregion.measurableSet
    (hsubset.trans htarget) cutoff hcutoff hsupport hsource hrange localGraph hgenerators
    inverse hinverse hinverseEq measureBound hmeasureBound hdomination function
  have hpulled := chart.intrinsic_ae_eq_in_coordinates data hinterior hregularDomain.measurableSet hregion.measurableSet
    (hsubset.trans htarget) hinside hvalue
  have hscalarValue : (localGraph function 0 : SpatialPoint → ℝ) =ᵐ[volume.restrict region] scalar := by
    filter_upwards [hlocalValue, hpulled] with point hlocal hpull
    exact hlocal.trans (congrArg (fun value => cutoff (chart.chart.symm point) * value) hpull.symm)
  have hpartials := coordinate_partials_eq_of_mem_W12 hregion (localGraph function) (hgraph function)
    scalar hscalar hscalarValue
  have hscalarGradient : ∀ᵐ point ∂volume.restrict region,
      vectorOfClasses (fun index => localGraph function index.succ) point = gradient scalar point := by
    filter_upwards [vectorOfClasses_ae (fun index => localGraph function index.succ),
      ae_all_iff.mpr hpartials] with point hvector hpartial
    rw [hvector]
    ext index
    exact (hpartial index).trans (gradient_coordinate_apply scalar point index).symm
  have hcoordinate (point : SpatialPoint) (hp : point ∈ region)
      (field : M → ℝ) (hfield : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) field (chart.chart.symm point)) :
      ‖gradient (field ∘ chart.chart.symm) point‖ ≤ Real.sqrt comparison *
        data.tangentNorm (chart.chart.symm point) (data.gradient field (chart.chart.symm point)) := by
    have hfinal := chart.coordinate_gradient_square_le_of_ellipticity data field hfield
      (htarget (hsubset hp)) hellipticity (hcoercive.coercive point (hsubset hp))
    have hroot := Real.sq_sqrt (inv_nonneg.mpr hellipticity.le)
    have hproduct : (Real.sqrt comparison *
        data.tangentNorm (chart.chart.symm point) (data.gradient field (chart.chart.symm point))) ^ 2 =
        comparison * data.tangentNorm (chart.chart.symm point) (data.gradient field (chart.chart.symm point)) ^ 2 := by
      rw [mul_pow, hroot]
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (data.tangentNorm_nonneg _ _))).mp
      (hfinal.trans_eq hproduct.symm)
  filter_upwards [hscalarGradient, ae_restrict_mem hregion.measurableSet] with point hgradient hp
  rw [hgradient]
  have hcutoffAt := hcutoff.mdifferentiableAt (x := chart.chart.symm point) (by simp)
  have hrepAt := hregular point hp
  have hcutCoordinate := hcoordinate point hp cutoff hcutoffAt
  have hrepCoordinate := hcoordinate point hp representative hrepAt
  have hinv := chart.inverse_smooth.contMDiffAt (chart.chart.open_target.mem_nhds (htarget (hsubset hp)))
  have hfirst := (hcutoff.contMDiffAt.comp point hinv).contDiffAt.differentiableAt (by simp)
  have hsecond := (chart.scalar_contDiffAt_of_contMDiffAt_one representative (htarget (hsubset hp))
    ((hsmooth _ (hinside point hp)).contMDiffAt (hregularDomain.mem_nhds (hinside point hp)))).differentiableAt (by simp)
  have hproduct : gradient scalar point =
      cutoff (chart.chart.symm point) • gradient (representative ∘ chart.chart.symm) point +
        representative (chart.chart.symm point) • gradient (cutoff ∘ chart.chart.symm) point := by
    unfold scalar gradient
    have product := fderiv_fun_mul hfirst hsecond
    simp only [Function.comp_apply] at product
    rw [product, map_add, map_smul, map_smul]
  rw [hproduct]
  apply (norm_add_le _ _).trans
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
  have hcutoffNorm : |cutoff (chart.chart.symm point)| ≤ 1 := by
    rw [abs_of_nonneg (hrange _).1]
    exact (hrange _).2
  have hrepNorm : |representative (chart.chart.symm point)| ≤ heightBound := hheight _ (hinside point hp)
  have hrepGradient := hslope _ (hinside point hp)
  calc
    _ ≤ 1 * (Real.sqrt comparison * slopeBound) +
        heightBound * (Real.sqrt comparison * cutoffBound) :=
      add_le_add (mul_le_mul hcutoffNorm
        (hrepCoordinate.trans (mul_le_mul_of_nonneg_left hrepGradient (Real.sqrt_nonneg _)))
          (norm_nonneg _) zero_le_one)
        (mul_le_mul hrepNorm
          (hcutCoordinate.trans (mul_le_mul_of_nonneg_left (hcutoffGradient _) (Real.sqrt_nonneg _)))
            (norm_nonneg _) hheightBound)
    _ ≤ constant * (heightBound + slopeBound) := by
      dsimp only [constant]
      nlinarith [Real.sqrt_nonneg comparison, mul_nonneg hcutoffBound hslopeBound]

end

end JSPPenrose.ManifoldMixedGraph.ArtificialDirichlet
