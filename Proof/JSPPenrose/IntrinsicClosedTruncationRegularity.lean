module

public import JSPPenrose.IntrinsicDomainSmoothness
public import JSPPenrose.ArtificialSphereNeighborhood
public import JSPPenrose.RelativeRepresentativeGluing
public import JSPPenrose.CoordinateTruncationGeometry

/-!
An actual intrinsic variational solution has one C2 representative on the
closed coordinate truncation. Its restriction to the open truncation is
smooth, its artificial boundary value is zero, and its physical Neumann
value is zero. The source includes the Laplacian of the prescribed lift.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section

open Filter Manifold MeasureTheory Metric Set
open scoped Topology ContDiff Manifold ENNReal

namespace JSPPenrose.ManifoldMixedGraph

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

local instance closedTruncationMeasurableSpace : MeasurableSpace M := borel M
local instance closedTruncationBorelSpace : BorelSpace M := ⟨rfl⟩

theorem exists_regular_representative_on_closed_truncation
    (data : SmoothInitialData M) (endChart : AsymptoticEnd M)
    (radius : ℝ) (hlarge : endChart.radius < radius)
    (hcore : endChart.compactSet ⊆ interior (endChart.outerTail radius)ᶜ)
    (hcompact : IsCompact (closure (interior (endChart.outerTail radius)ᶜ)))
    (drift regularizer forcing lift : M → ℝ)
    (hdrift : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ drift)
    (hregularizer : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ regularizer)
    (hforcing : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ forcing)
    (hlift : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ lift)
    (hregularizerPositive : ∀ point, 0 < regularizer point) :
    let totalForcing := fun point => forcing point + data.laplacian lift point
    let htotalForcing : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ totalForcing :=
      hforcing.add (fun point => data.laplacian_smoothAt (hlift.contMDiffAt (x := point)))
    let domain := interior (endChart.outerTail radius)ᶜ
    ∀ function : IntrinsicH1 data domain hcompact,
      (∀ test : IntrinsicH1 data domain hcompact,
        IntrinsicH1.dirichletForm data hcompact function test =
          inner ℝ (IntrinsicH1.regularizedSource data hcompact drift regularizer totalForcing lift
            hdrift.continuous hregularizer.continuous htotalForcing.continuous hlift function)
            (IntrinsicH1.valueMap data hcompact test)) →
      ∃ representative : M → ℝ,
        ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 representative (endChart.outerTail radius)ᶜ ∧
        ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ representative domain ∧
        (representative =ᵐ[data.volume.restrict domain]
          (IntrinsicH1.valueMap data hcompact function : M → ℝ)) ∧
        (∀ point ∈ (endChart.outerTail radius)ᶜ, point ∉ domain → representative point = 0) ∧
        ∀ point : BoundaryPoint M, point.val ∈ domain →
          mvfderiv (I := 𝓡∂ 3) representative point.val (data.boundaryUnitNormal.value point) = 0 := by
  dsimp only
  let totalForcing := fun point => forcing point + data.laplacian lift point
  have htotalForcing : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ totalForcing :=
    hforcing.add (fun point => data.laplacian_smoothAt (hlift.contMDiffAt (x := point)))
  let closedDomain := (endChart.outerTail radius)ᶜ
  let domain := interior closedDomain
  have hclosure : closure domain = closedDomain :=
    endChart.closure_interior_compl_outerTail hlarge.le hcore
  have hregular : closedDomain ⊆ closure (interior closedDomain) := by
    change closedDomain ⊆ closure domain
    rw [hclosure]
  have hsubset : domain ⊆ closedDomain := interior_subset
  intro function hequation
  let value : M → ℝ := IntrinsicH1.valueMap data hcompact function
  obtain ⟨openRepresentative, hopenSmooth, hopenEqual, hopenNeumann⟩ :=
    exists_smooth_representative_on_open_domain data hcompact isOpen_interior endChart
      drift regularizer totalForcing lift hdrift hregularizer htotalForcing hlift
      hregularizerPositive function hequation
  have hsphere (point : M) (hpoint : point ∈ closedDomain) (hnot : point ∉ domain) :
      ∃ neighborhood : Set M, IsOpen neighborhood ∧ point ∈ neighborhood ∧
        ∃ localRepresentative : M → ℝ,
          ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 localRepresentative (neighborhood ∩ closedDomain) ∧
          ContinuousOn localRepresentative (neighborhood ∩ closedDomain) ∧
          (localRepresentative =ᵐ[data.volume.restrict (neighborhood ∩ domain)] value) ∧
          ∀ other ∈ neighborhood ∩ frontier domain, localRepresentative other = 0 := by
    obtain hinside | ⟨hsource, hnorm⟩ :=
      (endChart.mem_compl_outerTail_iff_interior_or_sphere hlarge.le hcore point).mp hpoint
    · exact False.elim (hnot hinside)
    obtain ⟨neighborhood, hneighborhood, hmember, hlocal⟩ :=
      ArtificialDirichlet.exists_sphere_classical_intrinsic_neighborhood data endChart
        radius hlarge (endChart.chart point) hnorm hcompact drift regularizer forcing lift
        hdrift hregularizer hforcing hlift (fun other => (hregularizerPositive other).ne')
    obtain ⟨localRepresentative, hC2, hcontinuous, hequal, hzero, _hequation, _htotalC2, _htrace⟩ :=
      hlocal function hequation
    have hmemberPoint : point ∈ neighborhood := by
      simpa only [endChart.chart.left_inv hsource] using hmember
    rw [hclosure] at hC2 hcontinuous
    exact ⟨neighborhood, hneighborhood, hmemberPoint,
      localRepresentative, hC2, hcontinuous, hequal, hzero⟩
  have hlocal (point : M) (hpoint : point ∈ closedDomain) :
      ∃ neighborhood : Set M, IsOpen neighborhood ∧ point ∈ neighborhood ∧
        ∃ localRepresentative : M → ℝ,
          ContinuousOn localRepresentative (neighborhood ∩ closedDomain) ∧
          (localRepresentative =ᵐ[data.volume.restrict (neighborhood ∩ interior closedDomain)] value) ∧
          ContMDiffWithinAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 localRepresentative closedDomain point := by
    by_cases hinside : point ∈ domain
    · refine ⟨domain, isOpen_interior, hinside, openRepresentative,
        hopenSmooth.continuousOn.mono inter_subset_left, ?_, ?_⟩
      · simpa only [domain, inter_self] using hopenEqual
      · exact ((hopenSmooth.contMDiffAt (isOpen_interior.mem_nhds hinside)).of_le
          (by norm_num : (2 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).contMDiffWithinAt
    · obtain ⟨neighborhood, hneighborhood, hmember, localRepresentative,
        hC2, hcontinuous, hequal, _hzero⟩ := hsphere point hpoint hinside
      have hneighborhoodWithin : neighborhood ∩ closedDomain ∈ 𝓝[closedDomain] point :=
        inter_mem (mem_nhdsWithin_of_mem_nhds (hneighborhood.mem_nhds hmember)) self_mem_nhdsWithin
      exact ⟨neighborhood, hneighborhood, hmember, localRepresentative,
        hcontinuous, hequal,
        (hC2 point ⟨hmember, hpoint⟩).mono_of_mem_nhdsWithin hneighborhoodWithin⟩
  obtain ⟨representative, _hcontinuous, hequal, hC2, hunique⟩ :=
    exists_relative_intrinsic_representative data endChart closedDomain hregular value 2 hlocal
  have hopenRelative : ContinuousOn openRepresentative (domain ∩ closedDomain) :=
    hopenSmooth.continuousOn.mono inter_subset_left
  have hopenAE : openRepresentative =ᵐ[data.volume.restrict (domain ∩ interior closedDomain)] value := by
    simpa only [domain, inter_self] using hopenEqual
  have hmatch := hunique domain isOpen_interior openRepresentative hopenRelative hopenAE
  have hopenEq : EqOn representative openRepresentative domain :=
    fun point hpoint => hmatch ⟨hpoint, hsubset hpoint⟩
  refine ⟨representative, hC2, hopenSmooth.congr hopenEq, hequal, ?_, ?_⟩
  · intro point hpoint hnot
    obtain ⟨neighborhood, hneighborhood, hmember, localRepresentative,
        _hlocalC2, hlocalContinuous, hlocalEqual, hzero⟩ := hsphere point hpoint hnot
    have hmatchLocal := hunique neighborhood hneighborhood localRepresentative hlocalContinuous hlocalEqual
    have hfrontier : point ∈ frontier domain := by
      rw [frontier, isOpen_interior.interior_eq, hclosure]
      exact ⟨hpoint, hnot⟩
    exact (hmatchLocal ⟨hmember, hpoint⟩).trans (hzero point ⟨hmember, hfrontier⟩)
  · intro point hpoint
    have heventually : representative =ᶠ[𝓝 point.val] openRepresentative :=
      Filter.mem_of_superset (isOpen_interior.mem_nhds hpoint) hopenEq
    rw [mvfderiv_eq_of_eventuallyEq heventually]
    exact hopenNeumann point hpoint

end JSPPenrose.ManifoldMixedGraph
