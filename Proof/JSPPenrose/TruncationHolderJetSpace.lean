module

public import JSPPenrose.CompactTruncationHolderAtlas
public import JSPPenrose.FiniteHolderJetSpace

/-! Actual closed-carrier functions give matching jets on the fixed finite atlas. -/

@[expose] public section

namespace JSPPenrose.CompactHolderAtlas

noncomputable section

open scoped NNReal

open Filter Manifold Metric Set
open scoped ContDiff Manifold Topology

variable {M Index : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  [Fintype Index] (carrier : Set M) (patch : Index → CompactHolderCoordinatePatch carrier)

local instance : ∀ index, CompactSpace (patch index).region :=
  fun index => isCompact_iff_compactSpace.mp (patch index).compact

abbrev Space (exponent : ℝ≥0) (outer : Set M) : Type _ :=
  FiniteHolderJetSpace.Space (fun index => (patch index).region)
    (fun index => (patch index).convex) (fun index => (patch index).closure_interior)
    exponent (fun index => (patch index).parametrization) outer

def ofFunction (exponent : ℝ≥0) (outer : Set M) (function : M → ℝ)
    (hfunction : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) 1 function carrier)
    (constant : Index → ℝ) (hconstant : ∀ index, 0 ≤ constant index)
    (hholder : ∀ index, ∀ first ∈ (patch index).region, ∀ last ∈ (patch index).region,
      ‖fderivWithin ℝ (function ∘ (patch index).parametrization) (patch index).region first -
        fderivWithin ℝ (function ∘ (patch index).parametrization) (patch index).region last‖ ≤
          constant index * dist first last ^ (exponent : ℝ))
    (hzero : ∀ point ∈ outer, function point = 0) : Space carrier patch exponent outer :=
  FiniteHolderJetSpace.ofFunction (fun index => (patch index).region)
    (fun index => (patch index).convex) (fun index => (patch index).closure_interior)
    exponent (fun index => (patch index).parametrization) outer function
    (fun index => (patch index).scalar_contDiffOn function hfunction)
    (fun index => (patch index).uniqueDiff) constant hconstant hholder hzero

theorem reconstruct_contMDiffOn (exponent : ℝ≥0) (outer : Set M)
    (family : Space carrier patch exponent outer)
    (hcover : ∀ point ∈ carrier, ∃ index, point ∈ (patch index).neighborhood) :
    ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) 1
      (FiniteHolderJetSpace.reconstruct (fun index => (patch index).region)
        (fun index => (patch index).convex) (fun index => (patch index).closure_interior)
        exponent (fun index => (patch index).parametrization) outer family) carrier := by
  apply contMDiffOn_of_locally_contMDiffOn
  intro point hpoint
  obtain ⟨index, hneighborhood⟩ := hcover point hpoint
  let localScalar := CompactC1Jet.scalar
    ((family.val index).val.1 : CompactC1Jet.Ambient (patch index).region)
  have hlocal : ContDiffOn ℝ 1 localScalar (patch index).region :=
    HolderDerivativeJet.scalar_contDiffOn_one (patch index).convex (patch index).closure_interior
      exponent (family.val index) (patch index).uniqueDiff
  have hcoordinate : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, SpatialPoint) 1
      (patch index).coordinate ((patch index).neighborhood ∩ carrier) :=
    ((patch index).coordinate_smooth.of_le (by simp)).mono inter_subset_left
  have hcomposition := hlocal.contMDiffOn.comp hcoordinate (patch index).coordinate_mapsTo
  have hagrees : ∀ other ∈ (patch index).neighborhood ∩ carrier,
      FiniteHolderJetSpace.reconstruct (fun index => (patch index).region)
        (fun index => (patch index).convex) (fun index => (patch index).closure_interior)
        exponent (fun index => (patch index).parametrization) outer family other =
          (localScalar ∘ (patch index).coordinate) other := by
    intro other hother
    have hcoordinate := (patch index).coordinate_mapsTo hother
    have hsame := FiniteHolderJetSpace.reconstruct_local (fun index => (patch index).region)
      (fun index => (patch index).convex) (fun index => (patch index).closure_interior)
      exponent (fun index => (patch index).parametrization) outer family index
      ⟨(patch index).coordinate other, hcoordinate⟩
    rw [(patch index).parametrization_coordinate other hother] at hsame
    change _ = CompactC1Jet.scalar
      ((family.val index).val.1 : CompactC1Jet.Ambient (patch index).region)
      ((patch index).coordinate other)
    rw [CompactC1Jet.scalar_of_mem _ hcoordinate]
    exact hsame
  refine ⟨(patch index).neighborhood, (patch index).neighborhood_open, hneighborhood, ?_⟩
  simpa only [inter_comm] using hcomposition.congr hagrees

theorem reconstruct_ofFunction (exponent : ℝ≥0) (outer : Set M) (function : M → ℝ)
    (hfunction : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) 1 function carrier)
    (constant : Index → ℝ) (hconstant : ∀ index, 0 ≤ constant index)
    (hholder : ∀ index, ∀ first ∈ (patch index).region, ∀ last ∈ (patch index).region,
      ‖fderivWithin ℝ (function ∘ (patch index).parametrization) (patch index).region first -
        fderivWithin ℝ (function ∘ (patch index).parametrization) (patch index).region last‖ ≤
          constant index * dist first last ^ (exponent : ℝ))
    (hzero : ∀ point ∈ outer, function point = 0)
    (hcover : ∀ point ∈ carrier, ∃ index, ∃ coordinate ∈ (patch index).region,
      (patch index).parametrization coordinate = point) :
    EqOn (FiniteHolderJetSpace.reconstruct (fun index => (patch index).region)
      (fun index => (patch index).convex) (fun index => (patch index).closure_interior)
      exponent (fun index => (patch index).parametrization) outer
      (ofFunction carrier patch exponent outer function hfunction constant hconstant hholder hzero))
      function carrier := by
  have hsame := FiniteHolderJetSpace.reconstruct_ofFunction (fun index => (patch index).region)
    (fun index => (patch index).convex) (fun index => (patch index).closure_interior)
    exponent (fun index => (patch index).parametrization) outer function
    (fun index => (patch index).scalar_contDiffOn function hfunction)
    (fun index => (patch index).uniqueDiff) constant hconstant hholder hzero
  intro point hpoint
  obtain ⟨index, coordinate, hcoordinate, hequal⟩ := hcover point hpoint
  exact hsame ⟨index, ⟨coordinate, hcoordinate⟩, hequal⟩


end

end JSPPenrose.CompactHolderAtlas
