module

public import JSPPenrose.ZeroExponentHolderJet
public import JSPPenrose.TruncationHolderJetSpace
public import JSPPenrose.ScalarC1Compactness

/-! A C1 Banach carrier using the existing finite matching-jet space at exponent zero. -/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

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

abbrev C1Space (outer : Set M) : Type _ := Space carrier patch 0 outer

def ofC1Function (outer : Set M) (function : M → ℝ)
    (hfunction : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) 1 function carrier)
    (hzero : ∀ point ∈ outer, function point = 0) : C1Space carrier patch outer :=
  FiniteHolderJetSpace.ofLocalJets (fun index => (patch index).region)
    (fun index => (patch index).convex) (fun index => (patch index).closure_interior)
    0 (fun index => (patch index).parametrization) outer function
    (fun index => HolderDerivativeJet.ofC1Jet (patch index).convex (patch index).closure_interior
      (CompactC1Jet.ofFunctionToSpace (patch index).convex (patch index).closure_interior
        (function ∘ (patch index).parametrization) ((patch index).scalar_contDiffOn function hfunction)
        (patch index).uniqueDiff))
    (fun _ _ => rfl) hzero

theorem ofC1Function_reconstruct (outer : Set M) (function : M → ℝ)
    (hfunction : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) 1 function carrier)
    (hzero : ∀ point ∈ outer, function point = 0) :
    EqOn (FiniteHolderJetSpace.reconstruct (fun index => (patch index).region)
      (fun index => (patch index).convex) (fun index => (patch index).closure_interior)
      0 (fun index => (patch index).parametrization) outer
      (ofC1Function carrier patch outer function hfunction hzero)) function
      (FiniteHolderJetSpace.covered (fun index => (patch index).region)
        (fun index => (patch index).parametrization)) := by
  rintro point ⟨index, coordinate, rfl⟩
  rw [FiniteHolderJetSpace.reconstruct_local]
  rfl

theorem ofC1Function_reconstruct_on_carrier (outer : Set M) (function : M → ℝ)
    (hfunction : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) 1 function carrier)
    (hzero : ∀ point ∈ outer, function point = 0)
    (hcover : ∀ point ∈ carrier, ∃ index, point ∈ (patch index).neighborhood) :
    EqOn (FiniteHolderJetSpace.reconstruct (fun index => (patch index).region)
      (fun index => (patch index).convex) (fun index => (patch index).closure_interior)
      0 (fun index => (patch index).parametrization) outer
      (ofC1Function carrier patch outer function hfunction hzero)) function carrier := by
  apply (ofC1Function_reconstruct carrier patch outer function hfunction hzero).mono
  intro point hpoint
  obtain ⟨index, hmember⟩ := hcover point hpoint
  exact ⟨index, ⟨(patch index).coordinate point,
    (patch index).coordinate_mapsTo ⟨hmember, hpoint⟩⟩,
    (patch index).parametrization_coordinate point ⟨hmember, hpoint⟩⟩

theorem ofC1Function_norm_le (outer : Set M) (function : M → ℝ)
    (hfunction : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) 1 function carrier)
    (hzero : ∀ point ∈ outer, function point = 0)
    (bound : ℝ) (hbound : 0 ≤ bound)
    (hjet : ∀ index point, point ∈ (patch index).region →
      ‖scalarFirstJetWithin (patch index).region
        (function ∘ (patch index).parametrization) point‖ ≤ bound) :
    ‖ofC1Function carrier patch outer function hfunction hzero‖ ≤ 2 * bound := by
  apply (FiniteHolderJetSpace.norm_le_iff (fun index => (patch index).region)
    (fun index => (patch index).convex) (fun index => (patch index).closure_interior)
    0 (fun index => (patch index).parametrization) outer _ (2 * bound) (by positivity)).mpr
  intro index
  change ‖HolderDerivativeJet.ofC1Jet (patch index).convex (patch index).closure_interior
    (CompactC1Jet.ofFunctionToSpace (patch index).convex (patch index).closure_interior
      (function ∘ (patch index).parametrization) ((patch index).scalar_contDiffOn function hfunction)
      (patch index).uniqueDiff)‖ ≤ 2 * bound
  apply (HolderDerivativeJet.ofC1Jet_norm_le _ _ _).trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 2)
  change ‖CompactC1Jet.ofFunction (function ∘ (patch index).parametrization)
    ((patch index).scalar_contDiffOn function hfunction) (patch index).uniqueDiff‖ ≤ bound
  apply (CompactC1Jet.ofFunction_norm_le (function ∘ (patch index).parametrization)
    ((patch index).scalar_contDiffOn function hfunction) (patch index).uniqueDiff bound hbound).mpr
  intro point hpoint
  have h := hjet index point hpoint
  change max ‖(function ∘ (patch index).parametrization) point‖
    ‖fderivWithin ℝ (function ∘ (patch index).parametrization) (patch index).region point‖ ≤ bound at h
  exact ⟨by simpa only [Real.norm_eq_abs] using (le_max_left _ _).trans h,
    (le_max_right _ _).trans h⟩

theorem C1Space_norm_le_of_local_C1_bound (outer : Set M)
    (family : C1Space carrier patch outer) (bound : ℝ) (hbound : 0 ≤ bound)
    (hlocal : ∀ index, ‖(family.val index).val.1‖ ≤ bound) : ‖family‖ ≤ 2 * bound := by
  apply (FiniteHolderJetSpace.norm_le_iff (fun index => (patch index).region)
    (fun index => (patch index).convex) (fun index => (patch index).closure_interior)
    0 (fun index => (patch index).parametrization) outer _ (2 * bound) (by positivity)).mpr
  intro index
  exact (HolderDerivativeJet.zero_exponent_norm_le_two_first _ _ (family.val index)).trans
    (mul_le_mul_of_nonneg_left (hlocal index) (by norm_num))


end

end JSPPenrose.CompactHolderAtlas
