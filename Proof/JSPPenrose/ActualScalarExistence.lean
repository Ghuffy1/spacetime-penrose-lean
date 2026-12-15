module

public import JSPPenrose.IntrinsicClassicalTruncation
public import JSPPenrose.CoordinateTruncationGeometry
public import JSPPenrose.CofinalScalarC2Solution

/-!
Actual intrinsic variational solutions give a cofinal family of classical
coordinate-truncation solutions. One compactly supported Neumann lift is
used for the entire family. The established compactness theorem then gives
a global decaying C2 solution for the original scalar coefficients.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open Filter Manifold Set
open scoped Topology ContDiff Manifold

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ConnectedSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

namespace ScalarEquationCoefficients

variable {endChart : AsymptoticEnd M} {data : SmoothInitialData M}

theorem exists_cofinal_classical_solutions
    (coefficients : ScalarEquationCoefficients endChart data)
    (hdecay : endChart.HasRequiredDecay data) (hcoreNonempty : endChart.compactSet.Nonempty)
    (lowerRadius : ℝ) :
    ∃ radius : ℕ → ℝ, Tendsto radius atTop atTop ∧
      (∀ index, endChart.radius < radius index ∧ lowerRadius ≤ radius index) ∧
      (∀ index, IsCompact (endChart.outerTail (radius index))ᶜ) ∧
      (∀ index, (endChart.outerTail lowerRadius)ᶜ ⊆ (endChart.outerTail (radius index))ᶜ) ∧
      (∀ compactSet : Set M, IsCompact compactSet → ∀ᶠ index in atTop,
        compactSet ⊆ interior (endChart.outerTail (radius index))ᶜ) ∧
      ∃ sequence : ℕ → M → ℝ,
        (∀ index, ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 (sequence index)
          (endChart.outerTail (radius index))ᶜ) ∧
        (∀ index, ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ (sequence index)
          (interior (endChart.outerTail (radius index))ᶜ)) ∧
        (∀ index point, point ∈ (endChart.outerTail (radius index))ᶜ →
          point ∉ interior (endChart.outerTail (radius index))ᶜ → sequence index point = 0) ∧
        (∀ index (point : BoundaryPoint M), point.val ∈ interior (endChart.outerTail (radius index))ᶜ →
          mvfderiv (I := 𝓡∂ 3) (sequence index) point.val (data.boundaryUnitNormal.value point) = -1) ∧
        ∀ index point, point ∈ interior (endChart.outerTail (radius index))ᶜ →
          (𝓡∂ 3).IsInteriorPoint point →
          data.laplacian (sequence index) point + data.regularizedLaplacianSource (sequence index)
            coefficients.drift coefficients.regularizer coefficients.forcing point = 0 := by
  classical
  obtain ⟨lift, hlift, hliftCompact, _hliftNonpositive, _hliftBoundary, hliftNeumann⟩ :=
    data.exists_compact_neumann_lift endChart
  obtain ⟨geometryRadius, hgeometryRadius, hcore⟩ :=
    endChart.exists_radius_core_subset_interior_compl_outerTail data hdecay
  obtain ⟨supportRadius, _hsupportRadius, havoidsSupport⟩ :=
    endChart.exists_radius_avoiding_compact data hdecay hliftCompact
  let cutoff := max geometryRadius (max lowerRadius (supportRadius + 1))
  let radius (index : ℕ) : ℝ := cutoff + index
  have htendsto : Tendsto radius atTop atTop :=
    tendsto_atTop_add_const_left _ cutoff tendsto_natCast_atTop_atTop
  have hcutoff (index : ℕ) : cutoff ≤ radius index := by
    dsimp only [radius]
    exact le_add_of_nonneg_right (Nat.cast_nonneg index)
  have hgeometry (index : ℕ) : geometryRadius ≤ radius index :=
    (le_max_left _ _).trans (hcutoff index)
  have hlower (index : ℕ) : lowerRadius ≤ radius index :=
    (le_max_left lowerRadius (supportRadius + 1)).trans
      ((le_max_right geometryRadius (max lowerRadius (supportRadius + 1))).trans (hcutoff index))
  have hsupport (index : ℕ) : supportRadius < radius index := by
    have hle : supportRadius + 1 ≤ radius index :=
      (le_max_right lowerRadius (supportRadius + 1)).trans
        ((le_max_right geometryRadius (max lowerRadius (supportRadius + 1))).trans (hcutoff index))
    linarith
  have hlarge (index : ℕ) : endChart.radius < radius index :=
    hgeometryRadius.trans_le (hgeometry index)
  have hcoreInterior (index : ℕ) :
      endChart.compactSet ⊆ interior (endChart.outerTail (radius index))ᶜ :=
    hcore (radius index) (hgeometry index)
  have hcompact (index : ℕ) : IsCompact (endChart.outerTail (radius index))ᶜ :=
    endChart.isCompact_compl_outerTail data hdecay hcoreNonempty (hlarge index).le
  have hcontains (index : ℕ) :
      (endChart.outerTail lowerRadius)ᶜ ⊆ (endChart.outerTail (radius index))ᶜ := by
    intro point hpoint htail
    exact hpoint (endChart.outerTail_antitone (hlower index) htail)
  have hcofinal (compactSet : Set M) (hcompactSet : IsCompact compactSet) :
      ∀ᶠ index in atTop, compactSet ⊆ interior (endChart.outerTail (radius index))ᶜ :=
    endChart.eventually_compact_subset_interior_compl_outerTail data hdecay radius htendsto hcompactSet
  have hliftOuter (index : ℕ) : ∀ point ∈ (endChart.outerTail (radius index))ᶜ,
      point ∉ interior (endChart.outerTail (radius index))ᶜ → lift point = 0 := by
    intro point hpoint hnotInterior
    rcases (endChart.mem_compl_outerTail_iff_interior_or_sphere
      (hlarge index).le (hcoreInterior index) point).mp hpoint with hinterior | ⟨hsource, hnorm⟩
    · exact False.elim (hnotInterior hinterior)
    · have hnotSupport : endChart.chart.symm (endChart.chart point) ∉ tsupport lift :=
        havoidsSupport (endChart.chart point) (by rw [hnorm]; exact hsupport index)
      rw [endChart.chart.left_inv hsource] at hnotSupport
      exact image_eq_zero_of_notMem_tsupport hnotSupport
  have hexists (index : ℕ) :=
    ManifoldMixedGraph.exists_classical_solution_on_actual_truncation data endChart hdecay hcoreNonempty
      (radius index) (hlarge index) (hcoreInterior index)
      coefficients.drift coefficients.regularizer coefficients.forcing lift
      coefficients.drift_smooth coefficients.regularizer_smooth coefficients.forcing_smooth hlift
      coefficients.regularizer_pos (hliftOuter index) hliftNeumann
  choose sequence hregular hsmooth hzero hneumann hequation using hexists
  exact ⟨radius, htendsto, (fun index => ⟨hlarge index, hlower index⟩), hcompact,
    hcontains, hcofinal, sequence, hregular, hsmooth, hzero, hneumann, hequation⟩

theorem exists_decaying_C2_solution
    (coefficients : ScalarEquationCoefficients endChart data)
    (hdecay : endChart.HasRequiredDecay data) (hcoreNonempty : endChart.compactSet.Nonempty) :
    ∃ solution : M → ℝ,
      ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 solution ∧
      (∀ point : BoundaryPoint M,
        mvfderiv (I := 𝓡∂ 3) solution point.val (data.boundaryUnitNormal.value point) = -1) ∧
      Tendsto solution (cocompact M) (𝓝 0) ∧
      LocalScalarWeakEquations data solution coefficients.drift coefficients.regularizer coefficients.forcing ∧
      ∀ point, (𝓡∂ 3).IsInteriorPoint point →
        -data.laplacian solution point = data.regularizedLaplacianSource solution
          coefficients.drift coefficients.regularizer coefficients.forcing point := by
  obtain ⟨coreRadius, _hcoreRadius, _hcoreLarge, hlimit⟩ :=
    coefficients.exists_decaying_C2_solution_of_cofinal_classical_truncated_solutions hdecay hcoreNonempty
  obtain ⟨radius, _hradius, _hlarge, hcompact, hcontains, hcofinal,
      sequence, hregular, _hsmooth, hzero, hneumann, hequation⟩ :=
    coefficients.exists_cofinal_classical_solutions hdecay hcoreNonempty coreRadius
  obtain ⟨solution, hC2, hneumannLimit, hdecayLimit, hweak, hpointwise,
      _subsequence, _hsubsequence, _hconvergence, _hderivatives⟩ :=
    hlimit (fun index => (endChart.outerTail (radius index))ᶜ) hcompact hcontains hcofinal
      sequence hregular hzero hneumann hequation
  exact ⟨solution, hC2, hneumannLimit, hdecayLimit, hweak, hpointwise⟩

end ScalarEquationCoefficients

end

end JSPPenrose
