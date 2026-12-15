import JSPPenrose.AMOuterSigmaWeak

/-! Bounded smooth viscous solutions require no distinguished end. -/
noncomputable section
namespace JSPPenrose.ManifoldMixedGraph.IntrinsicH1

open Manifold MeasureTheory Set
open scoped ContDiff Manifold RealInnerProductSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

local instance amOuterSigmaInteriorMeasurableSpace : MeasurableSpace M := borel M
local instance amOuterSigmaInteriorBorelSpace : BorelSpace M := ⟨rfl⟩

theorem sigma_interior_viscous_solutions (data : SmoothInitialData M) [SigmaCompactSpace M]
    {Ω : Set M} (ho : IsOpen Ω) (hc : IsCompact (closure Ω))
    (hi : Ω ⊆ (𝓡∂ 3).interior M) :
    ∃ C ≥ (0:ℝ), ∀ ν l : ℝ, 0 < ν → 0 < l →
      ∃ u : M → ℝ, ContMDiffOn (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ u Ω ∧
        (∀ x ∈ Ω, |u x| ≤ C / l) ∧ ∀ x ∈ Ω,
        data.regularizedJang data.secondFundamentalForm l u x + ν * data.laplacian u x = 0 := by

  obtain ⟨C,hC,H⟩ := sigma_viscous_jang_weak_solution_uniform_value_bound data hc
  refine ⟨C,hC,?_⟩
  intro ν l hn hl
  obtain ⟨v,hv,hv'⟩ := H ν l hn hl
  let : SecondCountableTopology (EuclideanHalfSpace 3) := (𝓡∂ 3).secondCountableTopology
  let : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 3) M
  let : Measure.IsOpenPosMeasure data.volume := data.volume_isOpenPosMeasure
  have hlocal : ∀ x ∈ Ω, ∃ U : Set M, IsOpen U ∧ x ∈ U ∧ U ⊆ Ω ∧
      ∃ w : M → ℝ, ContinuousOn w U ∧
        w =ᵐ[data.volume.restrict U] valueMap data hc v := by
    intro x hx
    obtain ⟨U,hU,hxU,hu,w,_,hw,he⟩ :=
      exists_interior_viscous_jang_C1_representative data ho hc x hx (hi hx)
        ν l hn v (C/l) (div_nonneg hC hl.le) hv' hv
    exact ⟨U,hU,hxU,hu,w,hw,he⟩
  obtain ⟨u,hu,he,_⟩ :=
    ContinuousRepresentativeGluing.exists_continuous_representative_of_open_local_representatives
      Ω (valueMap data hc v) hlocal
  have hsm : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ u (Ω ∩ (𝓡∂ 3).interior M) :=
    fun x hx => (contMDiffAt_infty_of_viscous_jang_solution data ho hc v ν l hn (C/l)
      (div_nonneg hC hl.le) hv' hv u (hu.mono inter_subset_left) he x hx).contMDiffWithinAt
  have hsub : Ω ⊆ Ω ∩ (𝓡∂ 3).interior M := fun _ h => ⟨h,hi h⟩
  refine ⟨u,hsm.mono hsub,?_,fun x hx =>
    classical_viscous_jang_equation_of_C2_representative data hc ho v ν l hv u
      (hsm.of_le (by simp)) he x hx (hi hx)⟩
  have hmax : (fun x => max |u x| (C/l)) =ᵐ[data.volume.restrict Ω] (fun _ => C/l) := by
    filter_upwards [he,ae_restrict_of_ae hv'] with x he hb
    rw [he,max_eq_right hb]
  exact fun _ hx => max_eq_right_iff.mp
    (Measure.eqOn_open_of_ae_eq hmax ho (hu.abs.sup continuousOn_const) continuousOn_const hx)

end JSPPenrose.ManifoldMixedGraph.IntrinsicH1
