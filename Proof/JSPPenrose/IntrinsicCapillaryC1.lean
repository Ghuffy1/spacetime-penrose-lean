module

public import JSPPenrose.IntrinsicProfileBoundedLoadC1
public import JSPPenrose.IntrinsicProfileBounds
public import JSPPenrose.IntrinsicProfileFiniteSource

/-! Regularity of each fixed-prescription capillary weak solution. The
completed equation supplies the necessary bound for its right hand side. -/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.ManifoldMixedGraph.IntrinsicH1

noncomputable section

open Filter Manifold MeasureTheory Set
open scoped Manifold ContDiff Topology RealInnerProductSpace

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

local instance : MeasurableSpace M := borel M
local instance : BorelSpace M := ⟨rfl⟩

theorem capillary_weak_solution_has_interior_C1 [SecondCountableTopology M]
    (data : SmoothInitialData M) (domain prescribedRegion : Set M) (hopen : IsOpen domain)
    (hc : IsCompact (closure domain)) (hu : UniqueMDiffOn (𝓡∂ 3) prescribedRegion)
    (hi : closure domain ⊆ prescribedRegion)
    (hin : ∀ p ∈ domain, (𝓡∂ 3).IsInteriorPoint p)
    (scale viscosity capillarity : ℝ) (hscale : 0 < scale) (hvisc : 0 < viscosity)
    (hcap : 0 < capillarity) (Z : M → ℝ) (hZ : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) 1 Z)
    (u : IntrinsicH1 data domain hc)
    (weak : ∀ v : IntrinsicH1 data domain hc,
      profileFluxFunctional data hc scale hscale Z hZ.continuous u v +
        viscosity * dirichletForm data hc u v +
        capillarity * inner ℝ (valueMap data hc u) (valueMap data hc v) =
          inner ℝ (profileSourceWithin data hc prescribedRegion hu hi scale hscale Z hZ.contMDiffOn u)
            (valueMap data hc v)) :
    ∃ F : M → ℝ, ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) 1 F domain ∧
      F =ᵐ[data.volume.restrict domain] valueMap data hc u := by
  let source := profileSourceWithin data hc prescribedRegion hu hi scale hscale Z hZ.contMDiffOn u
  let value := valueMap data hc u
  let load := source - capillarity • value
  obtain ⟨C,hC,hsource⟩ := exists_profileSourceWithin_ae_bound data hc prescribedRegion
    hu hi scale hscale Z hZ.contMDiffOn
  have hvalue := profile_weak_abs_value_le data hc scale hscale Z hZ.continuous viscosity
    capillarity C hvisc.le hcap hC u source (hsource u) weak
  have hbound : ∀ᵐ p ∂data.volume, |load p| ≤ C+C := by
    filter_upwards [hsource u,hvalue,Lp.coeFn_sub source (capillarity • value),
      Lp.coeFn_smul capillarity value] with p hs hv hsub hsmul
    change |source p| ≤ C at hs
    change |value p| ≤ C / capillarity at hv
    change |(source - capillarity • value) p| ≤ C+C
    rw [hsub, Pi.sub_apply, hsmul, Pi.smul_apply, smul_eq_mul]
    apply (abs_sub _ _).trans (add_le_add hs ?_)
    rw [abs_mul, abs_of_pos hcap, mul_comm]
    exact (le_div_iff₀ hcap).mp hv
  have equation (v : IntrinsicH1 data domain hc) :
      profileFluxFunctional data hc scale hscale Z hZ.continuous u v +
        viscosity * dirichletForm data hc u v = inner ℝ load (valueMap data hc v) := by
    change _ = inner ℝ (source - capillarity • value) _
    rw [inner_sub_left, real_inner_smul_left]
    exact eq_sub_of_add_eq (weak v)
  have localC1 (p : M) (hp : p ∈ domain) :=
    exists_local_C1_of_viscous_profile_load data hopen hc p hp (hin p hp) scale viscosity hscale
      hvisc Z hZ u load (C+C) (add_nonneg hC hC) hbound equation
  letI : Measure.IsOpenPosMeasure data.volume := data.volume_isOpenPosMeasure
  obtain ⟨F, _, hequal, hglue⟩ :=
    ContinuousRepresentativeGluing.exists_continuous_representative_of_open_local_representatives
      domain (valueMap data hc u) (fun p hp => by
        obtain ⟨U, hU, hpU, hsub, G, hG, heG⟩ := localC1 p hp
        exact ⟨U, hU, hpU, hsub, G, hG.continuousOn, heG⟩)
  refine ⟨F, ?_, hequal⟩
  intro p hp
  obtain ⟨U, hU, hpU, hsub, G, hG, heG⟩ := localC1 p hp
  have same := hglue U hU hsub G hG.continuousOn heG
  exact (((hG p hpU).contMDiffAt (hU.mem_nhds hpU)).congr_of_eventuallyEq
    (Filter.mem_of_superset (hU.mem_nhds hpU) same)).contMDiffWithinAt

end

end JSPPenrose.ManifoldMixedGraph.IntrinsicH1
