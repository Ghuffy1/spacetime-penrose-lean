import FirstCutViscosity
import JSPPenrose.IntrinsicProfileFiniteSource
import TwoEndClosedHeight
import ClosedCutGeometry
import TwoEndTerminalEnergy
import Mathlib.Topology.TietzeExtension

/-! The viscous first equation with prescribed data of class C¹ only on the
closed two-ended cut. The principal flux depends on the values on the cut,
and the source uses the actual one-sided gradient of the prescribed data. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.ManifoldMixedGraph.IntrinsicH1
open Set Manifold MeasureTheory
open scoped Manifold ContDiff Topology
variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M]

theorem cut_flux_congr (data : SmoothInitialData M) {Ω : Set M} (hc : IsCompact (closure Ω))
    (n : ℝ) (hn : 0<n) (first second : M → ℝ) (hf : Continuous first) (hs : Continuous second)
    (same : EqOn first second (closure Ω)) (u : IntrinsicH1 data Ω hc) :
    profileFluxFunctional data hc n hn first hf u = profileFluxFunctional data hc n hn second hs u := by
  refine UniformSpace.Completion.induction_on u ?_ ?_
  · exact isClosed_eq (profileFluxFunctional_lipschitz data hc n hn first hf).continuous
      (profileFluxFunctional_lipschitz data hc n hn second hs).continuous
  · intro f
    rw [profileFluxFunctional_coe,profileFluxFunctional_coe]
    ext v
    refine UniformSpace.Completion.induction_on v ?_ ?_
    · exact isClosed_eq (by fun_prop) (by fun_prop)
    · intro g
      rw [EnergyGenerator.profileFluxExtendedFunctional_coe,EnergyGenerator.profileFluxExtendedFunctional_coe]
      unfold EnergyGenerator.profileFluxPairing
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun x => by
        by_cases hx : x∈closure Ω
        · simp only [EnergyGenerator.profileFluxDensity,SmoothInitialData.profileFlux,
            SmoothInitialData.profileWeight,SmoothInitialData.profileHeight,same hx]
        · have vanishes (z : M → ℝ) :
              EnergyGenerator.profileFluxDensity data hc n hn z f g x = 0 := by
            by_contra nonzero
            exact hx (subset_closure ((EnergyGenerator.toSmooth data hc g).property.2
              (EnergyGenerator.profileFluxDensity_support data hc n hn z f g (subset_tsupport _ nonzero))))
          exact (vanishes first).trans (vanishes second).symm

end JSPPenrose.ManifoldMixedGraph.IntrinsicH1

namespace JSPPenrose.FixedProfileJet
open Set Manifold MeasureTheory OuterAtlas ManifoldMixedGraph IntrinsicH1
open scoped ContDiff Manifold Topology RealInnerProductSpace
variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M]
local instance firstClosedMeas : MeasurableSpace M := borel M
local instance firstClosedBorel : BorelSpace M := ⟨rfl⟩

/-- The bound is chosen before either positive regularization parameter.
The equation holds for every continuous extension of the prescribed values,
and it uses the same solution for every such extension. -/
theorem prepared_two_end_first_viscous_solve (seed data : SmoothInitialData M)
    (c b : SmoothCoordinateChart M) (r₁ r₂ rate : ℝ) (geom : PreparedHeightGeometry seed c b r₁ r₂ rate)
    (R T : ℝ) (hR : 0<R) (hT : 0<T) (largeR : r₁≤R) (largeT : r₂≤T) :
    let D := twoEndTruncation c b R T
    ∃ hc : IsCompact (closure (interior D)), ∃ unique : UniqueMDiffOn (𝓡∂ 3) D,
    ∃ inside : closure (interior D)⊆D, ∀ (n : ℝ) (hn : 0<n) (Z : M → ℝ)
      (hz : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ,ℝ) 1 Z D),
      (∃ extension : C(M,ℝ), EqOn extension Z D) ∧ ∃ B≥(0:ℝ),
      ∀ ν τ : ℝ, 0<ν → 0<τ → ∃ u : IntrinsicH1 data (interior D) hc,
        (∀ᵐ x ∂data.volume, |valueMap data hc u x|≤B/τ) ∧
        ∀ extension : C(M,ℝ), EqOn extension Z D → ∀ v : IntrinsicH1 data (interior D) hc,
          profileFluxFunctional data hc n hn extension extension.continuous u v +
            ν * dirichletForm data hc u v + τ * inner ℝ (valueMap data hc u) (valueMap data hc v) =
          inner ℝ (profileSourceWithin data hc D unique inside n hn Z hz u) (valueMap data hc v) := by
  intro D
  have compact : IsCompact D :=
    isCompact_twoEndTruncation_of_one_cut c b geom.initial geom.first_exterior geom.second_exterior
  have core : (c.chart.source ∪ b.chart.source)ᶜ⊆interior D :=
    geom.core.trans (interior_mono (twoEndTruncation_mono c b largeR largeT))
  have unique := uniqueMDiffOn_twoEndTruncation c b geom.disjoint R T hR hT core
  have inside : closure (interior D)⊆D := closure_minimal interior_subset compact.isClosed
  have hc := compact.of_isClosed_subset isClosed_closure inside
  letI : SecondCountableTopology M := second_countable_of_two_end_cut c b R T compact
  letI : LocallyCompactSpace (EuclideanHalfSpace 3) := (𝓡∂ 3).locallyCompactSpace
  letI : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (EuclideanHalfSpace 3) M
  refine ⟨hc,unique,inside,?_⟩
  intro n hn Z hz
  let values : C(D,ℝ) := ⟨_,continuousOn_iff_continuous_restrict.mp hz.continuousOn⟩
  obtain ⟨ext,he⟩ := values.exists_restrict_eq compact.isClosed
  have agree : EqOn ext Z D := fun x hx => DFunLike.congr_fun he ⟨x,hx⟩
  refine ⟨⟨ext,agree⟩,?_⟩
  obtain ⟨B,hB,bound⟩ := exists_profileSourceWithin_ae_bound data hc D unique inside n hn Z hz
  obtain ⟨C,hC,normBound⟩ := exists_profileSourceWithin_bound data hc D unique inside n hn Z hz
  refine ⟨B,hB,?_⟩
  intro ν τ hν hτ
  obtain ⟨u,hu⟩ := exists_monotone_principal_with_compact_source
    (viscousProfilePrincipal data hc n hn ext ext.continuous ν τ)
    (min ν τ) (Real.exp 1 + (|ν| + |τ-ν|)) (lt_min hν hτ) (by positivity)
    (viscousProfilePrincipal_strongly_monotone data hc n hn ext ext.continuous ν τ hν hτ)
    (viscousProfilePrincipal_lipschitz data hc n hn ext ext.continuous ν τ)
    (valueMap data hc) (compact_cut_value_map data (interior D) hc)
    (profileSourceWithin data hc D unique inside n hn Z hz)
    (profileSourceWithin_continuous data hc D unique inside n hn Z hz) C hC normBound
  simp only [viscousProfilePrincipal_pairing] at hu
  refine ⟨u,profile_weak_abs_value_le data hc n hn ext ext.continuous ν τ B hν.le hτ hB u
    _ (bound u) hu,?_⟩
  intro other ho v
  rw [cut_flux_congr data hc n hn other ext other.continuous ext.continuous
    (ho.trans agree.symm |>.mono inside) u]
  exact hu v

end JSPPenrose.FixedProfileJet
#print axioms JSPPenrose.ManifoldMixedGraph.IntrinsicH1.cut_flux_congr
#print axioms JSPPenrose.FixedProfileJet.prepared_two_end_first_viscous_solve
