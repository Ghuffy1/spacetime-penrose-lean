import FirstCutLogTest

/-! Evaluation of the physical nonlinear and viscous terms of the
logarithmic Dirichlet test on the actual two-ended cut. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace JSPPenrose.ManifoldMixedGraph.IntrinsicH1
open Bundle Set Filter Manifold MeasureTheory
open scoped Topology Manifold ContDiff
variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M]
local instance logFluxMeas : MeasurableSpace M := borel M
local instance logFluxBorel : BorelSpace M := ⟨rfl⟩

theorem cut_test_local_flux (data : SmoothInitialData M) {Ω : Set M} (hc : IsCompact (closure Ω))
    (u : IntrinsicH1 data Ω hc) (g : M → ℝ) (gen : ℕ → EnergyGenerator data Ω hc)
    (limit : Tendsto (fun i => (gen i : IntrinsicH1 data Ω hc)) atTop (𝓝 u))
    (agree : ∀ P : Set M, IsCompact P → P ⊆ Ω → ∀ᶠ i in atTop, ∀ q ∈ P,
      data.gradient (EnergyGenerator.toSmooth data hc (gen i)) q = data.gradient g q)
    (n : ℝ) (hn : 0 < n) (Z : M → ℝ) (hZ : Continuous Z) (w : EnergyGenerator data Ω hc) :
    let t := (EnergyGenerator.toSmooth data hc w : M → ℝ)
    profileFluxFunctional data hc n hn Z hZ u w =
      ∫ q, data.metric.inner q (data.profileFlux n hn Z g q) (data.gradient t q) ∂data.volume ∧
    dirichletForm data hc u w = ∫ q, scalarGradientPairingDensity data g t q ∂data.volume := by
  intro t
  let P := tsupport t
  have hP : IsCompact P := generator_compact_support hc (EnergyGenerator.toSmooth data hc w)
  have sub : P ⊆ Ω := (EnergyGenerator.toSmooth data hc w).property.2
  have vanish (q) (hq : q ∉ P) : data.gradient t q = 0 := by
    have germ : t =ᶠ[𝓝 q] 0 := notMem_tsupport_iff_eventuallyEq.mp hq
    rw [data.gradient_eq_of_eventuallyEq germ]
    let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
    unfold SmoothInitialData.gradient
    simp only [mvfderiv_zero,map_zero]
  have same : ∀ᶠ i in atTop,
      (profileFluxFunctional data hc n hn Z hZ (gen i) w =
        ∫ q, data.metric.inner q (data.profileFlux n hn Z g q) (data.gradient t q) ∂data.volume) ∧
      (dirichletForm data hc (gen i) w = ∫ q, scalarGradientPairingDensity data g t q ∂data.volume) := by
    filter_upwards [agree P hP sub] with i hi
    constructor
    · rw [profileFluxFunctional_coe, EnergyGenerator.profileFluxExtendedFunctional_coe]
      apply integral_congr_ae
      apply ae_of_all
      intro q
      change data.metric.inner q (data.profileFlux n hn Z (EnergyGenerator.toSmooth data hc (gen i)) q)
        (data.gradient t q) = data.metric.inner q (data.profileFlux n hn Z g q) (data.gradient t q)
      by_cases hq : q ∈ P
      · simp only [SmoothInitialData.profileFlux, SmoothInitialData.profileWeight, SmoothInitialData.profileHeight, hi q hq]
      · rw [vanish q hq, map_zero, map_zero]
    · rw [dirichletForm_coe]
      apply integral_congr_ae
      apply ae_of_all
      intro q
      change data.metric.inner q (data.gradient (EnergyGenerator.toSmooth data hc (gen i)) q) (data.gradient t q) =
        data.metric.inner q (data.gradient g q) (data.gradient t q)
      by_cases hq : q ∈ P
      · rw [hi q hq]
      · rw [vanish q hq, map_zero, map_zero]
  have fluxCont : Continuous (fun v : IntrinsicH1 data Ω hc => profileFluxFunctional data hc n hn Z hZ v w) :=
    (profileFluxFunctional_lipschitz data hc n hn Z hZ).continuous.clm_apply continuous_const
  have dirCont : Continuous (fun v : IntrinsicH1 data Ω hc => dirichletForm data hc v w) :=
    (dirichletForm data hc).continuous.clm_apply continuous_const
  exact ⟨tendsto_nhds_unique ((fluxCont.tendsto u).comp limit)
      (tendsto_const_nhds.congr' (same.mono fun _ h => h.1.symm)),
    tendsto_nhds_unique ((dirCont.tendsto u).comp limit)
      (tendsto_const_nhds.congr' (same.mono fun _ h => h.2.symm))⟩

end JSPPenrose.ManifoldMixedGraph.IntrinsicH1

namespace JSPPenrose.FixedProfileJet
open Set Filter Manifold MeasureTheory OuterAtlas ManifoldMixedGraph IntrinsicH1
open scoped Topology Manifold ContDiff
variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M]
local instance prepLogFluxMeas : MeasurableSpace M := borel M
local instance prepLogFluxBorel : BorelSpace M := ⟨rfl⟩

theorem prepared_first_log_flux (seed data : SmoothInitialData M) (c b : SmoothCoordinateChart M)
    (r₁ r₂ rate : ℝ) (geom : PreparedHeightGeometry seed c b r₁ r₂ rate)
    (R T : ℝ) (hR : 0 < R) (hT : 0 < T) (largeR : r₁ ≤ R) (largeT : r₂ ≤ T) :
    let D := twoEndTruncation c b R T
    ∃ hc : IsCompact (closure (interior D)), ∃ d : M → ℝ,
      ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ d ∧ (∀ q, q ∈ D ↔ 0 ≤ d q) ∧
      (∀ q, q ∈ frontier D ↔ d q = 0) ∧ (∀ q ∈ frontier D, mvfderiv (I := 𝓡∂ 3) d q ≠ 0) ∧
      ∀ a k : ℝ, 0 < a → 0 < k →
        let g := fun q => Real.log (1+a*d q)/k
        ∃ u : IntrinsicH1 data (interior D) hc,
          ((valueMap data hc u : M → ℝ) =ᵐ[data.volume] (interior D).indicator g) ∧
          ((gradientMagnitude data hc u : M → ℝ) =ᵐ[data.volume] (interior D).indicator
            (fun q => a/(k*(1+a*d q))*data.tangentNorm q (data.gradient d q))) ∧
          ∀ (n : ℝ) (hn : 0 < n) (Z : M → ℝ) (hZ : Continuous Z) (w : EnergyGenerator data (interior D) hc),
            let t := (EnergyGenerator.toSmooth data hc w : M → ℝ)
            profileFluxFunctional data hc n hn Z hZ u w =
              ∫ q, data.metric.inner q (data.profileFlux n hn Z g q) (data.gradient t q) ∂data.volume ∧
            dirichletForm data hc u w = ∫ q, scalarGradientPairingDensity data g t q ∂data.volume := by
  intro D
  obtain ⟨hc,d,hd,sign,edge,regular,solutions⟩ := prepared_first_log_test seed data c b r₁ r₂ rate geom R T hR hT largeR largeT
  refine ⟨hc,d,hd,sign,edge,regular,?_⟩
  intro a k ha hk g
  obtain ⟨u,value,gradient,seq,limit,localEq⟩ := solutions a k ha hk
  refine ⟨u,value,gradient,?_⟩
  have classicalGradient (q) (hq : q ∈ interior D) : data.gradient g q = (a/(k*(1+a*d q))) • data.gradient d q := by
    have nonnegative := (sign q).mp (interior_subset hq)
    have arg : 0 < 1+a*d q := by positivity
    have raw := ((((hasDerivAt_id (d q)).const_mul a).const_add 1).log arg.ne').div_const k
    simp only [id_eq,mul_one] at raw
    rw [show g = (fun z : ℝ => Real.log (1+a*z)/k) ∘ d from rfl,
      data.gradient_scalar_composition d _ ((hd q).mdifferentiableAt (by simp)) raw.differentiableAt, raw.deriv]
    congr 1
    field_simp
  apply cut_test_local_flux data hc u g seq limit
  intro P hP sub
  exact (localEq P hP sub).mono fun i hi q hq => (hi q hq).trans (classicalGradient q (sub hq)).symm

end JSPPenrose.FixedProfileJet
#print axioms JSPPenrose.ManifoldMixedGraph.IntrinsicH1.defining_positive_dirichlet_test
#print axioms JSPPenrose.FixedProfileJet.prepared_first_log_test
#print axioms JSPPenrose.ManifoldMixedGraph.IntrinsicH1.cut_test_local_flux
#print axioms JSPPenrose.FixedProfileJet.prepared_first_log_flux
