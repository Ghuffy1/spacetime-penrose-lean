import JSPPenrose.PreparedSmoothPrescriptionEnergyFamily
import JSPPenrose.CapillaryCutPrescribedLimit
import JSPPenrose.CapillaryCompactC1Approximation

/-! A zero-viscosity weak first solution for a globally C¹ prescribed second
field on a fixed two-ended cut. The energy height and slope bounds are common
to every prescription with the given value and metric gradient bounds. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

namespace JSPPenrose.ChartComparison
open Bundle Set Filter MeasureTheory Manifold FixedProfileJet OuterAtlas ManifoldMixedGraph IntrinsicH1
open scoped Topology Manifold ContDiff RealInnerProductSpace
variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
local instance c1PrescriptionMeas : MeasurableSpace M := borel M
local instance c1PrescriptionBorel : BorelSpace M := ⟨rfl⟩

theorem prepared_C1_prescription_weak_first (seed data : SmoothInitialData M) (c b : SmoothCoordinateChart M)
    (r₁ r₂ rate : ℝ) (geometry : PreparedHeightGeometry seed c b r₁ r₂ rate)
    (R T : ℝ) (hR : 0 < R) (hT : 0 < T) (largeR : r₁ ≤ R) (largeT : r₂ ≤ T) :
    let D := twoEndTruncation c b R T
    ∃ hc : IsCompact (closure (interior D)), ∃ hd : UniqueMDiffOn (𝓡∂ 3) D,
    ∃ hi : closure (interior D) ⊆ D, ∃ E : Set M, IsCompact E ∧ D ⊆ E ∧
    ∃ d : M → ℝ, ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ d ∧ (∀ x, x ∈ frontier D ↔ d x = 0) ∧
    ∀ (n τ V G : ℝ) (hn : 4 ≤ n), 0 < τ → 0 ≤ V → 0 ≤ G → ∃ A ≥ (0 : ℝ), ∃ L ≥ (0 : ℝ), ∃ K ≥ (0 : ℝ),
      ∀ (Z : M → ℝ) (hZ : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) 1 Z), (∀ x ∈ D, |Z x| ≤ V) →
      (∀ x ∈ E, data.tangentNorm x (data.gradient Z x) ≤ G) →
      ∃ u : IntrinsicH1 data (interior D) hc, (∀ᵐ x ∂data.volume, |valueMap data hc u x| ≤ A) ∧
        (∀ᵐ x ∂data.volume, gradientMagnitude data hc u x ≤ L) ∧
        (∀ᵐ x ∂data.volume.restrict (interior D), |valueMap data hc u x| ≤ K*d x) ∧
        ∀ v, profileFluxFunctional data hc n (by linarith only [hn]) Z hZ.continuous u v +
          τ * inner ℝ (valueMap data hc u) (valueMap data hc v) =
          inner ℝ (profileSourceWithin data hc D hd hi n (by linarith only [hn]) Z hZ.contMDiffOn u)
            (valueMap data hc v) := by
  classical
  intro D
  have compact : IsCompact D := isCompact_twoEndTruncation_of_one_cut c b geometry.initial
    geometry.first_exterior geometry.second_exterior
  let : SecondCountableTopology M := second_countable_of_two_end_cut c b R T compact
  let : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ 3)
  letI : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
  have core := geometry.core.trans (interior_mono (twoEndTruncation_mono c b largeR largeT))
  have hd := uniqueMDiffOn_twoEndTruncation c b geometry.disjoint R T hR hT core
  have hi : closure (interior D) ⊆ D := closure_minimal interior_subset compact.isClosed
  obtain ⟨hc,E,hE,hDE,d,hdiff,edge,solve⟩ := prepared_zero_prescription_energy_family seed data c b
    r₁ r₂ rate geometry R T hR hT largeR largeT
  refine ⟨hc,hd,hi,E,hE,hDE,d,hdiff,edge,?_⟩
  intro n τ V G hn hτ hV hG
  obtain ⟨A,hA,L,hL,K,hK,uniform⟩ := solve n τ (V+1) (G+1) hn hτ (by linarith) (by linarith)
  refine ⟨A,hA,L,hL,K,hK,?_⟩
  intro Z hZ values slopes
  let ε (j : ℕ) : ℝ := 1 / ((j : ℝ) + 1)
  have pos (j : ℕ) : 0 < ε j := by dsimp [ε]; positivity
  have small (j : ℕ) : ε j ≤ 1 := by
    dsimp only [ε]
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < (j : ℝ)+1)).2
    have := Nat.cast_nonneg (α := ℝ) j
    linarith
  have tends : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose Zj smooth close using fun j => exists_smooth_metric_C1_approximation_on_compact_set
    data E hE Z hZ (pos j)
  have values' (j : ℕ) (p : M) (hp : p ∈ D) : |Zj j p| ≤ V+1 := by
    have h := close j p (hDE hp)
    have hp' := data.tangentNorm_nonneg p (data.gradient (Zj j) p - data.gradient Z p)
    have triangle := abs_sub_abs_le_abs_sub (Zj j p) (Z p)
    linarith only [h,hp',triangle,values p hp,small j]
  have slopes' (j : ℕ) (p : M) (hp : p ∈ E) : data.tangentNorm p (data.gradient (Zj j) p) ≤ G+1 := by
    have h := close j p hp
    have g := slopes p hp
    rw [data.tangentNorm_eq_bundle_norm] at h g ⊢
    have triangle := norm_sub_norm_le (data.gradient (Zj j) p) (data.gradient Z p)
    linarith only [h,g,triangle,small j,abs_nonneg (Zj j p-Z p)]
  choose u height slope boundary equation using fun j => uniform (Zj j) (smooth j) (values' j) (slopes' j)
  have within {f : M → ℝ} (hf : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) 1 f) {p : M} (hp : p ∈ D) :=
    data.gradientWithin_eq_gradient_of_uniqueMDiffAt (hd p hp) (hf.contMDiffAt.mdifferentiableAt one_ne_zero)
  obtain ⟨φ,_,limit,hlimit,hheight,hslope,hequation⟩ := exists_strong_cut_profile_prescribed_limit data hc
    (compact_cut_value_map data _ hc) n hn D hd hi Z hZ.continuous hZ.contMDiffOn Zj smooth
    (G+1) (by linarith)
    (fun p hp => by rw [within hZ (hi hp)]; linarith only [slopes p (hDE (hi hp))])
    (fun j p hp => by rw [within ((smooth j).of_le (by simp)) (hi hp)]; exact slopes' j p (hDE (hi hp)))
    ε (fun j => (pos j).le) tends
    (fun j p hp => by
      rw [within ((smooth j).of_le (by simp)) (hi hp),within hZ (hi hp)]
      exact close j p (hDE (hi hp)))
    τ hτ A L hA hL u height slope equation
  have valuesLimit : Tendsto (fun j => valueMap data hc (u (φ j))) atTop (𝓝 (valueMap data hc limit)) :=
    (valueMap data hc).continuous.continuousAt.tendsto.comp hlimit
  obtain ⟨ψ,_,ae⟩ := (tendstoInMeasure_of_tendsto_Lp valuesLimit).exists_seq_tendsto_ae
  refine ⟨limit,hheight,hslope,?_,hequation⟩
  filter_upwards [ae_restrict_of_ae ae,ae_all_iff.mpr (fun j => boundary (φ (ψ j)))] with x conv estimates
  exact le_of_tendsto conv.abs (Eventually.of_forall estimates)

end JSPPenrose.ChartComparison
