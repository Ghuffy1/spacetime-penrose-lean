import JSPPenrose.PreparedCapillaryVanishingViscosity
import JSPPenrose.IntrinsicProfileZeroC2
import JSPPenrose.PreparedCutPointwiseGradient

/-! A classical interior solution of the zero-viscosity first equation on the two-ended cut. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace JSPPenrose.ChartComparison
open Filter MeasureTheory Set Manifold FixedProfileJet OuterAtlas ManifoldMixedGraph IntrinsicH1
open scoped Manifold ContDiff Topology RealInnerProductSpace

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
local instance classicalZeroMeasurableSpace : MeasurableSpace M := borel M
local instance classicalZeroBorelSpace : BorelSpace M := ⟨rfl⟩

theorem prepared_zero_viscosity_classical_first (seed data : SmoothInitialData M)
    (c b : SmoothCoordinateChart M) (r₁ r₂ rate : ℝ)
    (geometry : PreparedHeightGeometry seed c b r₁ r₂ rate)
    (R T : ℝ) (hR : 0 < R) (hT : 0 < T) (largeR : r₁ ≤ R) (largeT : r₂ ≤ T) :
    let D := twoEndTruncation c b R T
    ∃ hc : IsCompact (closure (interior D)),
    ∀ (Z : M → ℝ) (hZ : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ Z) (n τ : ℝ) (hn : 4 ≤ n), 0 < τ →
    ∃ G ≥ (0 : ℝ), ∃ u : IntrinsicH1 data (interior D) hc, ∃ F : M → ℝ,
      (∀ v, profileFluxFunctional data hc n (by linarith only [hn]) Z hZ.continuous u v +
        τ * inner ℝ (valueMap data hc u) (valueMap data hc v) =
          inner ℝ (profileSource data hc n (by linarith only [hn]) Z hZ u) (valueMap data hc v)) ∧
      F =ᵐ[data.volume.restrict (interior D)] valueMap data hc u ∧ Continuous F ∧
      ContMDiffOn (𝓡∂ 3) 𝓘(ℝ,ℝ) 2 F (interior D) ∧ ClassicalCapillaryFirstOn data D Z F n 0 τ ∧
      (∀ p ∉ interior D, F p = 0) ∧ ∀ p ∈ interior D, data.tangentNorm p (data.gradient F p) ≤ G := by
  classical
  intro D
  have compact : IsCompact D := isCompact_twoEndTruncation_of_one_cut c b geometry.initial
    geometry.first_exterior geometry.second_exterior
  let : SecondCountableTopology M := second_countable_of_two_end_cut c b R T compact
  let : Measure.IsOpenPosMeasure data.volume := data.volume_isOpenPosMeasure
  obtain ⟨hc,sol⟩ := prepared_first_zero_viscosity_solution seed data c b r₁ r₂ rate geometry R T
    hR hT largeR largeT
  obtain ⟨_,unique,inside,d,hd,_,edge,collar⟩ := prepared_first_weak_boundary_estimate seed data c b
    r₁ r₂ rate geometry R T hR hT largeR largeT
  refine ⟨hc,?_⟩
  intro Z hZ n τ hn hτ
  have npos : 0 < n := by linarith only [hn]
  have one : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) 1 Z := hZ.of_le (by simp)
  obtain ⟨A,hA,G,hG,lim⟩ := sol Z hZ n τ hn hτ
  let ν := fun j : ℕ => 1 / ((j : ℝ) + 1)
  have hν (j : ℕ) : 0 < ν j := by dsimp [ν]; positivity
  obtain ⟨w,weak,φ,hφ,u,hu,values,slopes,zero⟩ :=
    lim ν hν (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  obtain ⟨a,ha,k,hk,range⟩ := collar Z one.contMDiffOn n τ hn hτ
  let z : C(M,ℝ) := ⟨Z,hZ.continuous⟩
  have control (j : ℕ) := range (ν j) (hν j) (w j) z (fun _ _ => rfl) (fun v => by
    rw [profileSourceWithin_eq_profileSource data hc D unique inside n npos Z one.contMDiffOn hZ]
    exact weak j v)
  have valueLimit : Tendsto (fun j => valueMap data hc (w (φ j))) atTop (𝓝 (valueMap data hc u)) :=
    (valueMap data hc).continuous.continuousAt.tendsto.comp hu
  obtain ⟨θ,_,ae⟩ := (tendstoInMeasure_of_tendsto_Lp valueLimit).exists_seq_tendsto_ae
  have growth : ∀ᵐ x ∂data.volume, x ∈ interior D → |valueMap data hc u x| ≤ (a/k)*d x := by
    filter_upwards [ae,ae_all_iff.mpr (fun j => control (φ (θ j)))] with x limPoint bounded
    intro hi
    exact le_of_tendsto limPoint.abs (Eventually.of_forall fun j => (bounded j hi).2)
  have localC2 (p : M) (hp : p ∈ interior D) :=
    exists_interior_zero_profile_C2_representative data isOpen_interior hc p hp (geometry.interior p)
      n npos Z hZ τ G hG u A hA values slopes zero
  obtain ⟨f,_,rep,glue⟩ :=
    ContinuousRepresentativeGluing.exists_continuous_representative_of_open_local_representatives
      (interior D) (valueMap data hc u) (fun p hp => by
        obtain ⟨U,hU,hm,hsub,B,_,hB,he⟩ := localC2 p hp
        exact ⟨U,hU,hm,hsub,B,hB,he⟩)
  have reg : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ,ℝ) 2 f (interior D) := by
    intro p hp
    obtain ⟨U,hU,hm,hsub,B,hB,contB,he⟩ := localC2 p hp
    have same := glue U hU hsub B contB he
    exact (((hB p hm).contMDiffAt (hU.mem_nhds hm)).congr_of_eventuallyEq
      (Filter.mem_of_superset (hU.mem_nhds hm) same)).contMDiffWithinAt
  let F := (interior D).indicator f
  have eqOn : EqOn F f (interior D) := fun _ hp => indicator_of_mem hp f
  have off (p : M) (hp : p ∉ interior D) : F p = 0 := indicator_of_notMem hp f
  have hF := reg.congr eqOn
  have sameAE : F =ᵐ[data.volume.restrict (interior D)] f :=
    (ae_restrict_mem isOpen_interior.measurableSet).mono fun _ hp => eqOn hp
  have hrep := Filter.EventuallyEq.trans sameAE rep
  have linearBound (p : M) (hp : p ∈ interior D) : |F p| ≤ (a/k)*d p := by
    have mins : (fun x => min |F x| ((a/k)*d x)) =ᵐ[data.volume.restrict (interior D)] fun x => |F x| := by
      filter_upwards [hrep,ae_restrict_of_ae growth,ae_restrict_mem isOpen_interior.measurableSet]
        with x he hg hi
      exact min_eq_left (he ▸ hg hi)
    have rhs : Continuous (fun p => (a/k)*d p) := continuous_const.mul hd.continuous
    exact min_eq_left_iff.mp (Measure.eqOn_open_of_ae_eq mins isOpen_interior
      (continuous_min.comp_continuousOn (hF.continuousOn.abs.prodMk rhs.continuousOn)) hF.continuousOn.abs hp)
  have continuity : Continuous F := by
    apply continuous_iff_continuousAt.mpr
    intro p
    by_cases hp : p ∈ interior D
    · exact (hF.continuousOn p hp).continuousAt (isOpen_interior.mem_nhds hp)
    by_cases hpD : p ∈ D
    · have vanish := (edge p).mp ⟨subset_closure hpD,hp⟩
      change Tendsto F (𝓝 p) (𝓝 (F p))
      rw [off p hp]
      have nonneg := div_nonneg ha.le hk.le
      have pointBound (x : M) : ‖F x‖ ≤ (a/k)*|d x| := by
        by_cases hx : x ∈ interior D
        · exact (linearBound x hx).trans (mul_le_mul_of_nonneg_left (le_abs_self _) nonneg)
        · rw [off x hx,norm_zero]
          exact mul_nonneg nonneg (abs_nonneg _)
      apply squeeze_zero_norm pointBound
      have tends : Tendsto (fun x => (a/k)*|d x|) (𝓝 p) (𝓝 ((a/k)*|d p|)) :=
        (show Continuous (fun x => (a/k)*|d x|) from continuous_const.mul hd.continuous.abs).continuousAt
      simpa only [vanish,abs_zero,mul_zero] using tends
    · apply (show ContinuousAt (fun _ : M => (0 : ℝ)) p from continuousAt_const).congr_of_eventuallyEq
      filter_upwards [compact.isClosed.isOpen_compl.mem_nhds hpD] with x hx using
        off x (fun hi => hx (interior_subset hi))
  have physical := pointwise_cut_gradient_of_ae_bound data isOpen_interior hc u F
    (hF.of_le (by norm_num)) hrep (fun p _ => geometry.interior p) G slopes
  have classicalEq := classical_capillary_of_weak_C2 data D hc unique inside (fun p _ => geometry.interior p)
    n npos Z hZ 0 τ u (fun v => by
      rw [profileSourceWithin_eq_profileSource data hc D unique inside n npos Z one.contMDiffOn hZ]
      simpa only [zero_mul,add_zero] using zero v) F hF hrep
  exact ⟨G,hG,u,F,zero,hrep,continuity,hF,classicalEq,off,physical⟩

end JSPPenrose.ChartComparison
