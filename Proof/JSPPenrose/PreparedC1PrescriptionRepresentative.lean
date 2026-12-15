import JSPPenrose.PreparedC1PrescriptionWeakFirst
import JSPPenrose.ProfileC1PrescribedContinuousRegularity

/-! A continuous first field with zero boundary values for an ambient C¹
prescription. Its interior physical gradient has one bound for the family,
and its first derivatives in local coordinates are Hölder continuous. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

namespace JSPPenrose.ChartComparison
open Set Filter MeasureTheory Manifold Metric FixedProfileJet OuterAtlas ManifoldMixedGraph IntrinsicH1
open EllipticPdes.Sobolev
open scoped Topology Manifold ContDiff RealInnerProductSpace
variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
local instance firstC1Meas : MeasurableSpace M := borel M
local instance firstC1Borel : BorelSpace M := ⟨rfl⟩

theorem prepared_C1_prescription_continuous_first (seed data : SmoothInitialData M) (c b : SmoothCoordinateChart M)
    (r₁ r₂ rate : ℝ) (geometry : PreparedHeightGeometry seed c b r₁ r₂ rate)
    (R T : ℝ) (hR : 0 < R) (hT : 0 < T) (largeR : r₁ ≤ R) (largeT : r₂ ≤ T) :
    let D := twoEndTruncation c b R T
    ∃ hc : IsCompact (closure (interior D)), ∃ hd : UniqueMDiffOn (𝓡∂ 3) D,
    ∃ hi : closure (interior D) ⊆ D, ∃ E : Set M, IsCompact E ∧ D ⊆ E ∧
    ∀ (n τ V G : ℝ) (hn : 4 ≤ n), 0 < τ → 0 ≤ V → 0 ≤ G → ∃ L ≥ (0 : ℝ),
      ∀ (Z : M → ℝ) (hZ : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) 1 Z), (∀ x ∈ D, |Z x| ≤ V) →
      (∀ x ∈ E, data.tangentNorm x (data.gradient Z x) ≤ G) →
      ∃ u : IntrinsicH1 data (interior D) hc, ∃ F : M → ℝ, Continuous F ∧
        (∀ x ∉ interior D, F x = 0) ∧ F =ᵐ[data.volume.restrict (interior D)] valueMap data hc u ∧
        ContMDiffOn (𝓡∂ 3) 𝓘(ℝ,ℝ) 1 F (interior D) ∧
        (∀ x ∈ interior D, data.tangentNorm x (data.gradient F x) ≤ L) ∧
        (∀ v, profileFluxFunctional data hc n (by linarith only [hn]) Z hZ.continuous u v +
          τ * inner ℝ (valueMap data hc u) (valueMap data hc v) =
          inner ℝ (profileSourceWithin data hc D hd hi n (by linarith only [hn]) Z hZ.contMDiffOn u)
            (valueMap data hc v)) ∧
        ∀ center ∈ interior D, ∃ U : Set M, IsOpen U ∧ center ∈ U ∧ U ⊆ interior D ∧
          ∃ chart : SmoothCoordinateChart M, ∃ r > (0 : ℝ), ∃ scalar : SpatialPoint → ℝ,
            center ∈ chart.chart.source ∧ ball (chart.chart center) r ⊆ chart.chart.target ∧
            U = chart.representativeNeighborhood (ball (chart.chart center) r) ∧
            EqOn F (scalar ∘ chart.chart) U ∧ ContDiffOn ℝ 1 scalar (ball (chart.chart center) r) ∧
            ∀ direction, ∃ α : ℝ, 0 < α ∧ ∃ C ≥ (0 : ℝ),
              ∀ x ∈ ball (chart.chart center) r, ∀ y ∈ ball (chart.chart center) r,
                |partialD direction scalar y - partialD direction scalar x| ≤ C * dist y x ^ α := by
  classical
  intro D
  have compact : IsCompact D := isCompact_twoEndTruncation_of_one_cut c b geometry.initial
    geometry.first_exterior geometry.second_exterior
  let : SecondCountableTopology M := second_countable_of_two_end_cut c b R T compact
  let : Measure.IsOpenPosMeasure data.volume := data.volume_isOpenPosMeasure
  obtain ⟨hc,hd,hi,E,hE,hDE,d,hdiff,edge,solve⟩ := prepared_C1_prescription_weak_first seed data c b
    r₁ r₂ rate geometry R T hR hT largeR largeT
  refine ⟨hc,hd,hi,E,hE,hDE,?_⟩
  intro n τ V G hn hτ hV hG
  have npos : 0 < n := by linarith only [hn]
  obtain ⟨A,hA,L,hL,K,hK,uniform⟩ := solve n τ V G hn hτ hV hG
  refine ⟨L,hL,?_⟩
  intro Z hZ values gradients
  obtain ⟨u,height,slope,boundary,eq⟩ := uniform Z hZ values gradients
  have localReg (p : M) (hp : p ∈ interior D) := exists_interior_C1_prescribed_profile_representative
    data isOpen_interior hc D hd hi (Subset.rfl) p hp (geometry.interior p) n npos
    Z hZ τ L hL u A hA height slope eq
  obtain ⟨f,cont,rep,_⟩ := ContinuousRepresentativeGluing.exists_continuous_representative_of_open_local_representatives
    (interior D) (valueMap data hc u) (fun p hp => by
      obtain ⟨U,hU,hm,hs,B,_,hB,he,_⟩ := localReg p hp
      exact ⟨U,hU,hm,hs,B,hB,he⟩)
  let F := (interior D).indicator f
  have eqOn : EqOn F f (interior D) := fun _ hp => indicator_of_mem hp f
  have off (x : M) (hx : x ∉ interior D) : F x = 0 := indicator_of_notMem hx f
  have continuousOn : ContinuousOn F (interior D) := cont.congr eqOn
  have sameAE : F =ᵐ[data.volume.restrict (interior D)] f :=
    (ae_restrict_mem isOpen_interior.measurableSet).mono fun _ hp => eqOn hp
  have represents := sameAE.trans rep
  obtain ⟨reg,holder⟩ := continuous_C1_prescribed_profile_representative_regular data isOpen_interior hc
    D hd hi (Subset.rfl) (fun p _ => geometry.interior p) n npos Z hZ τ L hL u A hA height slope eq F continuousOn represents
  have linearBound (p : M) (hp : p ∈ interior D) : |F p| ≤ K*d p := by
    have mins : (fun x => min |F x| (K*d x)) =ᵐ[data.volume.restrict (interior D)] fun x => |F x| := by
      filter_upwards [represents,boundary] with x he hg
      exact min_eq_left (he ▸ hg)
    have rhs : Continuous (fun x => K*d x) := continuous_const.mul hdiff.continuous
    exact min_eq_left_iff.mp (Measure.eqOn_open_of_ae_eq mins isOpen_interior
      (continuous_min.comp_continuousOn (continuousOn.abs.prodMk rhs.continuousOn)) continuousOn.abs hp)
  have contF : Continuous F := by
    apply continuous_iff_continuousAt.mpr
    intro p
    by_cases hp : p ∈ interior D
    · exact (continuousOn p hp).continuousAt (isOpen_interior.mem_nhds hp)
    by_cases hpD : p ∈ D
    · have vanish := (edge p).mp ⟨subset_closure hpD,hp⟩
      change Tendsto F (𝓝 p) (𝓝 (F p))
      rw [off p hp]
      have pointBound (x : M) : ‖F x‖ ≤ K*|d x| := by
        by_cases hx : x ∈ interior D
        · exact (linearBound x hx).trans (mul_le_mul_of_nonneg_left (le_abs_self _) hK)
        · rw [off x hx,norm_zero]
          exact mul_nonneg hK (abs_nonneg _)
      apply squeeze_zero_norm pointBound
      have tends : Tendsto (fun x => K*|d x|) (𝓝 p) (𝓝 (K*|d p|)) :=
        (show Continuous (fun x => K*|d x|) from continuous_const.mul hdiff.continuous.abs).continuousAt
      simpa only [vanish,abs_zero,mul_zero] using tends
    · apply (show ContinuousAt (fun _ : M => (0 : ℝ)) p from continuousAt_const).congr_of_eventuallyEq
      filter_upwards [compact.isClosed.isOpen_compl.mem_nhds hpD] with x hx using
        off x (fun hi => hx (interior_subset hi))
  exact ⟨u,F,contF,off,represents,reg,pointwise_cut_gradient_of_ae_bound data isOpen_interior hc u F
    reg represents (fun p _ => geometry.interior p) L slope,eq,holder⟩

end JSPPenrose.ChartComparison
