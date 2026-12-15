import JSPPenrose.IntrinsicCapillaryC1
import FirstLogWeakBound

/-! A positive-viscosity solution of the actual first capillary equation on
the prepared cut. Its interior differentiability, boundary trace, and growth
at the two physical faces all follow from the weak equation. -/

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.FixedProfileJet

noncomputable section

open Set Filter MeasureTheory Manifold OuterAtlas ManifoldMixedGraph IntrinsicH1
open scoped Topology ContDiff Manifold RealInnerProductSpace

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
local instance : MeasurableSpace M := borel M
local instance : BorelSpace M := ⟨rfl⟩

theorem prepared_weak_capillary_C1_solution
    (seed data : SmoothInitialData M) (c b : SmoothCoordinateChart M)
    (r₁ r₂ rate : ℝ) (geometry : PreparedHeightGeometry seed c b r₁ r₂ rate)
    (R T : ℝ) (hR : 0 < R) (hT : 0 < T) (largeR : r₁ ≤ R) (largeT : r₂ ≤ T) :
    let D := twoEndTruncation c b R T
    ∃ hc : IsCompact (closure (interior D)), ∃ unique : UniqueMDiffOn (𝓡∂ 3) D,
    ∃ inside : closure (interior D) ⊆ D, ∃ d : M → ℝ,
    ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ d ∧ (∀ x, x ∈ D ↔ 0 ≤ d x) ∧
    (∀ x, x ∈ frontier D ↔ d x = 0) ∧
    ∀ (Z : M → ℝ) (hZ : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) 1 Z) (n τ : ℝ) (hn : 4 ≤ n), 0 < τ →
      ∃ a > (0 : ℝ), ∃ k > (0 : ℝ), ∀ ν > (0 : ℝ),
      ∃ u : IntrinsicH1 data (interior D) hc, ∃ F : M → ℝ,
        (∀ v : IntrinsicH1 data (interior D) hc,
          profileFluxFunctional data hc n (by linarith only [hn]) Z hZ.continuous u v +
            ν * dirichletForm data hc u v + τ * inner ℝ (valueMap data hc u) (valueMap data hc v) =
              inner ℝ (profileSourceWithin data hc D unique inside n (by linarith only [hn])
                Z hZ.contMDiffOn u) (valueMap data hc v)) ∧
        F =ᵐ[data.volume.restrict (interior D)] valueMap data hc u ∧
        Continuous F ∧ ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) 1 F (interior D) ∧
        (∀ x ∉ interior D, F x = 0) ∧
        ∀ x ∈ interior D, |F x| ≤ Real.log (1 + a*d x)/k ∧ |F x| ≤ (a/k)*d x := by
  classical
  intro D
  have compact : IsCompact D :=
    isCompact_twoEndTruncation_of_one_cut c b geometry.initial geometry.first_exterior geometry.second_exterior
  letI : SecondCountableTopology M := second_countable_of_two_end_cut c b R T compact
  letI : Measure.IsOpenPosMeasure data.volume := data.volume_isOpenPosMeasure
  obtain ⟨hc,unique,inside,d,hd,sign,face,solve⟩ := prepared_first_weak_boundary_growth seed data
    c b r₁ r₂ rate geometry R T hR hT largeR largeT
  refine ⟨hc,unique,inside,d,hd,sign,face,?_⟩
  intro Z hZ n τ hn hτ
  obtain ⟨a,ha,k,hk,weakSolutions⟩ := solve Z hZ.contMDiffOn n τ hn hτ
  refine ⟨a,ha,k,hk,?_⟩
  intro ν hν
  obtain ⟨u,bound,allEquations⟩ := weakSolutions ν hν
  let z : C(M,ℝ) := ⟨Z,hZ.continuous⟩
  have weak := allEquations z (fun _ _ => rfl)
  obtain ⟨G,hG,heG⟩ := capillary_weak_solution_has_interior_C1 data (interior D) D
    isOpen_interior hc unique inside (fun p _ => geometry.interior p) n ν τ
    (by linarith only [hn]) hν hτ Z hZ u weak
  let F := (interior D).indicator G
  have equalOn : EqOn F G (interior D) := fun _ hp => indicator_of_mem hp G
  have outside (p : M) (hp : p ∉ interior D) : F p = 0 := indicator_of_notMem hp G
  have hF : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) 1 F (interior D) := hG.congr equalOn
  have sameAE : F =ᵐ[data.volume.restrict (interior D)] G :=
    (ae_restrict_mem isOpen_interior.measurableSet).mono fun _ hp => equalOn hp
  have hrep := Filter.EventuallyEq.trans sameAE heG
  have hlin : Continuous (fun p => (a/k)*d p) := continuous_const.mul hd.continuous
  have hlog : ContinuousOn (fun p => Real.log (1 + a*d p)/k) (interior D) := by
    apply ContinuousOn.div_const
    apply ContinuousOn.log (continuousOn_const.add (continuousOn_const.mul hd.continuous.continuousOn))
    intro p hp
    have nonnegative := (sign p).mp (interior_subset hp)
    change 1 + a*d p ≠ 0
    exact (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg ha.le nonnegative)).ne'
  have controls (p : M) (hp : p ∈ interior D) :
      |F p| ≤ Real.log (1+a*d p)/k ∧ |F p| ≤ (a/k)*d p := by
    have pointwise (H : M → ℝ) (hH : ContinuousOn H (interior D))
        (ae : ∀ᵐ x ∂data.volume.restrict (interior D), |F x| ≤ H x) : |F p| ≤ H p := by
      have mins : (fun x => min |F x| (H x)) =ᵐ[data.volume.restrict (interior D)] fun x => |F x| :=
        ae.mono fun _ h => min_eq_left h
      exact min_eq_left_iff.mp (Measure.eqOn_open_of_ae_eq mins isOpen_interior
        (continuous_min.comp_continuousOn (hF.continuousOn.abs.prodMk hH)) hF.continuousOn.abs hp)
    have both : ∀ᵐ x ∂data.volume.restrict (interior D),
        |F x| ≤ Real.log (1+a*d x)/k ∧ |F x| ≤ (a/k)*d x := by
      filter_upwards [hrep, ae_restrict_of_ae bound, ae_restrict_mem isOpen_interior.measurableSet]
        with x he hb hi
      rw [he]
      exact hb hi
    exact ⟨pointwise _ hlog (both.mono fun _ h => h.1), pointwise _ hlin.continuousOn (both.mono fun _ h => h.2)⟩
  have continuousF : Continuous F := by
    apply continuous_iff_continuousAt.mpr
    intro p
    by_cases hp : p ∈ interior D
    · exact (hF.continuousOn p hp).continuousAt (isOpen_interior.mem_nhds hp)
    by_cases hcD : p ∈ D
    · have hd0 := (face p).mp ⟨subset_closure hcD,hp⟩
      change Tendsto F (𝓝 p) (𝓝 (F p))
      rw [outside p hp]
      have ha' : 0 ≤ a/k := div_nonneg ha.le hk.le
      have normControl (x : M) : ‖F x‖ ≤ (a/k)*|d x| := by
        by_cases hx : x ∈ interior D
        · exact (controls x hx).2.trans (mul_le_mul_of_nonneg_left (le_abs_self _) ha')
        · rw [outside x hx, norm_zero]
          exact mul_nonneg ha' (abs_nonneg _)
      apply squeeze_zero_norm normControl
      have ht : Tendsto (fun x => (a/k)*|d x|) (𝓝 p) (𝓝 ((a/k)*|d p|)) :=
        (show Continuous (fun x => (a/k)*|d x|) from continuous_const.mul hd.continuous.abs).continuousAt
      simpa only [hd0,abs_zero,mul_zero] using ht
    · apply (show ContinuousAt (fun _ : M => (0 : ℝ)) p from continuousAt_const).congr_of_eventuallyEq
      filter_upwards [compact.isClosed.isOpen_compl.mem_nhds hcD] with x hx using
        outside x (fun hi => hx (interior_subset hi))
  exact ⟨u,F,weak,hrep,continuousF,hF,outside,controls⟩

end

end JSPPenrose.FixedProfileJet
