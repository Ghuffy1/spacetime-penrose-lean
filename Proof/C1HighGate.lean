import CompactCutTest

/-! The original variational equation tested with the high-value cutoff
of its actual C¹ representative on the prepared two-ended cut. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace JSPPenrose.FixedProfileJet
open Set MeasureTheory Filter Manifold ManifoldMixedGraph OuterAtlas
open scoped Topology ContDiff Manifold
variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]
local instance gateMeas : MeasurableSpace M := borel M
local instance gateBorel : BorelSpace M := ⟨rfl⟩

theorem two_end_C1_high_cutoff (c b : SmoothCoordinateChart M) (compact : ∀ R T : ℝ, IsCompact (twoEndTruncation c b R T))
    (data : SmoothInitialData M) (p : OriginalProfileInput M) (R T B : ℝ) (hB : 0<B)
    (hint : ∀ q : M, (𝓡∂ 3).IsInteriorPoint q) (hρ : Continuous p.sourceWeight) (h₀ : Continuous p.penaltyZero)
    (h₁ : Continuous p.penaltyOne) (hp : Continuous p.penalty) :
    let D := twoEndTruncation c b R T
    RegularVariationalCut data p D →
    let β := fun q => Real.smoothTransition (p.prescribed q-B)
    let work := physicalTestWork data p β
    IntegrableOn work (interior D) data.volume ∧ (∫ q in interior D, work q ∂data.volume)=0 := by
  intro D sol β work
  let : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ 3)
  let : SecondCountableTopology M := two_end_second_countable c b compact
  let V := cutValueTest D p.prescribed B
  obtain ⟨vk,supp,vc⟩ := global_value_cutoff (compact R T) p.prescribed B hB sol.second_regular.continuousOn
    (fun q hq => (sol.zero q hq).2) (sol.second_regular.mono interior_subset)
  obtain ⟨intg,eqn⟩ := physical_C1_compact_test data p sol hint hρ h₀ h₁ hp V vc vk supp
  have equal (q : M) (hq : q∈interior D) : physicalTestWork data p V q=work q := by
    have germ : V=ᶠ[𝓝 q] β := by
      filter_upwards [isOpen_interior.mem_nhds hq] with y hy using indicator_of_mem (interior_subset hy) _
    simp only [work,physicalTestWork,physicalFluxPair,data.gradient_eq_of_eventuallyEq germ,germ.self_of_nhds]
  refine ⟨intg.integrableOn.congr ((ae_restrict_mem isOpen_interior.measurableSet).mono equal),?_⟩
  rw [←setIntegral_congr_fun isOpen_interior.measurableSet equal]
  exact (setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun q hq => physical_test_work_off data p V (fun h => hq (supp h)))).trans eqn

end JSPPenrose.FixedProfileJet
#print axioms JSPPenrose.FixedProfileJet.two_end_C1_high_cutoff
