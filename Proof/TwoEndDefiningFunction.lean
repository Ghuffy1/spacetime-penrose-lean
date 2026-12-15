import TwoEndClosedHeight
import ClosedCutGeometry
import TwoEndTerminalEnergy
import JSPPenrose.ArtificialSphereRadialDerivative
import JSPPenrose.GlobalSignedDefiningFunction

/-! A smooth, nondegenerate defining function for the entire boundary of the
two-ended cut, constructed from the two radial coordinates. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace JSPPenrose.FixedProfileJet
open Set Manifold Filter Metric OuterAtlas ManifoldMixedGraph ArtificialSphereCoordinates
open scoped ContDiff Manifold Topology
variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M]

private theorem radial_cut_chart (a b : SmoothCoordinateChart M) (R T : ℝ) (hR : 0<R)
    (disj : Disjoint a.chart.source b.chart.source) {D : Set M} (cut : twoEndTruncation a b R T=D)
    (closed : IsClosed D) {p : M} (hp : p∈a.chart.source) :
    let d := radialDefect R ∘ a.chart
    ContMDiffAt (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ d p ∧ (p∈D ↔ 0≤d p) ∧
      (p∈frontier D ↔ d p=0) ∧ (p∈frontier D → mvfderiv (I := 𝓡∂ 3) d p ≠ 0) := by
  intro d
  have onEnd (q : M) (hq : q∈a.chart.source) : q∈D ↔ ‖a.chart q‖≤R := by
    rw [←cut]
    have other := Set.disjoint_left.mp disj hq
    change ¬((q∈a.chart.source ∧ R<‖a.chart q‖) ∨ (q∈b.chart.source ∧ T<‖b.chart q‖)) ↔ _
    simp [hq,other]
  have image : a.chart.IsImage D (closedBall (0:SpatialPoint) R) :=
    fun q hq => by simpa only [mem_closedBall,dist_zero_right] using (onEnd q hq).symm
  have interiorOn := image.interior
  rw [interior_closedBall (0:SpatialPoint) hR.ne'] at interiorOn
  have inner : p∈interior D ↔ ‖a.chart p‖<R := by
    simpa only [mem_ball,dist_zero_right] using (interiorOn hp).symm
  have edge : p∈frontier D ↔ ‖a.chart p‖=R := by
    rw [frontier,closed.closure_eq,Set.mem_sdiff,onEnd p hp,inner,not_lt,le_antisymm_iff]
  have pos : 0<d p ↔ ‖a.chart p‖<R := radialDefect_positive_iff hR _
  have zero : d p=0 ↔ ‖a.chart p‖=R := radialDefect_zero_iff hR _
  have smooth : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ d p :=
    (radialDefect_contDiff R).contDiffAt.comp_contMDiffAt
      ((a.chart_smooth p hp).contMDiffAt (a.chart.open_source.mem_nhds hp))
  refine ⟨smooth,?_,edge.trans zero.symm,?_⟩
  · rw [onEnd p hp]
    constructor
    · intro h
      rcases h.lt_or_eq with hi | he
      · exact (pos.mpr hi).le
      · exact (zero.mpr he).ge
    · intro h
      rcases h.lt_or_eq with hi | he
      · exact (pos.mp hi).le
      · exact (zero.mp he.symm).le
  · intro boundary vanish
    obtain ⟨v,hv⟩ := a.chart_differentiable.mfderiv_surjective hp (-a.chart p)
    have chain := mvfderiv_comp_apply p
      (radialDefect_hasFDerivAt R (a.chart p)).differentiableAt.mdifferentiableAt
      (a.chart_differentiable.mdifferentiableAt hp) v
    change mvfderiv (I := 𝓡∂ 3) d p v = _ at chain
    rw [vanish,zero_apply,mvfderiv_eq_fderiv,hv] at chain
    change 0 = fderiv ℝ (radialDefect R) (a.chart p) (-a.chart p) at chain
    rw [radialDefect_derivative_radial R hR _ (edge.mp boundary)] at chain
    exact hR.ne' chain.symm

/-- One function is positive in the interior and vanishes with nonzero
differential at every point of either artificial sphere. -/
theorem two_end_defining_function (c b : SmoothCoordinateChart M) (R T : ℝ) (hR : 0<R) (hT : 0<T)
    (disj : Disjoint c.chart.source b.chart.source) :
    let D := twoEndTruncation c b R T
    IsCompact D → (c.chart.source ∪ b.chart.source)ᶜ⊆interior D →
    ∃ d : M → ℝ, ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ d ∧
      (∀ p, p∈D ↔ 0≤d p) ∧ (∀ p, p∈frontier D ↔ d p=0) ∧
      (∀ p∈interior D, 0<d p) ∧ ∀ p∈frontier D, mvfderiv (I := 𝓡∂ 3) d p≠0 := by
  classical
  intro D compact core
  letI : SecondCountableTopology M := second_countable_of_two_end_cut c b R T compact
  letI : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ 3)
  let Z : M → ℝ := fun p =>
    if p∈c.chart.source then -radialDefect R (c.chart p) else -radialDefect T (b.chart p)
  let U := c.chart.source ∪ b.chart.source
  have opened : IsOpen U := c.chart.open_source.union b.chart.open_source
  have boundary : frontier D⊆U := fun p hp => by
    by_contra absent
    exact hp.2 (core absent)
  have fromChart (a other : SmoothCoordinateChart M) (r t : ℝ) (hr : 0<r)
      (dis : Disjoint a.chart.source other.chart.source) (eqn : twoEndTruncation a other r t=D)
      (p : M) (hp : p∈a.chart.source)
      (germ : Z =ᶠ[𝓝 p] -(radialDefect r ∘ a.chart)) :
      ContMDiffAt (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ Z p ∧ (p∈D ↔ Z p≤0) ∧
      (p∈frontier D ↔ Z p=0) ∧ (p∈frontier D → mvfderiv (I := 𝓡∂ 3) Z p≠0) := by
    obtain ⟨smooth,sign,zero,regular⟩ := radial_cut_chart a other r t hr dis eqn compact.isClosed hp
    have atP : Z p = -(radialDefect r (a.chart p)) := germ.eq_of_nhds
    refine ⟨smooth.neg.congr_of_eventuallyEq germ,?_,?_,?_⟩
    · simpa only [atP,neg_nonpos,Function.comp_apply] using sign
    · simpa only [atP,neg_eq_zero,Function.comp_apply] using zero
    · intro edge
      rw [mvfderiv_eq_of_eventuallyEq germ,mvfderiv_neg,neg_ne_zero]
      exact regular edge
  have localData (p : M) (hp : p∈U) :
      ContMDiffAt (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ Z p ∧ (p∈D ↔ Z p≤0) ∧
      (p∈frontier D ↔ Z p=0) ∧ (p∈frontier D → mvfderiv (I := 𝓡∂ 3) Z p≠0) := by
    rcases hp with h | h
    · apply fromChart c b R T hR disj rfl p h
      filter_upwards [c.chart.open_source.mem_nhds h] with q hq
      exact if_pos hq
    · apply fromChart b c T R hT disj.symm (twoEndTruncation_comm b c T R) p h
      filter_upwards [b.chart.open_source.mem_nhds h] with q hq
      exact if_neg (fun hc => Set.disjoint_left.mp disj hc hq)
  obtain ⟨f,smooth,sign,zero,regular,_⟩ := extend_local_signed_defining_function D U compact opened boundary Z
    (fun p hp => (localData p hp).1.contMDiffWithinAt) (fun p hp => (localData p hp).2.1)
    (fun p hp => (localData p hp).2.2.1) (fun p hp => (localData p (boundary hp)).2.2.2 hp)
  refine ⟨-f,smooth.neg,fun p => by simpa using sign p,fun p => by simpa using zero p,?_,?_⟩
  · intro p hp
    have le := (sign p).mp (interior_subset hp)
    have ne : f p≠0 := fun z => ((zero p).mpr z).2 hp
    exact neg_pos.mpr (lt_of_le_of_ne le ne)
  · intro p hp
    rw [mvfderiv_neg,neg_ne_zero]
    exact regular p hp

end JSPPenrose.FixedProfileJet
#print axioms JSPPenrose.FixedProfileJet.two_end_defining_function
