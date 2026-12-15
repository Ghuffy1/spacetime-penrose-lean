import JSPPenrose.FrozenInteriorDivergence

/-! Interior regularity of the second field from its weak equation.
Absorbing the divergence of the C¹ vector load gives bounded right-hand
side on a compact subball and allows the local first derivative estimate. -/
set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.NonlinearEvans

noncomputable section
set_option maxHeartbeats 1400000

open Filter MeasureTheory Metric Set
open scoped BigOperators ContDiff Topology NNReal ENNReal RealInnerProductSpace
open EllipticPdes.Sobolev EllipticPdes.Regularity EllipticPdes.Embedding

theorem frozen_inner_C1_holder (center : SpatialPoint) (radius : ℝ) (hradius : 0 < radius)
    (A : SpatialPoint → SpatialPoint →L[ℝ] SpatialPoint)
    (hA : Measurable A) (hreg : ContDiffOn ℝ 1 A (closedBall center radius))
    (ellipticity : ℝ) (hellipticity : 0 < ellipticity)
    (hpos : ∀ x ∈ closedBall center radius, ∀ v, ellipticity * ‖v‖ ^ 2 ≤ inner ℝ (A x v) v)
    (graph : H1amb (ball center radius)) (hgraph : graph ∈ W12 (ball center radius))
    (source : SpatialPoint → ℝ) (hs : ContinuousOn source (closedBall center radius))
    (drift : SpatialPoint → SpatialPoint)
    (hd : ∀ p ∈ closedBall center radius, ContDiffAt ℝ 1 drift p)
    (heq : ∀ test : SpatialPoint → ℝ, IsTestFn (ball center radius) test →
      (∫ p in ball center radius,
        inner ℝ (A p (vectorOfClasses (fun i => graph i.succ) p)) (gradient test p)) +
        (∫ p in ball center radius, inner ℝ (drift p) (gradient test p)) =
          -(∫ p in ball center radius, source p * test p)) :
    ∃ representative : SpatialPoint → ℝ,
      ContDiffOn ℝ 1 representative (ball center (radius / 8)) ∧
      (representative =ᵐ[volume.restrict (ball center (radius / 8))] graph 0) ∧
      (∀ direction, (fun point => partialD direction representative point)
        =ᵐ[volume.restrict (ball center (radius / 8))] graph direction.succ) ∧
      ∀ direction, ∃ exponent : ℝ, 0 < exponent ∧ ∃ constant ≥ 0,
        ∀ x ∈ ball center (radius / 8), ∀ y ∈ ball center (radius / 8),
          |partialD direction representative y - partialD direction representative x| ≤
            constant * dist y x ^ exponent := by
  let B := ball center radius
  let K := closedBall center radius
  have compact : IsCompact K := isCompact_closedBall _ _
  have sub : B ⊆ K := ball_subset_closedBall
  obtain ⟨hdiv,parts⟩ := frozen_coordinate_drift_integration center radius drift hd
  let g := fun p => interiorDriftDivergence drift p - source p
  have cont : ContinuousOn g K := hdiv.sub hs
  have mem : MemLp g 2 (volume.restrict B) :=
    WeakRegularizedSource.memLp_of_continuousOn_compact isOpen_ball.measurableSet compact sub cont 2
  let f := mem.toLp g
  obtain ⟨a,ha⟩ := compact.exists_bound_of_continuousOn cont
  have bound : ∀ᵐ p ∂volume.restrict B, |f p| ≤ max 0 a := by
    filter_upwards [mem.coeFn_toLp,ae_restrict_mem isOpen_ball.measurableSet] with p hp h
    change |mem.toLp g p| ≤ _
    rw [hp,← Real.norm_eq_abs]
    exact (ha p (sub h)).trans (le_max_right _ _)
  obtain ⟨Q,hQ⟩ := compact.exists_bound_of_continuousOn hreg.continuousOn
  obtain ⟨L,lip⟩ := hreg.exists_lipschitzOnWith one_ne_zero (convex_closedBall _ _) compact
  have measurable : Measurable (Function.uncurry (fun p v => A p v)) :=
    (continuous_fst.clm_apply continuous_snd).measurable.comp
      ((hA.comp measurable_fst).prodMk measurable_snd)
  refine exists_C1_representative_of_local_nonlinear_weak_equation center radius hradius
    (fun p v => A p v) measurable (fun _ _ => map_zero _) ellipticity (max 0 Q) L
    hellipticity (le_max_left _ _) L.coe_nonneg ?_ ?_ ?_ graph hgraph f (max 0 a)
    (le_max_left _ _) bound ?_
  · intro p hp u v
    simpa only [map_sub] using hpos p hp (u-v)
  · intro p hp u v
    rw [← map_sub]
    exact ((A p).le_opNorm _).trans (mul_le_mul_of_nonneg_right
      ((hQ p hp).trans (le_max_right _ _)) (norm_nonneg _))
  · intro p hp q hq v
    rw [← ContinuousLinearMap.sub_apply]
    exact ((A p-A q).le_opNorm v).trans (mul_le_mul_of_nonneg_right
      (by simpa only [dist_eq_norm] using lip.dist_le_mul p hp q hq) (norm_nonneg _))
  · intro test ht
    have hm (w : SpatialPoint → ℝ) (hw : ContinuousOn w K) : MemLp w 2 (volume.restrict B) :=
      WeakRegularizedSource.memLp_of_continuousOn_compact isOpen_ball.measurableSet compact sub hw 2
    have hf : (∫ p in B, f p * test p) = (∫ p in B, interiorDriftDivergence drift p * test p) -
        (∫ p in B, source p * test p) := by
      have hleft : Integrable (fun p => interiorDriftDivergence drift p * test p) (volume.restrict B) :=
        (hm _ hdiv).integrable_mul ht.memLp
      have hright : Integrable (fun p => source p * test p) (volume.restrict B) :=
        (hm _ hs).integrable_mul ht.memLp
      rw [← integral_sub hleft hright]
      apply integral_congr_ae
      filter_upwards [mem.coeFn_toLp] with p hp
      change mem.toLp g p * test p = _
      rw [hp]
      exact sub_mul _ _ _
    have eq := heq test ht
    rw [parts test ht] at eq
    rw [hf]
    linarith only [eq]

end
end JSPPenrose.NonlinearEvans
