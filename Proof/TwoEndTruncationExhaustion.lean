module
public import TwoEndedOuterUnique
@[expose] public section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace JSPPenrose.OuterAtlas
open Filter Manifold Metric Set SmoothCoordinateChart
open scoped Topology ContDiff Manifold
variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

omit [T2Space M] in
theorem twoEndTruncation_mono (a b : SmoothCoordinateChart M) {r t R T : ℝ}
    (hr : r≤R) (ht : t≤T) : twoEndTruncation a b r t ⊆ twoEndTruncation a b R T := by
  intro x hx h
  rcases h with ⟨ha,hR⟩ | ⟨hb,hT⟩
  · exact hx (Or.inl ⟨ha,hr.trans_lt hR⟩)
  · exact hx (Or.inr ⟨hb,ht.trans_lt hT⟩)

omit [T2Space M] in
private theorem isClosed_twoEndTruncation (a b : SmoothCoordinateChart M) (R T : ℝ) :
    IsClosed (twoEndTruncation a b R T) := by
  have op (c : SmoothCoordinateChart M) (r : ℝ) : IsOpen (chartOuterTail c r) :=
    c.chart.continuousOn.isOpen_inter_preimage c.chart.open_source
      (isOpen_lt continuous_const continuous_norm)
  exact ((op a R).union (op b T)).isClosed_compl

/-- One compact initial cut and the ordinary Euclidean exterior in both end
charts imply compactness of every larger cut. -/
theorem isCompact_twoEndTruncation_of_one_cut (a b : SmoothCoordinateChart M)
    {r t R T : ℝ} (initial : IsCompact (twoEndTruncation a b r t))
    (ha : {y : SpatialPoint | r≤‖y‖} ⊆ a.chart.target)
    (hb : {y : SpatialPoint | t≤‖y‖} ⊆ b.chart.target) :
    IsCompact (twoEndTruncation a b R T) := by
  let ann (lower upper : ℝ) := closedBall (0:SpatialPoint) upper ∩ {y : SpatialPoint | lower≤‖y‖}
  have compactAnn (c : SmoothCoordinateChart M) (lower upper : ℝ)
      (h : {y : SpatialPoint | lower≤‖y‖}⊆c.chart.target) :
      IsCompact (c.chart.symm '' ann lower upper) :=
    ((isCompact_closedBall (0:SpatialPoint) upper).inter_right
      (isClosed_le continuous_const continuous_norm)).image_of_continuousOn
        (c.chart.continuousOn_symm.mono (fun _ hy => h hy.2))
  apply ((initial.union (compactAnn a r R ha)).union (compactAnn b t T hb)).of_isClosed_subset
    (isClosed_twoEndTruncation a b R T)
  intro x hx
  by_cases hi : x∈twoEndTruncation a b r t
  · exact Or.inl (Or.inl hi)
  change ¬ ¬(x∈chartOuterTail a r ∪ chartOuterTail b t) at hi
  rcases not_not.mp hi with ⟨hc,hl⟩ | ⟨hc,hl⟩
  · have hu : ‖a.chart x‖≤R := le_of_not_gt (fun hgt => hx (Or.inl ⟨hc,hgt⟩))
    change r < ‖a.chart x‖ at hl
    exact Or.inl (Or.inr ⟨a.chart x,⟨by simpa only [mem_closedBall,dist_zero_right] using hu,show r≤‖a.chart x‖ from hl.le⟩,
      a.chart.left_inv hc⟩)
  · have hu : ‖b.chart x‖≤T := le_of_not_gt (fun hgt => hx (Or.inr ⟨hc,hgt⟩))
    change t < ‖b.chart x‖ at hl
    exact Or.inr ⟨b.chart x,⟨by simpa only [mem_closedBall,dist_zero_right] using hu,show t≤‖b.chart x‖ from hl.le⟩,b.chart.left_inv hc⟩

private theorem interior_of_end (a b : SmoothCoordinateChart M) (hdis : Disjoint a.chart.source b.chart.source)
    {R T : ℝ} {x : M} (hx : x∈a.chart.source) (hR : 0<R) (hgt : ‖a.chart x‖<R) :
    x∈interior (twoEndTruncation a b R T) := by
  have hIm : a.chart.IsImage (twoEndTruncation a b R T) (closedBall (0:SpatialPoint) R) := by
    intro y hy
    have hother := Set.disjoint_left.mp hdis hy
    change a.chart y∈closedBall 0 R ↔ ¬((y∈a.chart.source ∧ R<‖a.chart y‖) ∨
      (y∈b.chart.source ∧ T<‖b.chart y‖))
    simp [hy,hother]
  apply (hIm.interior hx).mp
  simpa only [interior_closedBall _ hR.ne',mem_ball,dist_zero_right] using hgt

/-- The interiors of large two-ended truncations eventually contain every
compact subset, starting from any cut containing the core in its interior. -/
theorem eventually_compact_subset_interior_twoEndTruncation (a b : SmoothCoordinateChart M)
    (hdis : Disjoint a.chart.source b.chart.source) {r t : ℝ}
    (hcore : (a.chart.source ∪ b.chart.source)ᶜ⊆interior (twoEndTruncation a b r t))
    {K : Set M} (hK : IsCompact K) :
    ∀ᶠ R : ℝ in atTop, K⊆interior (twoEndTruncation a b R R) := by
  let U (R : ℝ) := interior (twoEndTruncation a b R R)
  have hmon : Monotone U := fun _ _ h => interior_mono (twoEndTruncation_mono a b h h)
  have hcov : K⊆⋃ R, U R := by
    intro x _
    apply mem_iUnion.mpr
    by_cases ha : x∈a.chart.source
    · refine ⟨‖a.chart x‖+1,interior_of_end a b hdis ha (by positivity) (by linarith)⟩
    by_cases hb : x∈b.chart.source
    · refine ⟨‖b.chart x‖+1,?_⟩
      dsimp [U]
      rw [twoEndTruncation_comm]
      exact interior_of_end b a hdis.symm hb (by positivity) (by linarith)
    exact ⟨max r t,interior_mono (twoEndTruncation_mono a b (le_max_left _ _) (le_max_right _ _))
      (hcore (fun h => h.elim ha hb))⟩
  obtain ⟨R,hR⟩ := hK.elim_directed_cover U (fun _ => isOpen_interior) hcov hmon.directed_le
  filter_upwards [eventually_ge_atTop R] with T hT
  exact hR.trans (hmon hT)

end JSPPenrose.OuterAtlas
#print axioms JSPPenrose.OuterAtlas.isCompact_twoEndTruncation_of_one_cut
#print axioms JSPPenrose.OuterAtlas.eventually_compact_subset_interior_twoEndTruncation
