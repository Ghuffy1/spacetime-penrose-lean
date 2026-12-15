module

public import JSPPenrose.EndCompression
public import JSPPenrose.CoordinateTruncationGeometry

@[expose] public section
noncomputable section
namespace JSPPenrose.AsymptoticEnd
open Set Filter Manifold
open scoped Topology ContDiff Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

private abbrev CoordDiffeomorph :=
  SpatialPoint ≃ₘ⟮𝓘(ℝ, SpatialPoint),𝓘(ℝ, SpatialPoint)⟯ SpatialPoint

private def liftEndMap (e : AsymptoticEnd M) (F : CoordDiffeomorph) (x : M) : M := by
  classical
  exact if x ∈ e.chart.source then e.chart.symm (F (e.chart x)) else x

private theorem maps_end (e : AsymptoticEnd M) (F : CoordDiffeomorph) {R : ℝ}
    (hR : e.radius ≤ R) (hfix : ∀ x, ‖x‖ ≤ R → F x = x) :
    MapsTo F e.chart.target e.chart.target := by
  intro x hx
  rw [e.chart_target] at hx ⊢
  change e.radius < ‖F x‖
  by_contra! hn
  have he := F.injective (hfix (F x) (hn.trans hR))
  rw [he] at hn
  exact hx.not_ge hn

private theorem liftEndMap_source (e : AsymptoticEnd M) (F : CoordDiffeomorph) {x : M}
    (hx : x ∈ e.chart.source) : liftEndMap e F x = e.chart.symm (F (e.chart x)) := by
  classical
  simp [liftEndMap,hx]

private theorem liftEndMap_fix (e : AsymptoticEnd M) (F : CoordDiffeomorph) {R : ℝ}
    (hfix : ∀ x, ‖x‖ ≤ R → F x = x) {x : M} (hx : x ∉ e.outerTail R) : liftEndMap e F x = x := by
  classical
  by_cases hs : x ∈ e.chart.source
  · have hr : ‖e.chart x‖ ≤ R := by
      by_contra! ht
      exact hx ⟨e.chart x, ht, e.chart.left_inv hs⟩
    rw [liftEndMap_source e F hs,hfix _ hr,e.chart.left_inv hs]
  · simp [liftEndMap,hs]

private theorem smooth_lift (e : AsymptoticEnd M) (F : CoordDiffeomorph) {R : ℝ}
    (hR : e.radius ≤ R) (hfix : ∀ x, ‖x‖ ≤ R → F x = x)
    (hcore : e.compactSet ⊆ interior (e.outerTail R)ᶜ) :
    ContMDiff (𝓡∂ 3) (𝓡∂ 3) ∞ (liftEndMap e F) := by
  classical
  intro x
  by_cases hs : x ∈ e.chart.source
  · have hbase := e.chart_smooth.contMDiffAt (e.chart.open_source.mem_nhds hs)
    have hb := (F.contMDiff.contMDiffAt.comp x hbase)
    have ht := maps_end e F hR hfix (e.chart.map_source hs)
    have hc := (e.inverse_smooth.contMDiffAt (e.chart.open_target.mem_nhds ht)).comp x hb
    apply hc.congr_of_eventuallyEq
    filter_upwards [e.chart.open_source.mem_nhds hs] with y hy
    exact liftEndMap_source e F hy
  · have hx : x ∈ e.compactSet := by simpa [e.chart_source] using hs
    apply contMDiffAt_id.congr_of_eventuallyEq
    filter_upwards [isOpen_interior.mem_nhds (hcore hx)] with y hy
    exact liftEndMap_fix e F hfix (interior_subset hy)

private theorem left_inverse_lift (e : AsymptoticEnd M) (F G : CoordDiffeomorph)
    (hFG : Function.LeftInverse G F) (ht : MapsTo F e.chart.target e.chart.target) :
    Function.LeftInverse (liftEndMap e G) (liftEndMap e F) := by
  classical
  intro x
  by_cases hs : x ∈ e.chart.source
  · have hy := ht (e.chart.map_source hs)
    rw [liftEndMap_source e F hs, liftEndMap_source e G (e.chart.map_target hy),
      e.chart.right_inv hy,hFG,e.chart.left_inv hs]
  · simp [liftEndMap,hs]

/-- Extend a diffeomorphism of the end coordinates which fixes a sufficiently
large ball to a global diffeomorphism fixing the entire initial-data boundary. -/
theorem exists_end_extension (e : AsymptoticEnd M)
    (F : SpatialPoint ≃ₘ⟮𝓘(ℝ, SpatialPoint),𝓘(ℝ, SpatialPoint)⟯ SpatialPoint)
    {R : ℝ} (hR : e.radius ≤ R) (hcore : e.compactSet ⊆ interior (e.outerTail R)ᶜ)
    (hfix : ∀ x, ‖x‖ ≤ R → F x = x) :
    ∃ H : M ≃ₘ⟮𝓡∂ 3,𝓡∂ 3⟯ M, EqOn H id ((𝓡∂ 3).boundary M) ∧
      EqOn H id (e.outerTail R)ᶜ ∧
      ∀ x ∈ e.chart.source, H x = e.chart.symm (F (e.chart x)) := by
  have hg (x : SpatialPoint) (hx : ‖x‖ ≤ R) : F.symm x = x :=
    F.injective ((F.apply_symm_apply x).trans (hfix x hx).symm)
  let H : M ≃ₘ⟮𝓡∂ 3,𝓡∂ 3⟯ M :=
    { toEquiv := ⟨liftEndMap e F,liftEndMap e F.symm,
        left_inverse_lift e F F.symm F.symm_apply_apply (maps_end e F hR hfix),
        left_inverse_lift e F.symm F F.apply_symm_apply (maps_end e F.symm hR hg)⟩,
      contMDiff_toFun := smooth_lift e F hR hfix hcore,
      contMDiff_invFun := smooth_lift e F.symm hR hg hcore }
  have hH : EqOn H id (e.outerTail R)ᶜ := fun _ hx => liftEndMap_fix e F hfix hx
  exact ⟨H,hH.mono (e.boundary_subset.trans (hcore.trans interior_subset)),hH,
    fun _ hx => liftEndMap_source e F hx⟩

#print axioms exists_end_extension
end JSPPenrose.AsymptoticEnd

