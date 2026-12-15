import JSPPenrose.DevelopCover
import JSPPenrose.ConeLocalDevelopment

/-! A nonsingular limit of the dilations remains globally injective. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.SmoothFlow

universe u
variable {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]


open SmoothInitialData FiberBundle
open scoped RealInnerProductSpace Matrix.Norms.Elementwise

variable (c : SmoothCoordinateChart M) (g : SmoothInitialData M)
  {V : SpatialVectorField M} {y : SpatialPoint} {p : M}

namespace Cone
variable (D : Cone M) {δ t : ℝ}

open TopologicalSpace
variable [T2Space M]

open scoped Develop.Instances
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 3600000

namespace EuclideanEnd
variable {D} (J : EuclideanEnd D)

lemma developed_inverse (hy : y ∈ c.chart.target) :
    (fderiv ℝ (J.developed c) y).IsInvertible := by
  let L := fderiv ℝ (J.developed c) y
  have hi : Function.Injective L.toLinearMap := by
    intro u v h
    change L u = L v at h
    apply (form_inverse c D.g hy).injective
    ext w
    rw [J.preserves_limit c hy u w, J.preserves_limit c hy v w]
    exact congrArg (fun t => Develop.euclidean SpatialPoint t (L w)) h
  have hs := LinearMap.injective_iff_surjective.mp hi
  exact ⟨ContinuousLinearEquiv.ofBijective L (LinearMap.ker_eq_bot.mpr hi)
    (LinearMap.range_eq_top.mpr hs),rfl⟩

lemma compact_separate {K : Set M} (hk : IsCompact K) :
    ∀ᶠ i in (Ultrafilter.of atTop : Ultrafilter (Index M)), InjOn (J.point i) K := by
  have hv : ∀ᶠ z in (atTop : Filter (Index M)) ×ˢ 𝓝ˢ K,
      D.family z.1 z.2 ∈ J.chart.chart.source :=
    hk.mem_prod_nhdsSet_of_forall fun p _ => (J.valid p).mono fun _ h => h.2
  obtain ⟨s,hs,t,ht,hst⟩ := mem_prod_iff.mp hv
  apply Eventually.filter_mono (Ultrafilter.of_le (atTop : Filter (Index M)))
  filter_upwards [hs,D.family_good hk] with i hi hh
  intro p hp q hq he
  have hv' : ∀ x ∈ K, D.family i x ∈ J.chart.chart.source :=
    fun x hx => hst (show (i,x) ∈ s ×ˢ t from ⟨hi,subset_of_mem_nhdsSet ht hx⟩)
  apply hh.2 hp hq
  apply J.chart.chart.injOn (hv' _ hp) (hv' _ hq)
  have hh' := congrArg (fun v : SpatialPoint => growth i • v) he
  simpa only [point,smul_inv_smul₀ (growth_pos i).ne'] using hh'

lemma separate_chart (hy : y ∈ c.chart.target) {x : M}
    (he : J.limit (c.chart.symm y) = J.limit x) : c.chart.symm y = x := by
  by_contra hn
  let s := c.chart.target ∩ c.chart.symm ⁻¹' ({x}ᶜ : Set M)
  have hs : s ∈ 𝓝 y :=
    inter_mem (c.chart.open_target.mem_nhds hy)
      ((c.chart.continuousAt_symm hy).preimage_mem_nhds (isClosed_singleton.isOpen_compl.mem_nhds hn))
  have hi := J.developed_inverse c hy
  rw [((J.family c).derivative hy).fderiv] at hi
  have hx := J.point_tendsto x
  rw [← he] at hx
  have h := (J.family c).regular y hy
  obtain ⟨r,hr,hsub,hcov⟩ := Develop.eventual_cover hi hs ((J.family c).limit _ hy) hx
    (h.mono fun _ hz => hz.1.differentiableAt (by simp)) ((J.family c).first_joint hy)
  have hk : IsCompact (c.chart.symm '' closedBall y r) :=
    (isCompact_closedBall _ _).image_of_continuousOn
      (c.chart.continuousOn_symm.mono (hsub.trans inter_subset_left))
  obtain ⟨i,⟨z,hz,heq⟩,hin⟩ := (hcov.and (J.compact_separate (hk.insert x))).exists
  have hzx := hin (show c.chart.symm z ∈ insert x (c.chart.symm '' closedBall y r)
    from mem_insert_of_mem _ ⟨z,hz,rfl⟩) (mem_insert _ _) heq
  exact (hsub hz).2 hzx

theorem injective : Function.Injective J.limit := by
  intro x z h
  let c := interiorSmoothCoordinateChart x
  have hx : x ∈ c.chart.source := mem_interiorSmoothCoordinateChart_source (D.inside x)
  have he := J.separate_chart c (c.chart.map_source hx) (x := z)
  rw [c.chart.left_inv hx] at he
  exact he h

end EuclideanEnd
end Cone
end Robinson.SmoothFlow

end JSPPenrose.FixedProfileJet.ExhaustionData
