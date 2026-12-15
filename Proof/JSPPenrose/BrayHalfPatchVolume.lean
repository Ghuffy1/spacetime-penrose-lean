import JSPPenrose.BrayHalfFoldMetric
import JSPPenrose.BrayHalfExteriorPair
import JSPPenrose.LocalCoordinateVolumeFormula

/-! Volume transport under a common metric patch. -/
noncomputable section
namespace JSPPenrose.BrayHalf.Transport
open MeasureTheory Filter Set Metric Function
open scoped Topology ENNReal NNReal RealInnerProductSpace
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

open Bundle Manifold TopologicalSpace
open scoped ContDiff Manifold Matrix.Norms.Elementwise
open FixedProfileJet FixedProfileJet.ExhaustionData OuterAtlas
open Diffuse Diffuse.Capacity

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace (EuclideanHalfSpace 3) M] [ChartedSpace (EuclideanHalfSpace 3) N]
  [IsManifold (𝓡∂ 3) ∞ M] [IsManifold (𝓡∂ 3) ∞ N]
  {D : SmoothInitialData M} {G : SmoothInitialData N}
  {P : CommonPatch D G} {W : Set M} {T : Set N}
  {f : M → ℝ} {g : N → ℝ} {p : M} {q : N}

variable [T2Space M] [T2Space N]
local instance BrayHalfPatchVolumeMeas : MeasurableSpace M := borel M
local instance BrayHalfPatchVolumeBorel : BorelSpace M := ⟨rfl⟩
local instance brayPVolM : MeasurableSpace N := borel N
local instance brayPVolB : BorelSpace N := ⟨rfl⟩


structure Match (P : CommonPatch D G) (W : Set M) (T : Set N) : Prop where
  source : W ⊆ P.map.source
  target : T ⊆ P.map.target
  forward : MapsTo P.map W T
  back : MapsTo P.map.symm T W
  left : MeasurableSet W
  right : MeasurableSet T

theorem patch_local (P : CommonPatch D G)
    (hi : ∀ x : M, (𝓡∂ 3).IsInteriorPoint x) (hj : ∀ y : N, (𝓡∂ 3).IsInteriorPoint y)
    (e : SmoothCoordinateChart N) (ht : MeasurableSet T)
    (sub : T ⊆ e.chart.source) (hs : T ⊆ P.map.target) :
    D.volume (P.map.symm '' T) = G.volume T := by
  let V := e.chart.target ∩ e.chart.symm ⁻¹' T
  have vt : V ⊆ e.chart.target := inter_subset_left
  have vm : MeasurableSet V := by
    let g (y : e.chart.target) := e.chart.symm y
    have cg : Continuous g := continuousOn_iff_continuous_domRestrict.mp e.chart.continuousOn_symm
    have eq : V = Subtype.val '' (g ⁻¹' T) := by
      ext y
      exact ⟨fun h => ⟨⟨y,h.1⟩,h.2,rfl⟩,by rintro ⟨z,h,rfl⟩; exact ⟨z.property,h⟩⟩
    rw [eq]
    exact e.chart.open_target.measurableSet.subtype_image (ht.preimage cg.measurable)
  have pre : e.chart.symm '' V = T := by
    apply Set.Subset.antisymm
    · rintro _ ⟨x,hx,rfl⟩
      exact hx.2
    · intro x hx
      have h := sub hx
      exact ⟨e.chart x,⟨e.chart.map_source h,show e.chart.symm (e.chart x) ∈ T by
        rwa [e.chart.left_inv h]⟩,e.chart.left_inv h⟩
  have href : (P.chart e).chart.symm '' V = P.map.symm '' T := by
    change (P.map.symm ∘ e.chart.symm) '' V = _
    rw [image_comp,pre]
  have hv : V ⊆ (P.chart e).chart.target :=
    fun _ hy => P.pull_target hy.1 (hs hy.2)
  rw [← href,← pre,(P.chart e).volume_image_inverse D (fun x _ => hi x) vm hv,
    e.volume_image_inverse G (fun x _ => hj x) vm vt]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem vm] with y hy
  simp only [SmoothCoordinateChart.volumeDensity,P.chart_metric (hv hy)]

omit [T2Space N] in
theorem Match.aemeasurable (h : Match P W T) :
    AEMeasurable P.map (D.volume.restrict W) :=
  (P.map.continuousOn.mono h.source).aemeasurable h.left

omit [T2Space N] in
theorem Match.map_apply (h : Match P W T) {S : Set N} (hs : MeasurableSet S) :
    (D.volume.restrict W).map P.map S = D.volume (P.map.symm '' (S ∩ T)) := by
  rw [Measure.map_apply_of_aemeasurable h.aemeasurable hs,Measure.restrict_apply' h.left]
  congr 1
  ext x
  constructor
  · rintro ⟨hx,hw⟩
    exact ⟨P.map x,⟨hx,h.forward hw⟩,P.map.left_inv (h.source hw)⟩
  rintro ⟨y,⟨hy,ht⟩,rfl⟩
  exact ⟨show P.map (P.map.symm y) ∈ S by rwa [P.map.right_inv (h.target ht)],h.back ht⟩

theorem Match.volume [SigmaCompactSpace N] (h : Match P W T)
    (hi : ∀ x : M, (𝓡∂ 3).IsInteriorPoint x) (hj : ∀ y : N, (𝓡∂ 3).IsInteriorPoint y) :
    (D.volume.restrict W).map P.map = G.volume.restrict T := by
  let : SecondCountableTopology (EuclideanHalfSpace 3) := (𝓡∂ 3).secondCountableTopology
  let : SecondCountableTopology N :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 3) N
  ext s hs
  have ht : MeasurableSet (s ∩ T) := hs.inter h.right
  have he : (D.volume.restrict W).map P.map (s ∩ T) = G.volume.restrict T (s ∩ T) := by
    apply GeometricMeasure.measure_eq_of_locally_arbitrarily_close _ _ ht
      (HereditarilyLindelofSpace.isLindelof _) 0
    intro _ _ p hp
    let e := interiorSmoothCoordinateChart p
    have src : p ∈ e.chart.source := mem_interiorSmoothCoordinateChart_source (hj p)
    refine ⟨e.chart.source ∩ P.map.target,inter_mem (e.chart.open_source.mem_nhds src)
      (P.map.open_target.mem_nhds (h.target hp.2)),?_⟩
    intro t hm sub
    rw [h.map_apply hm,patch_local P hi hj e (hm.inter h.right)
      (inter_subset_left.trans (sub.trans inter_subset_left)) (inter_subset_right.trans h.target)]
    rw [Measure.restrict_apply hm,pow_zero,one_mul]
    exact ⟨le_rfl,le_rfl⟩
  rw [h.map_apply ht,Measure.restrict_apply ht,inter_assoc,inter_self] at he
  rw [h.map_apply hs,Measure.restrict_apply hs]
  exact he

end JSPPenrose.BrayHalf.Transport
