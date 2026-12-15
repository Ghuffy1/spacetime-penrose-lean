import JSPPenrose.HorizonIsotropicShell

/-! The unique inner end in isotropic coordinates reaches every boundary point. Its arbitrarily small collars force a connected horizon. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson

universe u
variable {M : Type u} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

open SmoothInitialData SmoothFlow
open scoped Develop.Instances
set_option synthInstance.maxHeartbeats 110000


set_option maxHeartbeats 2500000
variable {P : Static M} {m : ℝ} {S : Slice P} {C : P.Isotropic m}



variable {X : Type*} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
  {i : M → X} {x : X} {d : SmoothInitialData X}

variable {R : Potentials d}
open Filter Topology RestCorrection

namespace PositiveRegion
variable (B : PositiveRegion S R i m)
include B

theorem accumulates (hx : x ∉ (𝓡∂ 3).interior X) : (𝓝[Set.range i] x).NeBot := by
  obtain ⟨D,c,f,K,H,h⟩ := B.face x hx
  have := D.side_neBot
  rw [nhdsWithin,← map_comap,← H.fills B.openMap.injective]
  infer_instance

variable [PreconnectedSpace X] [NoncompactSpace X] [NormalSpace X]

theorem horizon (C : P.Isotropic m) (hi : Set.range i = (𝓡∂ 3).interior X) :
    IsPreconnected ((𝓡∂ 3).boundary X) := by
  have hz : (𝓡∂ 3).boundary X = {x | R.N x = 0} := by
    ext x
    change (𝓡∂ 3).IsBoundaryPoint x ↔ R.N x = 0
    rw [ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint]
    constructor
    · exact B.vanishes
    intro hx hy
    have ha : x ∈ Set.range i := hi.symm ▸ hy
    rw [B.image] at ha
    exact (show 0 < R.N x from ha.2).ne' hx
  rw [hz]
  apply preconnected_zero R.regular.continuous B.limit B.nonneg
  intro a ha
  obtain ⟨r,hr,hb⟩ := Static.small_radius B.mass ha
  let b := (Static.recovered m r)^2
  have hb' : 0 < b := sq_pos_of_pos (Static.recovered_bounds B.mass hr).1
  let T := Set.range i ∩ {x | R.N x < b}
  have ht : IsPreconnected T := by
    unfold T b
    rw [← B.shell_image hr]
    exact (C.shell_connected B.mass hr).image _ B.openMap.continuous.continuousOn
  refine ⟨closure T,ht.closure,?_,?_⟩
  · intro x hx
    have hx' : x ∉ (𝓡∂ 3).interior X := by
      change ¬(𝓡∂ 3).IsInteriorPoint x
      rw [← ((𝓡∂ 3).isBoundaryPoint_iff_not_isInteriorPoint x)]
      change x ∈ (𝓡∂ 3).boundary X
      rw [hz]
      exact hx
    have := B.accumulates hx'
    have hU : {x | R.N x < b} ∈ 𝓝 x :=
      (isOpen_lt R.regular.continuous continuous_const).mem_nhds
        ((show R.N x = 0 from hx).trans_lt hb')
    exact mem_closure_iff_nhdsWithin_neBot.mpr
      (by unfold T; rw [nhdsWithin_inter_of_mem' (mem_nhdsWithin_of_mem_nhds hU)]; infer_instance)
  · have hsub : T ⊆ {x | R.N x ≤ a} :=
      fun _ hx => (show R.N _ < b from hx.2).le.trans hb.le
    exact fun _ hx => closure_minimal hsub (isClosed_le R.regular.continuous continuous_const) hx

theorem horizon_of_end (E : Static.EndData P m (comap i (cocompact X))) :
    IsPreconnected ((𝓡∂ 3).boundary X) := by
  obtain ⟨x,y,_⟩ := B.at_infinity.exists
  have : Nonempty M := ⟨y⟩
  have : SigmaCompactSpace M := P.sigma_space
  have hl := E.energy B.mass
  exact B.horizon (Static.identify (B.calibrate hl) (E.atEnd (B.calibrate hl) B.escape)) (B.whole hl)

end PositiveRegion
end Robinson

end JSPPenrose.FixedProfileJet.ExhaustionData
