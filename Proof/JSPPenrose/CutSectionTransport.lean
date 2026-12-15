import JSPPenrose.CutSectionFill

/-! Ambient smooth competitors with exactly the same area and the filled region. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.Cuts
open AMOuter.Minimum WallExterior
open scoped Classical
variable {X : Type*} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
    {d D : SmoothInitialData X} {e : AsymptoticEnd X}
attribute [local instance] AMOuter.Minimum.minMeasurable AMOuter.Minimum.minBorel
local notation "C∞" => ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞

namespace Section
variable (P : Section X)
variable {e' : AsymptoticEnd P.Outside} {a : Set P.Outside}
  {x : X} {y : P.Outside}

def extend (hd : e.HasRequiredDecay d) (p : Filled e') : Filled e := by
  have hz : {x : P.Outside | P.f x.val = 0} ⊆ p.region :=
    fun y hy => p.domain.boundary_subset ((P.boundary y).mpr hy)
  have hf : frontier (P.fill p.region) = (P.ambient p).carrier := by
    rw [P.frontier_fill p.domain.boundary_subset p.domain.isClosed, p.domain.frontier_eq]
    rfl
  have hc := P.compact_fill p.domain.isCompact
  refine ⟨P.ambient p, {
    region := P.fill p.region
    isCompact := hc
    boundary_subset := fun x hx => Or.inl (P.nonpos hx)
    surface_subset := hf ▸ hc.isClosed.frontier_subset
    frontier_subset := hf.subset
    regular := filledRegion_regular P.f P.smooth p.domain.isClosed p.domain.regular hz
    frontier_eq := hf
    isInterior := ?_
    exterior_connected := ?_
    tail_outside := ?_ }⟩
  · rintro ⟨x,y,hy,rfl⟩
    exact P.side.pos y (P.outside_cut p ⟨y,hy⟩)
  · rw [P.complement p.domain.boundary_subset]
    exact p.domain.exterior_connected.image _ continuous_subtype_val.continuousOn
  · obtain ⟨r,_,hr⟩ := e.exists_radius_avoiding_compact d hd hc
    refine ⟨max r e.radius + 1,by linarith [le_max_right r e.radius],?_⟩
    rintro _ ⟨v,hv,rfl⟩
    exact hr v (lt_of_le_of_lt (le_max_left r e.radius) (lt_trans (lt_add_one (max r e.radius)) hv))

theorem extend_region (hd : e.HasRequiredDecay d) (p : Filled e') :
    (P.extend hd p).region = P.fill p.region := rfl

theorem extend_area (hd : e.HasRequiredDecay d) (p : Filled e') :
    (P.extend hd p).area d = p.area (P.data d) := P.ambient_area p

theorem lower [ConnectedSpace P.Outside] (hd : e.HasRequiredDecay d)
    (hd' : e'.HasRequiredDecay (P.data d)) (hk' : e'.compactSet.Nonempty) :
    d.minimumSmoothEnclosingArea ≤ (P.data d).minimumSmoothEnclosingArea := by
  rw [Filled.minimum (P.data d) hd' hk']
  have : Nonempty (Filled e') := Filled.exists_filled hd' hk'
  apply le_csInf (univ_nonempty.image (Filled.area (P.data d)))
  rintro _ ⟨p,-,rfl⟩
  exact (Filled.lower d (P.extend hd p)).trans_eq (P.extend_area hd p)

end Section
end Robinson.Cuts

end JSPPenrose.FixedProfileJet.ExhaustionData
