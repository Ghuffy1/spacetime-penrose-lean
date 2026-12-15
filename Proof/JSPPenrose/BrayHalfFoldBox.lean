import JSPPenrose.BrayHalfFoldRectangle
noncomputable section
namespace JSPPenrose.FixedProfileJet.ExhaustionData.BrayFold
open MeasureTheory Filter Set Metric Function
open scoped Topology ENNReal NNReal RealInnerProductSpace
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 60000
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold TopologicalSpace
open scoped ContDiff Manifold Matrix.Norms.Elementwise
open OuterAtlas SheetDouble
open JSPPenrose.BrayHalf JSPPenrose.BrayHalf.Diffuse JSPPenrose.BrayHalf.Diffuse.Capacity
open JSPPenrose.BrayHalf.Transport

variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  {data : SmoothInitialData M} {U V W O K L : Set M} {p : M}
  {s t : Bool} {f g : M → ℝ}

local instance BrayHalfFoldBoxMeas : MeasurableSpace M := borel M
local instance BrayHalfFoldBoxBorel : BorelSpace M := ⟨rfl⟩

variable (A : BrayFold data U) {z : A.Double} {u : A.Double → ℝ}

local instance BrayHalfFoldBoxDoubleMeas : MeasurableSpace A.Double := borel A.Double
local instance BrayHalfFoldBoxDoubleBorel : BorelSpace A.Double := ⟨rfl⟩

variable {B : BrayFold data V} {C : BrayFold data W}
local notation "I₃" => (𝓡∂ 3)

open JSPPenrose.BrayHalf.Rectangle
variable {F : Potential M} {δ γ : Plane → M} {x y : Plane} {n m : ℤ}


namespace Box

variable (P : Box data U V W)

include P in
theorem seed_mid : (U ∩ V).Nonempty := by
  obtain ⟨x,hx,hv,_⟩ := P.seed
  exact ⟨x,hx,hv⟩

include P in
theorem seed_last : (U ∩ W).Nonempty := by
  obtain ⟨x,hx,_,hw⟩ := P.seed
  exact ⟨x,hx,hw⟩

structure Edge (δ : Plane → M) (v : ℝ) (K : Set M) (f : M → ℝ) : Prop where
  ends : Ends P.second P.third δ v K f
  side : P.first.Invariant K
  even : P.first.EvenValue f

theorem edge_lift {v : ℝ} (h : P.Edge δ v K f)
    (hd : ∀ x : Plane, |x.1| < 3/2 → δ x ∈ U) :
    Ends P.mid P.last ((P.first.port false).symm ∘ δ) v
      (P.first.folded ⁻¹' K) (f ∘ P.first.folded) := by
  refine ⟨h.ends.face.lift P.ac P.seed_last h.side h.even,
    P.ab.lift_invariant P.seed_mid h.ends.side,h.ends.even.lift P.ab P.seed_mid,?_⟩
  intro x hx
  rw [mem_preimage,comp_apply,P.first.section_fold false (subset_closure (hd (x,v) hx))]
  exact h.ends.endline x hx

structure Crossing (F : Potential M) (δ : Plane → M) : Prop where
  first : F.Respects P.first false
  second : F.Respects P.second true
  third : F.Respects P.third false
  stream : Stream F δ
  band : P.second.Band δ
  left : ∀ x : Plane, |x.1| < 3/2 → δ x ∈ U
  right : ∀ x : Plane, |x.1| < 3/2 → δ x ∈ closure W

variable [T2Space M] [SigmaCompactSpace M]

theorem nonpositive (hi : ∀ x : M, (I₃).IsInteriorPoint x)
    (hu : data.volume (frontier U) = 0)
    (hv : data.volume (frontier V) = 0)
    (hw : data.volume (frontier W) = 0)
    (h : P.Crossing F δ)
    (hK : P.Edge δ 0 K f) (hL : P.Edge δ 1 L g) (hdj : Disjoint K L) :
    NonpositiveOn data (U ∩ (V ∩ W)) := by
  let : CompactSpace (P.crosses.lift P.inside).Double := P.compact_top
  apply P.descend hi hu hv hw
  refine rectangle P.crosses P.inside
    (h.first.cross h.second P.ab P.seed_mid) (h.first.cross h.third P.ac P.seed_last)
    (h.stream.lift h.band h.first h.left) (h.band.lift P.ab P.seed_mid h.left)
    ?_ (P.edge_lift hK h.left) (P.edge_lift hL h.left)
    (Set.disjoint_left.mpr (fun _ hk hl => Set.disjoint_left.mp hdj hk hl))
  intro x hx
  have hm : δ x ∈ (P.first.port false).target := Or.inl (h.left x hx)
  rw [comp_apply,P.ac.side.close_port ((P.first.port false).map_target hm),
    (P.first.port false).right_inv hm]
  exact h.right x hx

end Box

end JSPPenrose.FixedProfileJet.ExhaustionData.BrayFold
