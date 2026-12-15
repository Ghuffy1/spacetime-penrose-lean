import JSPPenrose.BrayHalfFoldCrossing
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

local instance BrayHalfFoldRectangleMeas : MeasurableSpace M := borel M
local instance BrayHalfFoldRectangleBorel : BorelSpace M := ⟨rfl⟩

variable (A : BrayFold data U) {z : A.Double} {u : A.Double → ℝ}

local instance BrayHalfFoldRectangleDoubleMeas : MeasurableSpace A.Double := borel A.Double
local instance BrayHalfFoldRectangleDoubleBorel : BorelSpace A.Double := ⟨rfl⟩

variable {B : BrayFold data V} {C : BrayFold data W}
local notation "I₃" => (𝓡∂ 3)

open JSPPenrose.BrayHalf.Rectangle
variable {F : Potential M} {δ γ : Plane → M} {x y : Plane} {n m : ℤ}


variable {A}

structure Ends (A : BrayFold data U) (B : BrayFold data V)
    (δ : Plane → M) (v : ℝ) (K : Set M) (f : M → ℝ) : Prop where
  face : B.Face K f
  side : A.Invariant K
  even : A.EvenValue f
  endline : ∀ x : ℝ, |x| < 3/2 → δ (x,v) ∈ K

theorem Ends.hit {v : ℝ} (h : Ends A B δ v K f) (hb : A.Band δ) (x : ℝ) :
    A.run δ (x,v) ∈ A.folded ⁻¹' K := by
  obtain ⟨s,n,hx⟩ := Tile.cover (x,v)
  apply (h.side.port (hb.run_source hx)).mp
  rw [hb.run_port hx]
  exact h.endline _ hx

theorem rectangle [T2Space M] (hc : A.Compatible B) (hs : (U ∩ V).Nonempty)
    [CompactSpace (hc.lift hs).Double]
    (ha : F.Respects A true) (hb : F.Respects B false)
    (hδ : Stream F δ) (hd : A.Band δ)
    (hw : ∀ p : Plane, |p.1| < 3/2 → δ p ∈ closure V)
    (hK : Ends A B δ 0 K f) (hL : Ends A B δ 1 L g) (hdj : Disjoint K L) :
    NonpositiveOn (hc.lift hs).doubled Set.univ := by
  refine crossing (ha.cross hb hc hs) (hd.winding hδ ha) ?_
    (hK.face.lift hc hs hK.side hK.even) (hL.face.lift hc hs hL.side hL.even)
    (Set.disjoint_left.mpr (fun _ hk hl => Set.disjoint_left.mp hdj hk hl))
    (hK.hit hd) (hL.hit hd)
  intro p
  obtain ⟨s,n,hp⟩ := Tile.cover p
  rw [hc.side.close_port (hd.run_source hp),hd.run_port hp]
  exact hw _ hp

end JSPPenrose.FixedProfileJet.ExhaustionData.BrayFold
