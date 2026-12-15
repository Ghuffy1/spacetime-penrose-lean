import JSPPenrose.BrayHalfWallPair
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

local instance BrayHalfWallStripMeas : MeasurableSpace M := borel M
local instance BrayHalfWallStripBorel : BorelSpace M := ⟨rfl⟩

local notation "I₃" => (𝓡∂ 3)
open JSPPenrose.BrayHalf.Rectangle
variable {a b r R T : ℝ} {c d : SmoothCoordinateChart M}

namespace Wall
variable {A B C : Wall data}


structure Strip (A B C : Wall data) where
  path : Plane → M
  continuous : Continuous path
  first : ∀ p, path p ∈ A.side
  second : ∀ p, B.v (path p) = p.1
  third : ∀ p, |C.v (path p)| ≤ 1
  bottom : ∀ x : ℝ, C.v (path (x,0)) = -1
  top : ∀ x : ℝ, C.v (path (x,1)) = 1
  center : C.v (path (0,1/2)) = 0
  reflect : ∀ x : Plane, wallBand x.1 → path (turn x.1,x.2) = B.R (path x)

theorem Strip.nonempty (h : Strip A B C) : (A.side ∩ (B.side ∩ C.side)).Nonempty := by
  refine ⟨h.path (0,1/2),h.first _,?_,?_⟩
  · change |B.v _| < 1
    rw [h.second]
    norm_num
  change |C.v _| < 1
  rw [h.center]
  norm_num


theorem Strip.band (h : Strip A B C)
    (hi : ∀ p : M, (I₃).IsInteriorPoint p) (hs : B.side.Nonempty) :
    (B.fold hi hs).Band h.path := by
  refine ⟨fun _ _ => h.continuous.continuousAt,fun x hx => ?_,?_⟩
  · exact fold_mem hi hs (by rw [h.second]; exact hx)
  intro x y hx hy he ha
  have hl := abs_lt.mp hx
  have hr := abs_lt.mp hy
  have hm : wallBand x.1 := by
    refine ⟨?_,hx⟩
    rcases ha with h₁|h₁
    · exact lt_of_lt_of_le (by linarith : 1/2 < x.1) (le_abs_self _)
    exact lt_of_lt_of_le (by linarith : 1/2 < -x.1) (neg_le_abs _)
  have hn : wallBand y.1 := by
    refine ⟨?_,hy⟩
    rcases ha with h₁|h₁
    · exact lt_of_lt_of_le (by linarith : 1/2 < y.1) (le_abs_self _)
    exact lt_of_lt_of_le (by linarith : 1/2 < -y.1) (neg_le_abs _)
  refine ⟨?_,?_⟩
  · change wallBand (B.v _)
    rw [h.second]
    exact hm
  have hh : y = (turn x.1,x.2) := Prod.ext (hm.turn_right hn ha) he.symm
  rw [hh]
  exact h.reflect x hm

theorem Strip.nonpositive [T2Space M] [SigmaCompactSpace M] (h : Strip A B C)
    (hi : ∀ p : M, (I₃).IsInteriorPoint p) (hab : A.Pair B) (hac : A.Pair C)
    (hbc : B.Pair C) (hc : IsCompact (closure A.side ∩ (closure B.side ∩ closure C.side))) :
    NonpositiveOn data (A.side ∩ (B.side ∩ C.side)) := by
  obtain ⟨p,hp,hq,hr⟩ := h.nonempty
  have ha : A.side.Nonempty := ⟨p,hp⟩
  have hb : B.side.Nonempty := ⟨p,hq⟩
  have ht : C.side.Nonempty := ⟨p,hr⟩
  let P : Box data A.side B.side C.side := ⟨A.fold hi ha,B.fold hi hb,C.fold hi ht,
    hab.compatible hi ha hb,hac.compatible hi ha ht,hbc.compatible hi hb ht,h.nonempty,hc⟩
  have hh : P.Crossing (Potential.direct B.smooth) h.path := by
    refine ⟨hab.left.respects hi ha,B.respects hi hb,hbc.right.respects hi ht,?_,
      h.band hi hb,fun x _ => h.first x,fun x _ => (C.closed_side hi).mpr (h.third x)⟩
    intro x _
    refine ⟨0,Eventually.of_forall fun y => ?_⟩
    rw [zero_add]
    exact h.second y
  have he (a v : ℝ) (he' : |a| = 1) (hx : ∀ x : ℝ, C.v (h.path (x,v)) = a) :
      P.Edge h.path v (C.face a) (fun p => C.v p - a) :=
    ⟨⟨C.end_face hi ht he',hbc.left.face hi hb a,hbc.left.even hi hb a,
      fun x _ => hx x⟩,hac.left.face hi ha a,hac.left.even hi ha a⟩
  refine P.nonpositive hi (A.null hi) (B.null hi) (C.null hi) hh
    (he _ _ (by norm_num) h.bottom) (he _ _ (by norm_num) h.top) ?_
  exact Set.disjoint_left.mpr fun _ (hx : C.v _ = -1) (hy : C.v _ = 1) => by linarith

end Wall

end JSPPenrose.FixedProfileJet.ExhaustionData.BrayFold
