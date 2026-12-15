import JSPPenrose.BrayHalfOpenCube
import JSPPenrose.BrayHalfCylinderModel

/-! A nonpositive test on a cubical truncation of a Euclidean end
and a spherical truncation of an exactly cylindrical end. -/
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

local instance BrayHalfTwoEndTestMeas : MeasurableSpace M := borel M
local instance BrayHalfTwoEndTestBorel : BorelSpace M := ⟨rfl⟩

local notation "I₃" => (𝓡∂ 3)
open JSPPenrose.BrayHalf.Rectangle
variable {a b r R T : ℝ} {c d : SmoothCoordinateChart M}
open FixedProfileJet.Exterior
local notation "E₃" => 𝓘(ℝ, SpatialPoint)
variable {x y z : SpatialPoint} {i j k : Fin 3}


theorem two_end_test [T2Space M] [SigmaCompactSpace M]
    (hi : ∀ x : M, (I₃).IsInteriorPoint x)
    (P : Portal c r) (Q : Portal d R) (h : Axis.Flat data c r)
    (k : Inversion.Cylinder data d R a)
    (hd : Disjoint (chartOuterTail c r) (chartOuterTail d R))
    (ht : 6*r < T) (hb : 6*R < b)
    (hc : IsCompact (chartOuterTail c (3*T) ∪ chartOuterTail d b)ᶜ) :
    NonpositiveOn data (cube c T ∩ ballSide d b) := by
  let S := Inversion.wall Q k hb
  let A := Axis.wall P h ht
  have hv (p : M) (hp : p ∈ chartOuterTail c r) : S.v p = 0 :=
    Q.value_zero (Set.disjoint_left.mp hd hp) _
  have ha (i : Fin 3) : (A i).Apart S := by
    intro p
    by_cases hp : p ∈ chartOuterTail c r
    · exact Or.inr (hv p hp)
    exact Or.inl (P.value_zero hp _)
  let H := (ha 1).join
  let s := Axis.strip P h ht
  have hq (p : Plane) : S.v (s.path p) = 0 :=
    hv _ (tail_mono c (by linarith only [P.positive] : r ≤ 2*r) (Axis.path_mem P ht p))
  let s' := s.join (ha 1) hq
  have hp (i j : Fin 3) (he : i ≠ j) : (A i).Pair (A j) := Axis.pair P h ht he
  have hm (i : Fin 3) (he : (1:Fin 3) ≠ i) : H.Pair (A i) :=
    (ha 1).pair_join (hp _ _ he) (ha i).pair.symm
  have he (i : Fin 3) : (A i).side = slab c T i := Axis.side P h ht i
  have he' : H.side = slab c T 1 ∩ ballSide d b := by
    rw [show H.side = (A 1).side ∩ S.side from (ha 1).side,he]
    exact congrArg (fun s => slab c T 1 ∩ s) (Inversion.side Q k hb)
  have hs : IsCompact (closure H.side ∩ (closure (A 0).side ∩ closure (A 2).side)) := by
    rw [he',he,he]
    exact compact_cube (by linarith only [P.positive,ht]) hc
  have hv' : NonpositiveOn data (H.side ∩ ((A 0).side ∩ (A 2).side)) :=
    s'.nonpositive hi (hm _ (by decide)) (hm _ (by decide)) (hp _ _ (by decide)) hs
  rw [he',he,he] at hv'
  rw [cube_eq]
  rwa [show slab c T 1 ∩ (slab c T 0 ∩ slab c T 2) ∩ ballSide d b =
      slab c T 1 ∩ ballSide d b ∩ (slab c T 0 ∩ slab c T 2) by
    rw [inter_right_comm]]

end JSPPenrose.FixedProfileJet.ExhaustionData.BrayFold
