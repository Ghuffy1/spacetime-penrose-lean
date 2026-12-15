import JSPPenrose.OrbitMaximum

/-! The positive region has compact lapse slabs and strict upper bound by the maximum principle. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson
open SmoothInitialData SmoothFlow FiberBundle ContinuousLinearMap

variable {X M : Type*} [TopologicalSpace X] [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  {y : M} {d : SmoothInitialData X} {g : SmoothInitialData M} {i : M → X}
  {U V W : SpatialVectorField X}

set_option maxHeartbeats 450000

open Twist LocalMetric
local notation "δ" => mvfderiv (I := 𝓡∂ 3)
local notation "φ" => mfderiv (𝓡∂ 3) (𝓡∂ 3) i


variable [T2Space M] [T2Space X] [ConnectedSpace X] {R : Potentials d}
namespace Orbit


structure Region (g : SmoothInitialData M) (R : Potentials d) (i : M → X)
    extends Preserves g d i where
  openMap : Topology.IsOpenEmbedding i
  r : X → M
  inverse : Function.LeftInverse r i
  r_reg : ∀ y, ContMDiffAt (𝓡∂ 3) (𝓡∂ 3) ∞ r (i y)
  inside : ∀ y : M, (𝓡∂ 3).IsInteriorPoint y
  image : Set.range i = {x | 0 < R.N x}
  limit : Tendsto R.N (cocompact X) (𝓝 1)
  small : ∃ x, R.N x < 1
  vacuum : Timelike (toPreserves.potentials R)

namespace Region
variable (B : Region g R i)

def A : Potentials g := B.toPreserves.potentials R

include B

omit [T2Space M] [T2Space X] [ConnectedSpace X] in
lemma sq (y : M) : L B.A y ^ 2 = R.N (i y) :=
  (L_sq B.vacuum y).trans (B.toPreserves.norm R y)

omit [T2Space M] [T2Space X] [ConnectedSpace X] in
lemma max_flat (x : X) (hn : 0 < R.N x) (hm : ∀ z, R.N z ≤ R.N x) :
    ∀ᶠ z in 𝓝 x, R.N z = R.N x := by
  have hx : x ∈ Set.range i := by rw [B.image]; exact hn
  obtain ⟨y,rfl⟩ := hx
  have he : ∀ z, L B.A z ≤ L B.A y := by
    intro z
    have h : L B.A z ^ 2 ≤ L B.A y ^ 2 := by rw [B.sq,B.sq]; exact hm _
    exact le_of_sq_le_sq h (L_pos B.vacuum y).le
  have hf := (metric B.vacuum).eventually_eq_at_interior_maximum
    (L B.A) (L_reg B.vacuum) (fun z _ => (harmonic B.vacuum z).ge) y (B.inside y) he
  rw [← B.openMap.map_nhds_eq y,eventually_map]
  filter_upwards [hf] with z hz
  rw [← B.sq,← B.sq,hz]

omit [T2Space M] [T2Space X] in
lemma below (x : X) : R.N x < 1 :=
  upper R.regular.continuous B.limit B.small B.max_flat x

omit [T2Space M] [T2Space X] in
lemma below_L (y : M) : L B.A y < 1 := by
  have hh := B.below (i y)
  rw [← B.sq] at hh
  nlinarith

omit [T2Space M] [T2Space X] [ConnectedSpace X] in
lemma slabs (a b : ℝ) (ha : 0 < a) (hb : b < 1) :
    IsCompact ((fun y => L B.A y ^ 2) ⁻¹' Icc a b) := by
  rw [B.openMap.isEmbedding.isCompact_iff]
  have he : (fun y => L B.A y ^ 2) = R.N ∘ i := funext B.sq
  rw [he,preimage_comp,image_preimage_eq_inter_range,B.image,inter_eq_left.mpr]
  · exact compact_slab R.regular.continuous B.limit hb
  · exact fun _ h => ha.trans_le h.1

omit B in
def model (B : Region g R i) : Static M where
  h := metric B.vacuum
  L := L B.A
  regular := L_reg B.vacuum
  positive := L_pos B.vacuum
  below := B.below_L
  harmonic := harmonic B.vacuum
  static y := static B.vacuum (B.inside y)
  inside := B.inside
  slabs := B.slabs

end Region
end Orbit
end Robinson
end JSPPenrose.FixedProfileJet.ExhaustionData
