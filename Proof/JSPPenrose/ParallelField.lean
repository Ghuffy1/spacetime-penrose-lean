import JSPPenrose.ParallelSum

/-! Smooth extension of a tangent vector with zero covariant derivative at the chosen point, including at the boundary. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.Moments
open Separation SmoothInitialData SmoothFlow FiberBundle Module Twist

variable {X : Type*} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
  {d : SmoothInitialData X} {R : Potentials d}
  {x y : X} {V W : SpatialVectorField X} {f g w : X → ℝ}
attribute [local instance] Separation.cutMeasurable Separation.cutBorel
local notation "δ" => mvfderiv (I := 𝓡∂ 3)
local notation "C∞" => ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞

variable {e : AsymptoticEnd X} {M : Separation.State (Slots d)}
open Normalization

namespace Parallel
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 110000
open ContinuousLinearMap
variable {ι : Type*} [Fintype ι] {u v : SpatialTangent x} {U Z : SpatialVectorField X}

structure Flat (d : SmoothInitialData X) (x : X) (V : SpatialVectorField X) : Prop where
  reg : Regular V
  jet : d.connection V x = 0

lemma extend (d : SmoothInitialData X) (v : SpatialTangent x) :
    ∃ V : SpatialVectorField X, Flat d x V ∧ V x = v := by
  obtain ⟨V,hV,hx⟩ := through_vector v
  obtain ⟨P⟩ := Local.window x
  have hh := P.near.self_of_nhds
  let a : SpatialIndex → X → ℝ := fun i => P.slot i - fun _ => P.slot i x
  have ha (i) : C∞ (a i) := (P.slot_reg i).sub contMDiff_const
  have haz (i) : a i x = 0 := sub_self _
  have haj (i) : δ (a i) x = δ (P.slot i) x := by
    rw [show a i = P.slot i - (fun _ => P.slot i x) from rfl,
      mvfderiv_sub ((P.slot_reg i _).mdifferentiableAt (by simp)) mdifferentiableAt_const,
      mvfderiv_const,sub_zero]
  choose B hB hval using fun i => through_vector (d.connection V x (P.field i x))
  let Z := fun i => a i • B i
  have hZ (i) : Regular (Z i) := fun y => (ha i y).smul_section (hB i y)
  have hZ' := regular_sum _ hZ
  refine ⟨V - ∑ i, Z i,⟨fun y => (hV y).sub_section (hZ' y),?_⟩,?_⟩
  · rw [d.connection_sub ((hV _).mdifferentiableAt (by simp)) ((hZ' _).mdifferentiableAt (by simp))]
    apply sub_eq_zero.mpr
    apply ContinuousLinearMap.ext
    intro u
    rw [connection_sum d _ hZ]
    have hs : ∀ i, d.connection (Z i) x u = δ (P.slot i) x u • d.connection V x (P.field i x) := by
      intro i
      rw [show Z i = a i • B i from rfl,product d (ha i) (hB i),haz,haj,hval,zero_smul,zero_add]
    simp only [hs,← map_smul,← map_sum,hh.frame]
  have hz (i) : Z i x = 0 := by
    change a i x • B i x = _
    rw [haz,zero_smul]
  simp only [Pi.sub_apply,Finset.sum_apply,hz,hx,Finset.sum_const_zero,sub_zero]

end Parallel
end Robinson.Moments

end JSPPenrose.FixedProfileJet.ExhaustionData
