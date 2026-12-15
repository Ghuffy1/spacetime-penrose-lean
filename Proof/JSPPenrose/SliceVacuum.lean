import JSPPenrose.WorldTrace

/-! Zero ADM constraint densities from a Ricci-flat ambient curvature tensor. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 360000
namespace JSPPenrose.RestCorrection
open MeasureTheory Filter Set Metric Asymptotics
open scoped RealInnerProductSpace Matrix.Norms.Elementwise
open scoped Topology ContDiff ENNReal NNReal

local notation "E" => SpatialPoint
local notation "I" => SpatialIndex
local notation "∂ₑ" => partialDerivative

local notation "V" => World
local notation "∂ᵥ" => spacePart

variable {F : SliceFrame} {x : E}

variable {R : V → V → V → V}

structure RicciFlat (R : V → V → V → V) : Prop where
  linear : ∀ w z, ∃ L : V →ₗ[ℝ] V, ∀ v, R v w z = L v
  anti : ∀ v w z, R v w z = -R w v z
  skew : ∀ v w z u, lor (R v w z) u + lor (R v w u) z = 0
  vacuum : ∀ w z, worldTrace (fun v => R v w z) = 0

def CommutesAt (F : SliceFrame) (x : E) (R : V → V → V → V) : Prop :=
  ∀ i j k, F.curvature i j k x = R (F.tangent i x) (F.tangent j x) (F.tangent k x)

theorem RicciFlat.project (h : RicciFlat R) (b : SliceBasis F x) (w z : V) :
    (∑ i, F.component x (R (F.tangent i x) w z) i) =
      lor (R (F.normal x) w z) (F.normal x) := by
  obtain ⟨L,hL⟩ := h.linear w z
  have ht := h.vacuum w z
  simp only [hL] at ht ⊢
  rw [b.trace] at ht
  linarith

theorem RicciFlat.repeated (h : RicciFlat R) (u v w : V) : lor (R u v w) w = 0 := by
  linarith only [h.skew u v w w]

theorem RicciFlat.mixed_zero (h : RicciFlat R) (b : SliceBasis F x) (c : CommutesAt F x R)
    (i : I) : F.mixed x i = 0 := by
  have ht := h.project b (F.tangent i x) (F.normal x)
  rw [h.repeated] at ht
  rw [SliceFrame.mixed,← ht]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun j _ => ?_
  rw [c a i j]
  congr 1
  linarith only [h.skew (F.tangent a x) (F.tangent i x) (F.tangent j x) (F.normal x)]

theorem RicciFlat.pair (h : RicciFlat R) (v w u : V) :
    lor (R v w u) v = lor (R w v v) u := by
  have he := h.skew w v u v
  rw [h.anti v w u,← neg_one_smul ℝ,lor_smul]
  linarith

theorem RicciFlat.contraction (h : RicciFlat R) (b : SliceBasis F x) (c : CommutesAt F x R)
    (k j : I) : F.contracted x k j =
    lor (R (F.tangent j x) (F.normal x) (F.normal x)) (F.tangent k x) := by
  unfold SliceFrame.contracted
  simp_rw [c _ _ _,h.project b,h.pair]

theorem RicciFlat.total_zero (h : RicciFlat R) (b : SliceBasis F x) (c : CommutesAt F x R) :
    F.total x = 0 := by
  have ht := h.project b (F.normal x) (F.normal x)
  rw [h.repeated] at ht
  rw [SliceFrame.total,Finset.sum_comm,← ht]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  rw [h.contraction b c,b.inv_symm]

theorem RegularSlice.vacuum (hr : RegularSlice F x) (h : RicciFlat R) (c : CommutesAt F x R) :
    energyDensity F.metric F.form x = 0 ∧ ∀ i, momentumDensity F.metric F.form x i = 0 := by
  have he := h.total_zero hr.here.toSliceBasis c
  rw [hr.gauss_scalar] at he
  refine ⟨by linarith,fun i => ?_⟩
  rw [← hr.codazzi]
  exact h.mixed_zero hr.here.toSliceBasis c i

end JSPPenrose.RestCorrection
