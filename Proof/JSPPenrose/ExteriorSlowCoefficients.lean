import JSPPenrose.ExteriorSlowConnection
import JSPPenrose.ExteriorHeightState

/-! The shared principal matrices and the Christoffel contraction obey the same normalized derivative estimates as the field state. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace JSPPenrose.FixedProfileJet.Exterior
open Set Filter Metric Matrix Elliptic CoupledWarp AsymptoticEnd
open scoped Topology ContDiff RealInnerProductSpace Matrix.Norms.Elementwise

open EllipticPdes.Sobolev CompactFlatHessian

open Bornology
variable {d : SpatialPoint → ℝ} {D : Parameters} {U : Fields}

structure FieldRates (d : SpatialPoint → ℝ) (D : Parameters) (U : Fields) : Prop where
  solves : ∀ᶠ x in cocompact SpatialPoint, D.Solves U x
  state : CoefficientRate d U.state (flat 0)
  base : ∀ i j k, ConnectionRate d (partialD i (fun y => U.g y j k))

theorem FieldRates.C1 (h : FieldRates d D U) :
    ∀ᶠ x in cocompact SpatialPoint, ContDiffAt ℝ 1 (D.A U) x ∧
      ContDiffAt ℝ 1 (D.B U) x := by
  obtain ⟨ha,_,_,hb⟩ := coefficients_smooth D.n D.hn 0
  have hv := h.state.value.value
  filter_upwards [h.solves,hv.eventually ((ha.of_le (m:=1) (by simp)).eventually (by simp)),
    hv.eventually ((hb.of_le (m:=1) (by simp)).eventually (by simp))] with x hx hm hn
  exact ⟨hm.comp x hx.state_C1,hn.comp x hx.state_C1⟩

theorem FieldRates.principal (h : FieldRates d D U) :
    CoefficientRate d (D.A U) (mat D.n D.hn (flat 0)) :=
  h.state.map ((coefficients_smooth D.n D.hn 0).1.of_le (by simp))

theorem FieldRates.flux (h : FieldRates d D U) :
    CoefficientRate d (D.B U) (fluxMat D.n D.hn (flat 0)) :=
  h.state.map ((coefficients_smooth D.n D.hn 0).2.2.2.of_le (by simp))

theorem FieldRates.massive (h : FieldRates d D U) :
    CoefficientRate d (D.c U) (D.τ * mass D.n D.hn (flat 0)) :=
  h.state.map (T:=fun s => D.τ * mass D.n D.hn s) (contDiffAt_const.mul
    ((coefficients_smooth D.n D.hn 0).2.1.of_le (by simp)))

theorem FieldRates.inverse (h : FieldRates d D U) :
    CoefficientRate d (fun x => (U.g x)⁻¹) ((flat 0).1)⁻¹ :=
  h.state.map (T:=fun s => s.1⁻¹) ((inverse_at_flat 0).of_le (by simp))

theorem FieldRates.christoffel (h : FieldRates d D U) (k i j : SpatialIndex) :
    ConnectionRate d (fun x => gamma U.g x k i j) := gamma_rate h.inverse h.base k i j

theorem FieldRates.connection (h : FieldRates d D U) (j : SpatialIndex) :
    ConnectionRate d (fun x => Exterior.connection (D.A U) U.g x j) :=
  connection_rate h.principal h.inverse h.base j

theorem FieldRates.hess (h : FieldRates d D U) (i j : SpatialIndex) :
    SlowRate d (3/2) (fun x => Exterior.hess U.f x i j) := by
  have k : CoefficientRate d (partialD j U.f) 0 :=
    h.state.map (T:=fun s => s.2.2 j)
      ((contDiffAt_pi.mp (contDiffAt_snd.comp _ contDiffAt_snd)) j)
  exact k.scalar i

theorem FieldRates.grad_z (h : FieldRates d D U) (i : SpatialIndex) :
    SlowRate d (3/2) (partialD i U.z) :=
  (h.state.map (z_smooth.contDiffAt.of_le (m:=2) (by simp))).scalar i

end JSPPenrose.FixedProfileJet.Exterior
