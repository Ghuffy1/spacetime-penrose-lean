import JSPPenrose.BrayHalfRollForm

/-! Stability of a quadratic form comparison with a strictly positive
reserve on the function value and its differential. -/
noncomputable section
namespace JSPPenrose.BrayHalf.Rounding
open MeasureTheory Filter Set Metric Function
open scoped Topology ENNReal NNReal RealInnerProductSpace ContDiff
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
variable {a b c d s t r u : ℝ}

open FixedProfileJet.ExhaustionData AMOuter AMOuter.FoldBox CollarCoordinates
open scoped Matrix.Norms.Elementwise
variable {G A : TensorField} {x y : SpatialPoint} {φ : ℝ → ℝ} {i j k : SpatialIndex}
local notation "e₀" => spatialDirection 0
open FixedProfileJet.Exterior

def Comparison (g h m : CovariantTensor) (R S T δ : ℝ) (w : State) : Prop :=
  ∀ v : State, form g R v ≤ form h S v + δ * form m T (weighted w v)

variable {g h m : CovariantTensor} {R S T δ : ℝ} {w : State}

theorem Comparison.increase (hc : Comparison g h m R S T δ w)
    {S' : ℝ} (hS : S ≤ S') : Comparison g h m R S' T δ w :=
  fun v => (hc v).trans (add_le_add_left (form_mono h v hS) _)

theorem comparison_sphere
    (h₀ : ∀ v ∈ sphere (0:State) 1, form g R v ≤ form h S v + δ*form m T (weighted w v)) :
    Comparison g h m R S T δ w := by
  intro v
  by_cases hv : v = 0
  · have he := form_scale g R 0 (0:State)
    have hf := form_scale h S 0 (0:State)
    have hz := form_scale m T 0 (weighted w (0:State))
    rw [← weighted_scale] at hz
    simp only [zero_smul,zero_pow (by decide : 2 ≠ 0),zero_mul] at he hf hz
    rw [hv,he,hf,hz,mul_zero,add_zero]
  have hn := norm_pos_iff.mpr hv
  have hh : ‖v‖⁻¹ • v ∈ sphere (0:State) 1 := by
    rw [mem_sphere_zero_iff_norm,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hn),
      inv_mul_cancel₀ hn.ne']
  have he := h₀ _ hh
  rw [weighted_scale,form_scale,form_scale,form_scale] at he
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos (inv_pos.mpr hn))
  linarith only [he]

variable {X : Type*} [TopologicalSpace X] {L N M : X → CovariantTensor}
  {P Q Z : X → ℝ} {F : X → State} {p : X}


theorem comparison_eventually
    (hl : ContinuousAt L p) (hn : ContinuousAt N p) (hm : ContinuousAt M p)
    (hp : ContinuousAt P p) (hq : ContinuousAt Q p) (hz : ContinuousAt Z p)
    (hf : ContinuousAt F p) (h₁ : (L p).PosDef) (h₂ : (M p).PosDef)
    (he : N p = L p) (hle : P p ≤ Q p) (hZ : 0 < Z p)
    (hF : 0 < (F p).1) (hδ : 0 < δ) :
    ∀ᶠ x in 𝓝 p, Comparison (L x) (N x) (M x) (P x) (Q x) (Z x) δ (F x) := by
  refine (IsCompact.eventually_forall_of_forall_eventually
    (P:=fun x v => form (L x) (P x) v ≤ form (N x) (Q x) v + δ*form (M x) (Z x) (weighted (F x) v))
    (isCompact_sphere (0:State) 1) ?_).mono fun _ => comparison_sphere
  intro v hv
  have hv' : v ≠ 0 := by
    intro h
    simp [h] at hv
  have hc : ContinuousAt (Prod.fst : X × State → X) (p,v) := continuousAt_fst
  have hs : ContinuousAt (Prod.snd : X × State → State) (p,v) := continuousAt_snd
  have h₃ : (N p).PosDef := he.symm ▸ h₁
  have hA := form_cont (hl.comp hc) h₁.det_pos.ne' (hp.comp hc) hs
  have hB := form_cont (hn.comp hc) h₃.det_pos.ne' (hq.comp hc) hs
  have hC := form_cont (hm.comp hc) h₂.det_pos.ne' (hz.comp hc) (weighted_cont (hf.comp hc) hs)
  have hd : form (L p) (P p) v < form (N p) (Q p) v + δ*form (M p) (Z p) (weighted (F p) v) := by
    rw [he]
    exact (form_mono (L p) v hle).trans_lt (lt_add_of_pos_right _
      (mul_pos hδ (form_pos h₂ hZ (weighted_ne hF hv'))))
  exact (hA.eventually_lt (hB.add (continuousAt_const.mul hC)) hd).mono fun _ h => h.le
end JSPPenrose.BrayHalf.Rounding
