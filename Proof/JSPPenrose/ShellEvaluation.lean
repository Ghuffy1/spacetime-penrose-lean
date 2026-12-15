import JSPPenrose.ConstraintMarginOrder

/-! Restoring the Euclidean metric and evaluating the estimates uniformly on the fixed window. -/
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

variable {T : Type*} {l : Filter T} {b : T → ℝ}

def unitField : Field := fun i j _ => (1:CovariantTensor) i j

def restore (A : Field) : Field := unitField + A

theorem unit_regular : Regular unitField := fun _ _ => contDiff_const

theorem restored_regular {A : Field} (ha : Regular A) : Regular (restore A) :=
  unit_regular.plus ha

theorem restored_symmetric {A : Field} (ha : Symmetric A) : Symmetric (restore A) := by
  have h : Symmetric unitField := by
    intro i j
    funext x
    simp [unitField,Matrix.one_apply,eq_comm]
  exact h.plus ha

theorem restore_deriv {A : Field} (ha : Regular A) (k i j : I) :
    ∂ₑ k (restore A i j) = ∂ₑ k (A i j) := by
  funext x
  change ∂ₑ k (fun y => (1:CovariantTensor) i j + A i j y) x = _
  rw [part_add contDiff_const (ha i j),partialDerivative_const,zero_add]

theorem scalar_restored {A : Field} (ha : Regular A) : linearScalar (restore A) = linearScalar A := by
  funext x
  rw [flat_linear_scalar (restored_regular ha),flat_linear_scalar ha]
  simp_rw [restore_deriv ha]

theorem flat_restored {A : Field} (ha : Regular A) (H : Field) :
    flatMargin (restore A) H = flatMargin A H := by
  funext x
  simp only [flatMargin,scalar_restored ha]

abbrev windowFilter (l : Filter T) := l ×ˢ 𝓟 window

theorem on_window {u : T → E → ℝ} (h : EstimateOn b window u) :
    (fun t : T × E => u t.1 t.2) =O[windowFilter l] fun t => b t.1 := by
  obtain ⟨C,_,hc⟩ := h
  apply IsBigO.of_bound C
  apply eventually_prod_principal_iff.mpr
  exact Eventually.of_forall fun t x hx => by simpa using hc t ⟨x,hx⟩

theorem order_window {u : T → E → ℝ} (h : Estimate b u) :
    (fun t : T × E => u t.1 t.2) =O[windowFilter l] fun t => b t.1 :=
  on_window (u := u) (h.comp Subtype.val)

theorem near_window {G K : T → Field} (hb : Tendsto b l (𝓝 0))
    (hg : ShellField b window 2 G) (hk : ShellField b window 1 K)
    (sg : ∀ t, Symmetric (G t)) (sk : ∀ t, Symmetric (K t)) :
    NearFlat (windowFilter l) (fun t => b t.1) (fun t => restore (G t.1))
      (fun t => K t.1) Prod.snd := by
  refine ⟨hb.comp tendsto_fst,fun t => restored_regular (hg.regular t.1),
    fun t => hk.regular t.1,fun t => restored_symmetric (sg t.1),fun t => sk t.1,?_,?_,?_,?_,?_⟩
  · intro i j
    exact (on_window (l := l) (hg i j).bound).congr
      (fun _ => by simp [restore,unitField]) (fun _ => rfl)
  · intro a i j
    simp_rw [restore_deriv (hg.regular _)]
    exact on_window ((hg i j).part a).bound
  · intro a k i j
    simp_rw [restore_deriv (hg.regular _)]
    exact on_window (((hg i j).part k).part a).bound
  · exact fun i j => on_window (hk i j).bound
  · exact fun a i j => on_window ((hk i j).part a).bound

end JSPPenrose.RestCorrection
