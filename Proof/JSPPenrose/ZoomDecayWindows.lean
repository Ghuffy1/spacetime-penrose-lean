import JSPPenrose.ZoomDecayEstimate

/-! The metric and second fundamental form on every sufficiently large window. -/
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

variable {T : Type*} {B : T → ℝ}

variable {R : T → ℝ} {A G H L : Field}

variable {a σ : ℝ}

theorem metric_windows (h : Regular A) (hd : TensorDecay 2 σ (toTensor A))
    (ha : 0 ≤ a) (haσ : a ≤ σ) :
    ∃ r : ℝ, 1 ≤ r ∧ ∀ {U : Type} (ρ : U → ℝ), (∀ t, r < ρ t) →
      ShellField (powerRate ρ a) window 2 (fun t => zoom (ρ t) 1 A) := by
  obtain ⟨r,hr,hb⟩ := zoom_estimates (by decide) h hd ha
  refine ⟨r,hr,?_⟩
  intro U ρ hρ i j
  refine ⟨fun t => h.zoomed (ρ t) 1 i j, ?_, fun k => ?_⟩
  · unfold zoom
    simpa only [coordinatePartial,pow_zero] using
      hb ρ hρ 0 (by decide) ![] i j 0 (by simpa using haσ)
  have hp : ∀ t, ∂ₑ k (zoom (ρ t) 1 A i j) =
      fun x => ρ t * ∂ₑ k (A i j) (ρ t • x) := fun t => by
    unfold zoom
    simpa only [one_mul] using part_zoom (h i j) k (ρ t) 1
  simp_rw [hp]
  have hs : ∀ t, ContDiff ℝ ∞ (fun x => ρ t * ∂ₑ k (A i j) (ρ t • x)) :=
    fun t => (hp t) ▸ smooth_partial (h.zoomed (ρ t) 1 i j) k
  refine ⟨hs, ?_, fun l => ⟨fun t => smooth_partial (hs t) l,?_⟩⟩
  · simpa only [coordinatePartial,pow_one,Matrix.cons_val_zero] using
      hb ρ hρ 1 (by decide) ![k] i j 1 (by simpa using haσ)
  · simp_rw [part_zoom (smooth_partial (h i j) k)]
    simpa only [coordinatePartial,sq,Matrix.cons_val_zero,Fin.tail,Fin.succ_zero_eq_one,
      Matrix.cons_val_one] using hb ρ hρ 2 (by decide) ![l,k] i j 2 (by simpa using haσ)

theorem tensor_windows (h : Regular H) (hd : TensorDecay 1 (σ + 1) (toTensor H))
    (ha : 0 ≤ a) (haσ : a ≤ σ) :
    ∃ r : ℝ, 1 ≤ r ∧ ∀ {U : Type} (ρ : U → ℝ), (∀ t, r < ρ t) →
      ShellField (powerRate ρ a) window 1 (fun t => zoom (ρ t) (ρ t) H) := by
  obtain ⟨r,hr,hb⟩ := zoom_estimates (by decide) h hd ha
  refine ⟨r,hr,?_⟩
  intro U ρ hρ i j
  refine ⟨fun t => h.zoomed (ρ t) (ρ t) i j, ?_,
    fun k => ⟨fun t => smooth_partial (h.zoomed (ρ t) (ρ t) i j) k, ?_⟩⟩
  · unfold zoom
    simpa only [coordinatePartial,pow_one] using
      hb ρ hρ 0 (by decide) ![] i j 1 (by norm_num; linarith)
  · unfold zoom
    simp only [part_zoom (h i j)]
    simpa only [coordinatePartial,sq,Matrix.cons_val_zero] using
      hb ρ hρ 1 (by decide) ![k] i j 2 (by norm_num; linarith)

end JSPPenrose.RestCorrection
