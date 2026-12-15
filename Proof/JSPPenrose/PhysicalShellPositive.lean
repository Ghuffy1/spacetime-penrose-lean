import JSPPenrose.ShellPositive

/-! Eventual positive definiteness and Euclidean comparison for the physical splice on the full transition annulus. -/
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

variable {l : Filter T}

variable (d : LinearRepair R B (A-G) (H-L))

theorem ShellField.metric_error {U : T → Field} (h : ShellField B window 2 U)
    (hb : Tendsto B l (𝓝 0)) :
    Tendsto (fun t : T × E => matrixError (toTensor (restore (U t.1)) t.2))
      (windowFilter l) (𝓝 0) := by
  have he (i j : I) : (fun t : T × E =>
      toTensor (restore (U t.1)) t.2 i j - (1:CovariantTensor) i j)
      =O[windowFilter l] fun t => B t.1 := by
    apply (on_window (l := l) (h i j).bound).congr _ (fun _ => rfl)
    intro t
    simp [toTensor,restore,unitField]
  exact (order_sum (s := Finset.univ) fun i => order_sum (s := Finset.univ) fun j =>
    order_abs (he i j)).trans_tendsto (hb.comp tendsto_fst)

theorem ScaledPair.small_matrix (p : ScaledPair R B A G H L) (hr : Tendsto R l atTop)
    (hb : Tendsto B l (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in l, ∀ z : E, R t ≤ ‖z‖ → ‖z‖ ≤ 4 * R t →
      matrixError (toTensor (d.physicalMetric t) z) < ε := by
  have he : ∀ᶠ t : T × E in windowFilter l,
      matrixError (toTensor (restore (d.blendedMetric t.1)) t.2) < ε :=
    ((p.metric_bounds d).metric_error hb).eventually (gt_mem_nhds hε)
  filter_upwards [eventually_prod_principal_iff.mp he,hr.eventually (eventually_gt_atTop 0)]
    with t ht hrt
  intro z hz hw
  rw [LinearRepair.physicalMetric,zoom_one]
  exact ht _ (scaled_position hrt hz hw)

theorem ScaledPair.physical_positive (p : ScaledPair R B A G H L) (sa : Symmetric A)
    (sg : Symmetric G) (hr : Tendsto R l atTop) (hb : Tendsto B l (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in l, ∀ z : E, R t ≤ ‖z‖ → ‖z‖ ≤ 4 * R t →
      (toTensor (d.physicalMetric t) z).PosDef ∧
      ∀ v : E, (1-ε)*‖v‖^2 ≤ normForm (toTensor (d.physicalMetric t) z) v ∧
        normForm (toTensor (d.physicalMetric t) z) v ≤ (1+ε)*‖v‖^2 := by
  filter_upwards [p.small_matrix d hr hb (lt_min hε zero_lt_one)] with t ht
  intro z hz hw
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp (ht z hz hw)
  have he : Symmetric (d.physicalMetric t) :=
    (restored_symmetric (d.sym_metric sa sg t)).zoomed _ _
  exact ⟨positive_of_error (fun i j => congrFun (he i j) z) h₂,error_comparison h₁.le⟩

end JSPPenrose.RestCorrection
