import JSPPenrose.BlendMarginInequality

/-! Uniform little-oh bounds for the nonlinear errors and linearized momentum and energy mismatches. -/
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

theorem scaled_small {f : T × E → ℝ} (h : f =O[windowFilter l] (fun t => B t.1))
    (hb : Tendsto (fun t => R t * B t) l (𝓝 0)) :
    Tendsto (fun t : T × E => R t.1 * f t) (windowFilter l) (𝓝 0) :=
  ((isBigO_refl (fun t : T × E => R t.1) _).mul h).trans_tendsto (hb.comp tendsto_fst)

theorem deviation_limit {U V : T → Field} (hu : ShellField B window 2 U)
    (hv : ShellField B window 1 V) (su : ∀ t, Symmetric (U t)) (sv : ∀ t, Symmetric (V t))
    (hb : Tendsto B l (𝓝 0)) (hs : Tendsto (fun t => R t * sqScale B t) l (𝓝 0)) :
    Tendsto (fun t : T × E => R t.1 * deviation (U t.1) (V t.1) t.2)
      (windowFilter l) (𝓝 0) := by
  have he := (near_window hb hu hv su sv).margin_expansion.error
  apply scaled_small (B := sqScale B) _ hs
  apply (order_abs he).congr _ (fun _ => rfl)
  intro t
  simp only [deviation,flat_restored (hu.regular _)]

variable (d : LinearRepair R B (A-G) (H-L))

theorem ScaledPair.scalar_loss (p : ScaledPair R B A G H L) (hr : Tendsto R l atTop) :
    Tendsto (fun t : T × E => R t.1 * scalarLoss (zoom (R t.1) 1 A)
      (zoom (R t.1) 1 G) (d.blendedMetric t.1) t.2) (windowFilter l) (𝓝 0) :=
  scaled_small (B := d.err) (order_abs (order_window (p.linear_energy d 0).bound))
    (d.decay l hr)

theorem ScaledPair.vector_loss (p : ScaledPair R B A G H L) (hr : Tendsto R l atTop) :
    Tendsto (fun t : T × E => R t.1 * vectorLoss (zoom (R t.1) (R t.1) H)
      (zoom (R t.1) (R t.1) L) (d.blendedTensor t.1) t.2) (windowFilter l) (𝓝 0) := by
  apply scaled_small (B := d.err) _ (d.decay l hr)
  unfold vectorLoss
  apply order_euclidean
  intro i
  exact order_window (p.linear_momentum d i 0).bound

end JSPPenrose.RestCorrection
