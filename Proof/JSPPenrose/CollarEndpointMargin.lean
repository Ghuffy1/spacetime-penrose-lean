module

public import JSPPenrose.CollarStrictDEC
public import Mathlib.Topology.Order.DenselyOrdered
public import Mathlib.Topology.Constructions

/-!
A fixed positive margin for continuous collar quantities passes from the
interior time interval to both endpoints of the actual compact product.
-/

@[expose] public section

namespace JSPPenrose.CollarConstraint

noncomputable section

open Set

variable {S : Type*} [TopologicalSpace S]

theorem continuous_margin_on_closed_interval
    (left right : ℝ) (hinterval : left < right)
    (first second : S × Set.Icc left right → ℝ)
    (hfirst : Continuous first) (hsecond : Continuous second) (margin : ℝ)
    (hinterior : ∀ point : S × Set.Icc left right,
      left < point.2.val → point.2.val < right → margin ≤ first point - second point) :
    ∀ point, margin ≤ first point - second point := by
  intro point
  let interiorTimes : Set (Set.Icc left right) := {time | left < time.val ∧ time.val < right}
  have hclosure : point.2 ∈ closure interiorTimes := by
    rw [closure_subtype]
    have himage : (Subtype.val : Set.Icc left right → ℝ) '' interiorTimes = Ioo left right := by
      ext time
      constructor
      · rintro ⟨value, hvalue, rfl⟩
        exact hvalue
      · intro htime
        exact ⟨⟨time, ⟨htime.1.le, htime.2.le⟩⟩, htime, rfl⟩
    rw [himage, closure_Ioo hinterval.ne]
    exact point.2.property
  have hclosed : IsClosed {time : Set.Icc left right |
      margin ≤ first (point.1, time) - second (point.1, time)} :=
    isClosed_le continuous_const
      ((hfirst.comp (continuous_const.prodMk continuous_id)).sub
        (hsecond.comp (continuous_const.prodMk continuous_id)))
  have hsubset : interiorTimes ⊆ {time : Set.Icc left right |
      margin ≤ first (point.1, time) - second (point.1, time)} := by
    intro time htime
    exact hinterior (point.1, time) htime.1 htime.2
  exact closure_minimal hsubset hclosed hclosure

theorem continuous_energy_margin_on_closed_interval
    (left right : ℝ) (hinterval : left < right)
    (energy momentumNormSquared : S × Set.Icc left right → ℝ)
    (henergy : Continuous energy) (hmomentum : Continuous momentumNormSquared)
    (margin : ℝ)
    (hinterior : ∀ point : S × Set.Icc left right,
      left < point.2.val → point.2.val < right →
        margin ≤ energy point - Real.sqrt (momentumNormSquared point)) :
    ∀ point, margin ≤ energy point - Real.sqrt (momentumNormSquared point) :=
  continuous_margin_on_closed_interval left right hinterval energy
    (Real.sqrt ∘ momentumNormSquared) henergy (Real.continuous_sqrt.comp hmomentum) margin hinterior

theorem strict_energy_on_closed_interval
    (left right : ℝ) (hinterval : left < right)
    (energy momentumNormSquared : S × Set.Icc left right → ℝ)
    (henergy : Continuous energy) (hmomentum : Continuous momentumNormSquared)
    (margin : ℝ) (hmargin : 0 < margin)
    (hinterior : ∀ point : S × Set.Icc left right,
      left < point.2.val → point.2.val < right →
        margin ≤ energy point - Real.sqrt (momentumNormSquared point)) :
    ∀ point, Real.sqrt (momentumNormSquared point) < energy point := by
  intro point
  have h := continuous_energy_margin_on_closed_interval left right hinterval energy momentumNormSquared
    henergy hmomentum margin hinterior point
  linarith only [h, hmargin]

end

end JSPPenrose.CollarConstraint
