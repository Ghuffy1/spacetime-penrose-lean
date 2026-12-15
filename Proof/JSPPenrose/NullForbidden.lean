import JSPPenrose.NullPriceSpace

/-! A nonnegative ADM support functional cannot decrease along any strictly feasible variation at its zero. -/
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

variable {e : AsymptoticEnd X}
open Normalization RestCorrection
open scoped RealInnerProductSpace
namespace Velocity.Mixed
open Directions Feasible Parallel FarField Bornology
local notation "E" => SpatialPoint
local notation "𝓕" => cocompact SpatialPoint
local notation "χ" => e.chart.symm
local notation "𝐶" => e.toSmoothCoordinateChart
variable {A L A' L' : Operator X} {V₁ V₂ : SpatialVectorField X}
    {p p' : E} {Z : Dyads X} {k : ℝ}

open Directions.Conformal
variable {u : X → ℝ} {P : Potential e d} {a b a' b' : ℝ}
    {φ ψ φ' ψ' : Slots d → ℝ}

variable (B : Bulk e d P.forcing) (F : ScalarPart P u)
open Asymptotics AsymptoticEnd

namespace Light
variable (v : SpatialPoint)
open SchwarzschildGraph

variable [ConnectedSpace X] {q : ADMCharges (e.metricInCoordinates d) (e.tensorInCoordinates d)}

omit [ConnectedSpace X] [T2Space X] in
lemma nonnegative (hv : ‖v‖ ≤ 1) (hm : ‖q.momentum‖ ≤ q.energy) :
    0 ≤ q.energy + ⟪-v,q.momentum⟫ := by
  have h := (real_inner_le_norm v q.momentum).trans
    ((mul_le_of_le_one_left (norm_nonneg q.momentum) hv).trans hm)
  rw [inner_neg_left]
  linarith

theorem forbidden (P : Potential e d) (hu : Scalar e u coulomb)
    (hc : d.IsComplete) (hd : e.HasRequiredDecay d) (hi : d.HasIntegrableConstraints)
    (hk : e.compactSet.Nonempty) (he : d.SatisfiesDominantEnergyCondition)
    (hv : ‖v‖ ≤ 1) (hz : q.energy + ⟪-v,q.momentum⟫ = 0)
    (hpos : NullEnd.ChargesPositive e) :
    Forbidden (variations P u v) := by
  rintro _ ⟨B,F,rfl⟩ ⟨ε,hε,hval⟩
  have ha : Positive (B.slot + F.slot) := ⟨ε,hε,fun z => hval (.inl z)⟩
  have hr : ε ≤ 0 - 16*Real.pi*rate B F v := hval (.inr (.inr ()))
  obtain ⟨Z,hZ⟩ := Dyads.build hd B.impulse
  have hm := follows B F hd hk hu hZ
  have h₁ : ConstraintChange (path B F) P.forcing (B.slot + F.slot) :=
    Conformal.combined F.smooth F.bounded B.good (Polynomial.tensor_jet B.good.toFields)
      B.relates F.relates P.forcing_pos he
  have h₂ : TailStrict (path B F) (B.slot + F.slot) :=
    FarField.tail hZ P hu hd hk he hm (by rw [Pi.add_apply,B.limit,F.limit,zero_add])
  obtain ⟨s,hs,ha',hC,hD,hI,Q,hE,hP⟩ :=
    (Eventually.and (show ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < s from self_mem_nhdsWithin)
      ((h₁.global h₂ P.forcing_pos ha he).and
        (FarField.admissible_linear hZ P hu hc hd hi hk q hm))).exists
  have h := nonnegative v hv (hpos _ Q hC hD hI (fun x => (ha' x).le))
  rw [hE,hP,inner_add_right,real_inner_smul_right] at h
  have hl : 0 ≤ s * rate B F v := by rw [rate]; linarith only [h,hz]
  have hn := nonneg_of_mul_nonneg_right hl hs
  exact (not_lt_of_ge (mul_nonneg (show 0 ≤ 16*Real.pi by positivity) hn)) (by linarith)

end Light
end Velocity.Mixed
end Robinson.Moments

end JSPPenrose.FixedProfileJet.ExhaustionData
