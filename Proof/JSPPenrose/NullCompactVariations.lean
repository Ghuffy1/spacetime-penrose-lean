import JSPPenrose.NullPriceSpace

/-! Compact variations recover the full collection of interior equations for the supporting multiplier. -/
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

open Dust

lemma strong [IsEmpty (BoundaryPoint X)] (P : Potential e d) (u : X → ℝ)
    (hd : e.HasRequiredDecay d) (hc : e.compactSet.Nonempty) :
    Strong (variations P u v) := by
  have h := scalar (correcting P u (P.bounded_field hd hc)) v (P.bounded hd hc)
  have ht := h.test
  rw [neg_zero] at ht
  exact ⟨_,_,_,ht,h.bounds,constant 0,constant _,P.positive_slot,⟨1,zero_lt_one,
    fun z => isEmptyElim z⟩⟩

omit [ConnectedSpace X] in
lemma interior (P : Potential e d) (u : X → ℝ)
    (hd : e.HasRequiredDecay d) (he : d.SatisfiesDominantEnergyCondition)
    : InteriorDirections (variations P u v) 0 P.forcing (fun _ => 0) := by
  let : CompactSpace (BoundaryPoint X) := isCompact_iff_compactSpace.mp d.compact_boundary
  intro A L T k
  obtain ⟨a,r,_⟩ := Polynomial.sensitivity k he P.forcing_pos
  have ha := small_response (of_compact k) r (support k)
  have hb := bounded_response (of_compact k) r P.forcing_smooth P.forcing_pos ha

  refine ⟨continuous_const,a,r,?_⟩
  simpa only [Mixed.compact,smul_zero,inner_zero_right] using
    bulk (P:=P) (Mixed.compact hd k r) v hb u

omit [ConnectedSpace X] in
lemma conformal (u : X → ℝ) (P : Potential e d)
    (hf : C∞ f) (hc : HasCompactSupport f) :
    Direction (variations P u v) 0 ((8:ℝ) • confSample d P.forcing f) 0 0 0 := by
  let : CompactSpace (BoundaryPoint X) := isCompact_iff_compactSpace.mp d.compact_boundary
  simpa only [confPart,displacement,zero_mul,zero_add] using!
    scalar (confPart P u hf hc) v (conf_bounded P hf hc)

variable {v} (N : Multipliers (variations P u v))

omit [ConnectedSpace X] in
lemma kill {a : Slots d → ℝ} {c : ℝ} (hc : c ≠ 0)
    (h : Direction (variations P u v) 0 (c • a) 0 0 0) :
    N.active.L a = 0 := by
  have hh := N.flat h
  rw [map_smul,smul_eq_mul,mul_zero] at hh
  exact (mul_eq_zero.mp hh).resolve_left hc

omit [ConnectedSpace X] in
lemma zero : ZeroLaw N.active P.forcing := by
  intro f hf
  have h := conformal v u P hf.smooth hf.compact
  exact ⟨bdd_scale (by norm_num : (8:ℝ) ≠ 0) h.bounds, kill N (by norm_num) h⟩

omit [ConnectedSpace X] in
lemma tests (hd : e.HasRequiredDecay d) (he : d.SatisfiesDominantEnergyCondition) :
    LocalTests N.active P.forcing := by
  have H := interior v P u hd he
  constructor
  · intro f hf
    exact kill N (by norm_num : (8:ℝ) ≠ 0) (conformal v u P hf.1 hf.2.1)
  · intro f hf V W hv hw
    exact kill N (by norm_num : (2:ℝ) ≠ 0)
      (H.direction (stress_test d hf hv hw) (stress_matches d P.forcing hf.1 hv hw)).2
  intro f hf V W hv hw
  exact kill N (by norm_num : (2:ℝ) ≠ 0)
    (H.direction (metric_test d hf hv hw) (metric_matches d P.forcing hf.1 hv hw)).2

end Light
end Velocity.Mixed
end Robinson.Moments

end JSPPenrose.FixedProfileJet.ExhaustionData
