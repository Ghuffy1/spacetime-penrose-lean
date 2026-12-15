import JSPPenrose.CutJointCharges

/-! Integration of the common trace against the constructed measures and cancellation of the auxiliary physical wall term. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.Cuts
open AMOuter.Minimum
open scoped RealInnerProductSpace
variable {X : Type*} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
    {d D : SmoothInitialData X} {E K : Set X} {f g u v : X → ℝ} {x : X} {t a b ε : ℝ}
attribute [local instance] AMOuter.Minimum.minMeasurable AMOuter.Minimum.minBorel
local notation "C∞" => ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞
local notation "∂₃" => mvfderiv (I := 𝓡∂ 3)

variable {η : X → ℝ}

open SmoothPositivePartApproximation

variable {G H : Set X} {F Q : ℕ → X → ℝ}
    {κ : ℕ → ℝ}

variable {Z : ℕ → Set X} {W : CompactExhaustion X} {φ : ℕ → ℕ}


variable {C : ClosedSurface X} {e : AsymptoticEnd X}
variable {R : EndEnclosure C ((𝓡∂ 3).boundary X) e}
    {U : Set X} {r : ℝ}

open scoped Classical


variable {p p' : Filled e} {P : ℕ → Filled e}
open Moments Moments.Parallel Moments.Velocity Moments.Velocity.AreaChange
open ContinuousLinearMap
variable {A L : Operator X} {M : ℝ}

open TopologicalSpace

namespace Joint

variable {s t : joint d e W}


variable [ConnectedSpace X] (hb : ((𝓡∂ 3).boundary X).Nonempty)

open Separation

omit [ConnectedSpace X] in
lemma int_on_trace {I : Type*} [TopologicalSpace I]
    (F : Separation.TraceFamily X I) (t : I) (ν : Measure X) [IsFiniteMeasureOnCompacts ν]
    (hf : InteriorTest f) (hs : ∀ᵐ x ∂ν, x ∈ F.surface t) :
    Integrable (fun x => f x * F.trace t x) ν := by
  let K := tsupport f ∩ F.surface t
  have hz : IsClosed (F.surface t) :=
    F.incidence.preimage (continuous_id.prodMk (continuous_const (y:=t)))
  have hk : IsCompact K := IsCompact.inter_right hf.2.1 hz
  have h : ContinuousOn (F.trace t) K := by
    have hp : Continuous (fun x : X => (x,t)) :=
      continuous_id.prodMk (continuous_const (y:=t))
    have hm : MapsTo (fun x : X => (x,t)) K {p : X × I | p.1 ∈ (𝓡∂ 3).interior X ∧ p.1 ∈ F.surface p.2} :=
      fun _ hx => ⟨hf.2.2 hx.1,hx.2⟩
    have h' := F.regular.comp hp.continuousOn hm
    exact h'
  have hi : IntegrableOn (fun x => f x * F.trace t x) K ν :=
    (hf.1.continuous.continuousOn.mul h).integrableOn_compact hk
  apply ((integrable_indicator_iff hk.measurableSet).mpr hi).congr
  filter_upwards [hs] with x hx
  by_cases h' : x ∈ tsupport f
  · exact indicator_of_mem (show x ∈ K from ⟨h',hx⟩) _
  rw [indicator_of_notMem (show x ∉ K from fun ha => h' ha.1),image_eq_zero_of_notMem_tsupport h',zero_mul]

lemma trace_int (t : joint d e W) (hf : InteriorTest f) :
    Integrable (fun x => f x * (jointTrace d e W hb).trace t x) (μ t) := by
  exact int_on_trace (jointTrace d e W hb) t (μ t) hf (carried hb t)

lemma trace_wall (t : joint d e W) (hf : InteriorTest f) :
    (fun x => f x * (jointTrace d e W hb).trace t x) =ᵐ[d.surfaceAreaMeasure.restrict
      ((𝓡∂ 3).boundary X)] (fun _ => (0:ℝ)) := by
  filter_upwards [ae_restrict_mem d.compact_boundary.measurableSet] with x hx
  have hn : x ∉ tsupport f := fun hy =>
    ((𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint _).mp (hf.2.2 hy) hx
  rw [image_eq_zero_of_notMem_tsupport hn,zero_mul]

def area (d : SmoothInitialData X) (e : AsymptoticEnd X) (W : CompactExhaustion X)
    (hb : ((𝓡∂ 3).boundary X).Nonempty) : Separation.Area (jointTrace d e W hb) where
  μ := withWall
  carried := supported hb
  charges := charged hb
  integrable := fun _ hf t => integrable_add_measure.mpr
    ⟨trace_int hb t hf,(integrable_zero _ _ _).congr (trace_wall hb t hf).symm⟩

theorem normal_eq (t : joint d e W) (hf : InteriorTest f) :
    (area d e W hb).normal f t = ∫ x, f x * (jointTrace d e W hb).trace t x ∂μ t := by
  have ht := trace_wall hb t hf
  have hi := (area d e W hb).integrable _ hf t
  rw [Separation.Area.normal]
  change (∫ x, f x * (jointTrace d e W hb).trace t x ∂withWall t) = _
  rw [withWall,integral_add_measure (trace_int hb t hf) (integrable_add_measure.mp hi).2,
    integral_congr_ae ht,integral_zero,add_zero]
end Joint


end Robinson.Cuts

end JSPPenrose.FixedProfileJet.ExhaustionData
