import JSPPenrose.VariationAway

/-! Green's formula for compact conformal variations with unrestricted boundary jet. -/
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

variable {e : AsymptoticEnd X} {M : Separation.State (Slots d)}
open Normalization

variable {φ ψ : Slots d → ℝ} {a : X → ℝ} {p : ∀ x : X, SpatialTangent x →L[ℝ] ℝ}


lemma compact_flux (d : SmoothInitialData X) (e : AsymptoticEnd X)
    (hv : Regular V) (hf : HasCompactSupport f) (hz : ∀ x ∉ tsupport f, V x = 0) :
    Integrable (d.vectorDivergence V) d.volume ∧ (∫ x, d.vectorDivergence V x ∂d.volume) =
      -(∫ x in (𝓡∂ 3).boundary X, d.boundaryNormalPairing V x ∂d.surfaceAreaMeasure) := by
  have hk : IsCompact (closure {x | V x ≠ 0}) := by
    refine hf.of_isClosed_subset isClosed_closure
      (closure_minimal ?_ (isClosed_tsupport f))
    exact fun x hx => of_not_not fun h => hx (hz x h)
  obtain ⟨hi,_,ht⟩ := d.integral_vectorGreenIntegrand_eq_boundary e V (fun _ => 1) hv hk
    contMDiff_const
  have he : d.vectorGreenIntegrand V (fun _ => 1) = d.vectorDivergence V := by
    funext x
    simp only [vectorGreenIntegrand,mvfderiv_const,zero_apply,one_mul,zero_add]
  rw [he] at hi ht
  exact ⟨hi,by simpa only [one_mul] using ht⟩

lemma conformal_flux (H : Adjoint R) (e : AsymptoticEnd X) (hs : C∞ f) (hf : HasCompactSupport f) :
    Integrable (pairing R (confTime d f) (confSpace d f)) d.volume ∧
      (∫ x, pairing R (confTime d f) (confSpace d f) x ∂d.volume) =
      -(∫ x in (𝓡∂ 3).boundary X, d.boundaryNormalPairing (conformal R f) x ∂d.surfaceAreaMeasure) := by
  have he : d.vectorDivergence (conformal R f) = pairing R (confTime d f) (confSpace d f) := by
    funext x
    rw [conf_identity R hs,H.conformal,mul_zero,add_zero]
  rw [← he]
  apply compact_flux d e (conformal_regular R hs) hf
  intro x hx
  obtain ⟨hz,hg,_⟩ := test_vanishes (d := d) hx
  simp [Normalization.conformal,hz,hg]

lemma ZeroJet.integral (hf : ZeroJet d f) (H : Adjoint R) (e : AsymptoticEnd X) :
    (∫ x, pairing R (confTime d f) (confSpace d f) x ∂d.volume) = 0 := by
  rw [(conformal_flux H e hf.smooth hf.compact).2,neg_eq_zero]
  refine setIntegral_eq_zero_of_forall_eq_zero fun x hx => ?_
  obtain ⟨hz,hg⟩ := hf.boundary x hx
  have hc : conformal R f x = 0 := by simp [Normalization.conformal,hz,hg]
  rw [boundaryNormalPairing,dite_eq_left hx,hc,map_zero,zero_apply]

omit [T2Space X] in
lemma conf_reg (d : SmoothInitialData X) (hf : C∞ f) :
    C∞ (confTime d f) ∧ smoothCovector (confSpace d f) :=
  ⟨fun x => (d.laplacian_smoothAt (hf x)).neg,fun _ hV x =>
    tensorEvaluation_smoothAt d.tensor_smooth.contMDiffAt (d.gradient_smooth (hf x)) (hV x)⟩

end Robinson.Moments

end JSPPenrose.FixedProfileJet.ExhaustionData
