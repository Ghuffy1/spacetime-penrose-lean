import JSPPenrose.VariationCompactLaw
import JSPPenrose.VariationCausal
import JSPPenrose.ConstantNeighborhood

/-! The compact divergence identity for local adjoint tests and its application to arbitrary coefficient fields. -/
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

omit [T2Space X] in
lemma test_vanishes (hx : x ∉ tsupport f) :
    f x = 0 ∧ d.gradient f x = 0 ∧ d.laplacian f x = 0 := by
  have he : f =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [(isClosed_tsupport f).isOpen_compl.mem_nhds hx] with y hy
    exact of_not_not fun h => hy (subset_closure h)
  exact ⟨he.self_of_nhds,RestCorrection.constant_derivatives d he⟩

lemma compact_divergence (d : SmoothInitialData X) (e : AsymptoticEnd X)
    (hv : Regular V) (hf : InteriorTest f) (hz : ∀ x ∉ tsupport f, V x = 0) :
    Integrable (d.vectorDivergence V) d.volume ∧ (∫ x, d.vectorDivergence V x ∂d.volume) = 0 := by
  have hk : IsCompact (closure {x | V x ≠ 0}) := by
    refine hf.2.1.of_isClosed_subset isClosed_closure
      (closure_minimal ?_ (isClosed_tsupport f))
    exact fun x hx => of_not_not fun h => hx (hz x h)
  obtain ⟨hi,_,ht⟩ := d.integral_vectorGreenIntegrand_eq_boundary e V (fun _ => 1) hv hk
    contMDiff_const
  have he : d.vectorGreenIntegrand V (fun _ => 1) = d.vectorDivergence V := by
    funext x
    simp only [vectorGreenIntegrand,mvfderiv_const,zero_apply,one_mul,zero_add]
  rw [he] at hi ht
  refine ⟨hi,?_⟩
  have hb : (∫ x in (𝓡∂ 3).boundary X, (1:ℝ) * d.boundaryNormalPairing V x
      ∂d.surfaceAreaMeasure) = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun x hx => ?_
    have h : x ∉ tsupport f := by
      rw [← (𝓡∂ 3).compl_interior] at hx
      exact fun h => hx (hf.2.2 h)
    rw [boundaryNormalPairing,dite_eq_left hx,hz x h,map_zero,zero_apply,mul_zero]
  rwa [hb,neg_zero] at ht

lemma divergence_coefficient (d : SmoothInitialData X) (e : AsymptoticEnd X)
    (hg : Continuous g)
    (h : ∀ f, InteriorTest f → ∃ (V : SpatialVectorField X) (a : X → ℝ), Regular V ∧ (∀ x ∉ tsupport f, V x = 0) ∧
      (∀ x, d.vectorDivergence V x = a x + f x * g x) ∧ (∫ x, a x ∂d.volume) = 0)
    (x : X) : g x = 0 := by
  apply test_zero d hg _ x
  intro f hf
  obtain ⟨V,a,hv,hz,he,ha⟩ := h f hf
  obtain ⟨hi,ht⟩ := compact_divergence d e hv hf hz
  have hk := local_integrable d hf hg
  have he' : d.vectorDivergence V = fun y => a y + f y * g y := funext he
  rw [he'] at hi ht
  have hb : Integrable a d.volume := by
    simpa only [Pi.sub_def,add_sub_cancel_right] using hi.sub hk
  rwa [integral_add hb hk,ha,zero_add] at ht

end Robinson.Moments

end JSPPenrose.FixedProfileJet.ExhaustionData
