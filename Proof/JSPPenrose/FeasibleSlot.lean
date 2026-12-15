import JSPPenrose.FeasibleCost

/-! The scalar variation defines a bounded positive constraint slot with value eight at the added end point. -/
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

namespace Feasible
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 110000
local notation "E" => SpatialPoint
local notation "𝓕" => Filter.cocompact E
open BoundaryPoint

namespace Potential
variable (A : Potential e d)


def response (A : Potential e d) : Slots d → ℝ
  | none => 8
  | some z => 8 * (A.slope z.base z.v / A.forcing z.base)

omit [T2Space X] in
lemma response_eq (z : Ray d) :
    A.response (some z) = 8 * confSample d A.forcing A.φ (some z) := by
  simp [response,confSample,sample,test,slope,confTime,confSpace]

omit [T2Space X] in
lemma response_interval (z : Ray d) :
    8 ≤ A.response (some z) ∧ A.response (some z) ≤ 8 + 16 * A.ratio z.base := by
  obtain ⟨h,h'⟩ := A.margin z.base z.v z.unit
  have hp := A.forcing_pos z.base
  simp only [response,ratio]
  constructor <;> field_simp <;> linarith

omit [T2Space X] in
lemma positive_slot : Positive A.response := by
  refine ⟨8,by norm_num,?_⟩
  rintro (_|z)
  · exact le_rfl
  exact (A.response_interval z).1

lemma small_response [ConnectedSpace X] (hd : e.HasRequiredDecay d) (hc : e.compactSet.Nonempty) :
    SmallEnd (fun z => A.response z - 8) := by
  intro ε hε
  obtain ⟨K,hK,h⟩ := mem_cocompact.mp ((A.ratio_zero hd hc).eventually_lt_const
    (show 0 < ε / 16 by positivity))
  refine ⟨K,hK,?_⟩
  intro z hz
  have hh : A.ratio z.base < ε / 16 := h hz
  have he := A.response_interval z
  rw [abs_le]
  constructor <;> linarith only [hh,he,hε]

lemma bounded [ConnectedSpace X] (hd : e.HasRequiredDecay d) (hc : e.compactSet.Nonempty) :
    Bdd A.response := by
  obtain ⟨K,hK,h⟩ := mem_cocompact.mp ((A.ratio_zero hd hc).eventually_lt_const zero_lt_one)
  obtain ⟨c,hc'⟩ := hK.exists_bound_of_continuousOn A.ratio_cont.continuousOn
  have he (x : X) : A.ratio x ≤ max c 1 := by
    by_cases hx : x ∈ K
    · exact ((le_abs_self _).trans (hc' x hx)).trans (le_max_left _ _)
    exact (le_of_lt (show A.ratio x < 1 from h hx)).trans (le_max_right _ _)
  refine ⟨8 + 16 * max c 1,?_⟩
  rintro (_|z)
  · rw [response,abs_of_pos (by norm_num : (0:ℝ)<8)]
    linarith [le_max_right c (1:ℝ)]
  have h₁ := A.response_interval z
  rw [abs_of_nonneg (by linarith only [h₁])]
  linarith only [h₁,he z.base]

end Potential
end Feasible
end Robinson.Moments

end JSPPenrose.FixedProfileJet.ExhaustionData
