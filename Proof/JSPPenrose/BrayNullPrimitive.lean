import JSPPenrose.BrayNullAtlas
import JSPPenrose.ClosedShiftPrimitive

/-! Local vector-valued primitives in ordinary interior charts. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 105000
namespace JSPPenrose.FixedProfileJet.ExhaustionData.Robinson.Twist
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal
open SmoothInitialData SmoothFlow FiberBundle Module ContinuousLinearMap

variable {X : Type*} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
  {x : X} {d : SmoothInitialData X} {R : Potentials d} {V W : SpatialVectorField X}

local notation "δ" => mvfderiv (I := 𝓡∂ 3)
local notation "C∞" => ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞

namespace NullAtlas
open Function
local notation "E" => SpatialPoint
local notation "Iₓ" => (𝓡∂ 3)
local notation "Iₑ" => 𝓘(ℝ,SpatialPoint)
local notation "Lin" => SpatialPoint →L[ℝ] SpatialPoint
variable {e : AsymptoticEnd X} {c b : SmoothCoordinateChart X}
  {α : ∀ x : X, SpatialTangent x →L[ℝ] SpatialPoint}
  {s t r : ℝ} {p q : X} {u v w y z : SpatialPoint}

variable {f : E → E} {U : Set E} {L : OpenPartialHomeomorph E E}

def Adapted (α : ∀ x : X, SpatialTangent x →L[ℝ] SpatialPoint)
    (c : SmoothCoordinateChart X) : Prop :=
  ∀ x ∈ c.chart.source, mfderiv Iₓ Iₑ c.chart x = α x

variable (H : Closed e α)
include H

lemma chart_invertible (hy : y ∈ c.chart.target) :
    (inChart α c y).IsInvertible :=
  (H.invertible _).comp ⟨c.chart_differentiable.symm.mfderiv hy,rfl⟩

lemma primitive (ho : IsOpen U) (hc : Convex ℝ U) (hs : U ⊆ c.chart.target) :
    ∃ f : E → E, ∀ y ∈ U, HasFDerivAt f (inChart α c y) y :=
  hc.exists_forall_hasFDerivAt_of_fderiv_symmetric ho
    (fun y hy => ((H.regular c y (hs hy)).differentiableAt (by simp)).differentiableWithinAt)
    (fun y hy => H.symmetric c y (hs hy))

lemma smooth (ho : IsOpen U) (hs : U ⊆ c.chart.target)
    (hf : ∀ y ∈ U, HasFDerivAt f (inChart α c y) y) (hy : y ∈ U) :
    ContDiffAt ℝ ∞ f y := by
  apply contDiffAt_infty.mpr
  intro k
  have h : ContDiffAt ℝ ((k:ℕ∞ω)+1) f y :=
    contDiffAt_succ_iff_hasFDerivAt.mpr ⟨inChart α c,⟨U,ho.mem_nhds hy,hf⟩,
      contDiffAt_infty.mp (H.regular c y (hs hy)) k⟩
  exact h.of_le (by simp)

lemma change (hs : L.source ⊆ c.chart.target)
    (hf : ∀ y ∈ L.source, HasFDerivAt L (inChart α c y) y) :
    ∃ b : SmoothCoordinateChart X, b.chart = c.chart.trans L ∧ Adapted α b := by
  have h₁ : ContDiffOn ℝ ∞ L L.source :=
    fun _ hy => (smooth H L.open_source hs hf hy).contDiffWithinAt
  have h₂ : ContDiffOn ℝ ∞ L.symm L.target := by
    intro z hz
    have hy := L.map_target hz
    obtain ⟨A,hA⟩ := chart_invertible H (hs hy)
    exact (L.contDiffAt_symm (f₀':=A) hz (by rw [hA]; exact hf _ hy)
      (smooth H L.open_source hs hf hy)).contDiffWithinAt
  let b : SmoothCoordinateChart X := {
    chart := c.chart.trans L
    chart_smooth := h₁.contMDiffOn.comp
      (c.chart_smooth.mono inter_subset_left) inter_subset_right
    inverse_smooth := c.inverse_smooth.comp
      (h₂.contMDiffOn.mono inter_subset_left) inter_subset_right
  }
  refine ⟨b,rfl,?_⟩
  intro p hp
  have hc := (c.chart_smooth.contMDiffAt
    (c.chart.open_source.mem_nhds hp.1)).mdifferentiableAt (by simp)
  have hd := hf (c.chart p) hp.2
  change mfderiv Iₓ Iₑ (L ∘ c.chart) p = α p
  rw [mfderiv_comp p hd.differentiableAt.mdifferentiableAt hc,mfderiv_eq_fderiv,hd.fderiv]
  apply ContinuousLinearMap.ext
  intro v
  have he := DFunLike.congr_fun (c.chart_differentiable.symm_comp_deriv hp.1) v
  change α (c.chart.symm (c.chart p)) (c.inverseDifferential (c.chart p)
    (mfderiv Iₓ Iₑ c.chart p v)) = α p v
  rw [show c.inverseDifferential (c.chart p) (mfderiv Iₓ Iₑ c.chart p v) = v from he,
    c.chart.left_inv hp.1]

end NullAtlas

end JSPPenrose.FixedProfileJet.ExhaustionData.Robinson.Twist

