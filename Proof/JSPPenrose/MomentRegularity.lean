import JSPPenrose.MomentGlue
import JSPPenrose.MomentPartition

/-! Smooth physical potentials for the original active multiplier, derived solely from compact interior variations. -/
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

namespace Local
open ContinuousLinearMap
variable {a : X → ℝ} {p : ∀ x : X, SpatialTangent x →L[ℝ] ℝ}
    {s t : Set X} {Q : Potentials d}
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 120000

theorem global_law (hpos : ∀ x, 0 < w x)
    (h : ∀ x, ∃ s ∈ 𝓝 x, Law M w R s) : Interior w M R := by
  refine ⟨hpos,?_⟩
  intro a p ha hp f hf
  let L := fun g : X → ℝ => Bdd (test (d := d) w a p g) ∧
    M.L (test w a p g) = ∫ x, g x * (R.u x * a x + p x (R.Y x)) ∂d.volume
  apply localize (L := L) _ _ _ hf
  · have he : test (d := d) w a p 0 = 0 := by
      funext z
      cases z <;> simp [test]
    unfold L
    rw [he]
    exact ⟨constant 0,by simp⟩
  · intro g k hg hk h₁ h₂
    have he : test (d := d) w a p (g+k) = test w a p g + test w a p k := by
      funext z
      cases z <;> simp [test,add_mul,add_div]
    have hc : Continuous (fun x => R.u x * a x + p x (R.Y x)) := continuous_pairing R ha hp
    refine ⟨he.symm ▸ h₁.1.add h₂.1,?_⟩
    simp only [he,map_add,Pi.add_apply,add_mul]
    rw [integral_add (local_integrable d hg hc) (local_integrable d hk hc),h₁.2,h₂.2]
  · intro x
    obtain ⟨s,hs,hl⟩ := h x
    exact ⟨s,hs,hl a p ha hp⟩

end Local

theorem LocalTests.regularity (H : LocalTests M w) (hw : C∞ w) (hpos : ∀ x, 0 < w x) :
    ∃ R : Potentials d, Interior w M R := by
  obtain ⟨R,h⟩ := Local.glued H hw hpos
  exact ⟨R,Local.global_law hpos h⟩

end Robinson.Moments

end JSPPenrose.FixedProfileJet.ExhaustionData
