import JSPPenrose.VariationFullPair

/-! An active test supported only on the boundary rays has zero multiplier. -/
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


theorem Interior.edge_null (H : Interior w M R) (e : AsymptoticEnd X) (A : Adjoint R)
    (hw : Continuous w) (hz : ZeroLaw M w) (hb : Bdd φ) (hn : φ none = 0)
    (ho : ∀ z : Ray d, z.base ∈ (𝓡∂ 3).interior X → φ (some z) = 0) : M.L φ = 0 := by
  obtain ⟨u,hu,hl⟩ := square_exists d e
  obtain ⟨hm,he⟩ := hz u hu
  obtain ⟨hc,hp⟩ := conf_reg d hu.smooth
  have hi := (conformal_flux A e hu.smooth hu.compact).1
  have ht := H.localPair hc hp hm hi
  have hj : LocalPair M φ (fun _ => 0) := by
    refine ⟨hn,hb,integrable_zero _ _ _,?_⟩
    intro f hf
    have h : mask φ f = 0 := by
      funext z
      cases z with
      | none => rfl
      | some y =>
        by_cases h : y.base ∈ tsupport f
        · rw [mask,ho y (hf.2.2 h),mul_zero];rfl
        · rw [mask,(test_vanishes (d := d) h).1,zero_mul];rfl
    rw [h]
    refine ⟨Separation.constant 0,?_⟩
    simp only [map_zero,mul_zero,integral_zero]
  have hs : SmallEnd φ := by
    apply smallEnd_of_compact d.compact_boundary
    intro z h
    apply ho z
    rwa [← (𝓡∂ 3).compl_interior,Set.notMem_compl_iff] at h
  simpa only [integral_zero] using
    hj.remove e hs ht (he.trans (hu.integral A e).symm) hu H.weight hw hl

end Robinson.Moments

end JSPPenrose.FixedProfileJet.ExhaustionData
