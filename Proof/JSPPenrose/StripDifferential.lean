import JSPPenrose.CollarSqueezeRange
import JSPPenrose.CollarAreaComparison

/-! Product collar calculus for the scalar compression. The horizontal vector is unchanged. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal


local notation "𝓟₃" => ModelWithCorners.prod 𝓘(ℝ,ℝ) (𝓡 2)
variable {X : Type*} [TopologicalSpace X] {B d κ : ℝ} {g : ℝ → ℝ}

theorem StripMap.open_prod (h : StripMap B d κ g) :
    IsOpenMap (Prod.map g (id : X → X)) :=
  (isOpenMap_of_hasStrictDerivAt (f':=deriv g) (fun _ => h.smooth.hasStrictDerivAt (by simp))
    (fun t => (h.bound t).1.ne')).prodMap (show IsOpenMap (id : X → X) from fun A h => by rwa [image_id])

variable [ChartedSpace SurfacePoint X]

theorem StripMap.smooth_prod (h : StripMap B d κ g) :
    ContMDiff 𝓟₃ 𝓟₃ ∞ (Prod.map g (id : X → X)) :=
  h.smooth.contMDiff.prodMap contMDiff_id

theorem scalar_deriv_apply (g : ℝ → ℝ) (t v : ℝ) :
    mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) g t v = v * deriv g t := by
  rw [mfderiv_eq_fderiv]
  exact (congrArg (fderiv ℝ g t) (show v = v • (1:ℝ) by simp)).trans
    (map_smul (fderiv ℝ g t) v (1:ℝ))

theorem StripMap.differential (h : StripMap B d κ g) (p : ℝ × X)
    (v : ℝ × SurfacePoint) :
    mfderiv 𝓟₃ 𝓟₃ (Prod.map g (id : X → X)) p v = (v.1 * deriv g p.1,v.2) := by
  rw [mfderiv_prodMap (h.smooth.contMDiff.mdifferentiable (by simp) p.1)
    (mdifferentiableAt_id (I:=𝓡 2)),mfderiv_id]
  exact Prod.ext (scalar_deriv_apply _ _ _) rfl

theorem StripMap.prod_injective (h : StripMap B d κ g) (p : ℝ × X) :
    Function.Injective (mfderiv 𝓟₃ 𝓟₃ (Prod.map g (id : X → X)) p) := by
  intro v w h'
  rw [h.differential,h.differential] at h'
  exact Prod.ext (mul_right_cancel₀ (h.bound p.1).1.ne' (Prod.mk.inj h').1)
    (Prod.mk.inj h').2

end JSPPenrose.FixedProfileJet.ExhaustionData
