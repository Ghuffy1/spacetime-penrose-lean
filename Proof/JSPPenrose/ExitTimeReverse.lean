import JSPPenrose.StretchProductMap

/-! The velocity in the exit coordinates reverses in the vertical slot only. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal


open ProductCollar
variable {S : Type*} [TopologicalSpace S] [ChartedSpace SurfacePoint S]

def reverseExit (x : S × ℝ) : S × ℝ := (x.1,2-x.2)

theorem reverseExit_smooth : ContMDiff model model ∞ (reverseExit : S × ℝ → S × ℝ) :=
  contMDiff_fst.prodMk (contMDiff_const.sub contMDiff_snd)

theorem reverseExit_vector (z : S × ℝ) (v : ProductCollar.Tangent z) :
    (mfderiv model model reverseExit z v : SurfacePoint × ℝ) = (v.1,-v.2) := by
  let f : ℝ → ℝ := fun t => 2 - t
  have hg : HasDerivAt f (-1) z.2 := (hasDerivAt_id' z.2).const_sub 2
  change mfderiv model model (fun y : S × ℝ => (y.1,(f ∘ Prod.snd) y)) z v = _
  have hf : MDifferentiableAt model 𝓘(ℝ,ℝ) (f ∘ Prod.snd) z :=
    hg.differentiableAt.mdifferentiableAt.comp z mdifferentiableAt_snd
  rw [mfderiv_prodMk mdifferentiableAt_fst hf,mfderiv_fst]
  have he := time_on_product z hg v
  rw [neg_one_mul] at he
  exact Prod.ext rfl he

end JSPPenrose.FixedProfileJet.ExhaustionData
