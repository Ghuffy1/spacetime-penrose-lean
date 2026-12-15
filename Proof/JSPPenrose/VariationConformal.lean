import JSPPenrose.VariationGreen
import JSPPenrose.NormalizeConformal

/-! The conformal constraint variation yields the lapse equation by Green's formula. -/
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

open ContinuousLinearMap
def confTime (d : SmoothInitialData X) (f : X → ℝ) (x : X) := -d.laplacian f x

def confSpace (d : SmoothInitialData X) (f : X → ℝ) (x : X) :=
  d.secondFundamentalForm x (d.gradient f x)

omit [T2Space X] in
lemma conf_compact (d : SmoothInitialData X) (hf : InteriorTest f) :
    OnCompact (tsupport f) (confTime d f) (confSpace d f) := by
  refine ⟨hf.2.1,hf.2.2,fun x => (d.laplacian_smoothAt (hf.1 x)).neg,?_,?_⟩
  · exact fun V hV x => tensorEvaluation_smoothAt d.tensor_smooth.contMDiffAt
      (d.gradient_smooth (hf.1 x)) (hV x)
  intro x hx
  obtain ⟨_,hg,hl⟩ := test_vanishes (d := d) hx
  simp [confTime,confSpace,hg,hl]

omit [T2Space X] in
lemma conf_identity (R : Potentials d) (hf : C∞ f) (x : X) :
    d.vectorDivergence (conformal R f) x =
      pairing R (confTime d f) (confSpace d f) x + f x * d.vectorDivergence (electric R) x := by
  have he := electric_reg R x
  have hg := d.gradient_smooth (hf x)
  have hh : d.vectorDivergence (d.gradient f) x = d.laplacian f x := by
    let : RiemannianBundle (SpatialTangent : X → Type _) := ⟨d.metric.toRiemannianMetric⟩
    let a := stdOrthonormalBasis ℝ (SpatialTangent x)
    rw [divergence_sum d x a,d.laplacian_eq_sum _ x a]
    rfl
  rw [Normalization.conformal,d.vectorDivergence_sub (((hf x).smul_section he).mdifferentiableAt (by simp))
    (((R.lapse x).smul_section hg).mdifferentiableAt (by simp)),
    d.vectorDivergence_smul ((hf x).mdifferentiableAt (by simp)) (he.mdifferentiableAt (by simp)),
    d.vectorDivergence_smul ((R.lapse x).mdifferentiableAt (by simp)) (hg.mdifferentiableAt (by simp)),
    hh,← d.gradient_pairing f,d.metric.symm x (d.gradient f x),electric_pair,
    Potentials.force,pairing,confTime,confSpace,d.tensor_symmetric x (d.gradient f x)]
  ring

theorem Interior.balance (H : Interior w M R) (e : AsymptoticEnd X)
    (h : ∀ f, InteriorTest f → M.L (sample d w (confTime d f) (confSpace d f)) = 0)
    (x : X) : d.vectorDivergence (electric R) x = 0 := by
  have hh : C∞ (d.vectorDivergence (electric R)) :=
    fun y => d.vectorDivergence_smoothAt (electric_reg R y)
  apply divergence_coefficient d e hh.continuous _ x
  intro f hf
  refine ⟨conformal R f, pairing R (confTime d f) (confSpace d f),
    conformal_regular R hf.1,?_,conf_identity R hf.1,?_⟩
  · intro y hy
    obtain ⟨hz,hg,_⟩ := test_vanishes (d := d) hy
    simp [Normalization.conformal,hz,hg]
  exact (H.compact e (conf_compact d hf)).2.2.symm.trans (h f hf)

end Robinson.Moments

end JSPPenrose.FixedProfileJet.ExhaustionData
