import JSPPenrose.BoundaryDefiningFunction
import JSPPenrose.LevelNormalExpansion
import JSPPenrose.LevelExpansionShift
import JSPPenrose.AmbientRegularLevelPersistence

/-! A common nonnegative defining function represents the two null expansions on all original boundary components. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal


open AsymptoticEnd
open scoped RealInnerProductSpace Matrix.Norms.Elementwise

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M}
    {e : AsymptoticEnd M}

variable {f : M → ℝ} {p : M} {s k : ℝ}

structure BoundaryHeight (data : SmoothInitialData M) (f : M → ℝ) : Prop where
  smooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ f
  nonneg : ∀ p, 0 ≤ f p
  vanish : ∀ z : BoundaryPoint M, f z.val = 0
  speed : ∀ z : BoundaryPoint M, 0 < mvfderiv (I:=𝓡∂ 3) f z.val (data.boundaryUnitNormal.value z)

theorem boundary_height [T2Space M] (data : SmoothInitialData M) :
    ∃ f : M → ℝ, BoundaryHeight data f := by
  obtain ⟨f,hf,_,hn,hv,hs⟩ := data.exists_compact_boundary_defining_function
  exact ⟨f,hf,hn,hv,hs⟩

theorem BoundaryHeight.regular (h : BoundaryHeight data f) (z : BoundaryPoint M) :
    mvfderiv (I:=𝓡∂ 3) f z.val ≠ 0 := by
  intro he
  have hs := h.speed z
  rw [he,zero_apply] at hs
  exact hs.ne rfl

theorem BoundaryHeight.normal (h : BoundaryHeight data f) (z : BoundaryPoint M) :
    data.unitGradient f z.val = data.boundaryUnitNormal.value z := by
  apply data.boundarySurface.embedded.unitNormal_eq_of_nonneg_pairing data z
    (data.unitGradient_isUnitNormalAt _ z (h.smooth _) (h.regular z)
      (Eventually.of_forall fun y => (h.vanish y).trans (h.vanish z).symm))
    (data.boundaryUnitNormal.isUnitNormal z)
  rw [data.unitGradient_pairing]
  exact mul_nonneg (inv_nonneg.mpr (data.gradient_norm_pos (h.regular z)).le) (h.speed z).le

theorem BoundaryHeight.expansion (h : BoundaryHeight data f) (z : BoundaryPoint M)
    (σ : HorizonSign) :
    data.boundaryUnitNormal.nullExpansion σ z =
      data.levelMeanCurvature f z.val + σ.factor * data.levelTensorTrace f z.val :=
  data.boundaryUnitNormal.nullExpansion_eq_levelExpansion f z (h.smooth _) (h.regular z)
    (Eventually.of_forall h.normal) σ

theorem regular_near [T2Space M] (data : SmoothInitialData M)
    (hs : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ f) (hp : mvfderiv (I:=𝓡∂ 3) f p ≠ 0) :
    ∀ᶠ z in 𝓝 p, mvfderiv (I:=𝓡∂ 3) f z ≠ 0 := by
  have ht := data.metric.pos p _ (mt (data.gradient_eq_zero_iff f p).mp hp)
  filter_upwards [(data.smooth_gradient_pairing_continuous hs hs).continuousAt.eventually_const_lt ht]
    with z hz he
  rw [(data.gradient_eq_zero_iff f z).mpr he,map_zero] at hz
  exact hz.ne rfl

end JSPPenrose.FixedProfileJet.ExhaustionData
