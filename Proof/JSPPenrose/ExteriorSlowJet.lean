import JSPPenrose.ExteriorSmall
import JSPPenrose.ExteriorLinearEquations
import JSPPenrose.ExteriorFirstDerivative
import JSPPenrose.ExteriorCoefficients
import JSPPenrose.ExteriorVectorGradient

/-! A family observed at its center, with derivatives normalized by a variable spatial scale. The center parameter is frozen during differentiation. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace JSPPenrose.FixedProfileJet.Exterior
open Set Filter Metric Matrix Elliptic CoupledWarp AsymptoticEnd
open scoped Topology ContDiff RealInnerProductSpace Matrix.Norms.Elementwise

open EllipticPdes.Sobolev CompactFlatHessian Bornology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {d : SpatialPoint → ℝ} {p q : ℝ}

structure SlowJet (d : SpatialPoint → ℝ) (f : SpatialPoint → SpatialPoint → E) (a : E) : Prop where
  value : Tendsto (fun x => f x x) (cocompact SpatialPoint) (𝓝 a)
  diff : ∀ᶠ x in cocompact SpatialPoint, DifferentiableAt ℝ (f x) x
  slope : ∀ i, Tendsto (fun x => d x • fderiv ℝ (f x) x (spatialDirection i))
    (cocompact SpatialPoint) (𝓝 0)

variable {f : SpatialPoint → SpatialPoint → E} {g : SpatialPoint → SpatialPoint → F}
  {a : E} {b : F}

theorem SlowJet.congr {u : SpatialPoint → SpatialPoint → E} (h : SlowJet d f a)
    (he : ∀ᶠ x in cocompact SpatialPoint, f x =ᶠ[𝓝 x] u x) : SlowJet d u a := by
  refine ⟨h.value.congr' (he.mono fun _ hx => hx.eq_of_nhds),?_,fun i => (h.slope i).congr' ?_⟩
  · filter_upwards [h.diff,he] with x hx hu using hx.congr_of_eventuallyEq hu.symm
  filter_upwards [he] with x hx
  rw [hx.fderiv_eq]

theorem SlowJet.prod (h : SlowJet d f a) (k : SlowJet d g b) :
    SlowJet d (fun x y => (f x y,g x y)) (a,b) := by
  refine ⟨h.value.prodMk_nhds k.value,?_,?_⟩
  · filter_upwards [h.diff,k.diff] with x hf hg using hf.prodMk hg
  intro i
  refine ((h.slope i).prodMk_nhds (k.slope i)).congr' ?_
  filter_upwards [h.diff,k.diff] with x hf hg
  rw [(hf.hasFDerivAt.prodMk hg.hasFDerivAt).fderiv]
  rfl

theorem SlowJet.constant (d : SpatialPoint → ℝ) (a : E) :
    SlowJet d (fun _ _ => a) a := by
  refine ⟨tendsto_const_nhds,Eventually.of_forall fun _ => differentiableAt_const _,?_⟩
  intro i
  apply tendsto_const_nhds.congr
  intro x
  simp

theorem SlowJet.map (h : SlowJet d f a) {u : E → F} (hu : ContDiffAt ℝ 1 u a) :
    SlowJet d (fun x y => u (f x y)) (u a) := by
  have reg : ∀ᶠ x in cocompact SpatialPoint, DifferentiableAt ℝ u (f x x) :=
    (h.value.eventually (hu.eventually (by simp))).mono fun _ hv => hv.differentiableAt one_ne_zero
  refine ⟨hu.continuousAt.tendsto.comp h.value,?_,?_⟩
  · filter_upwards [h.diff,reg] with x hx hr using hr.comp x hx
  intro i
  have hc : Continuous (fun z : (E →L[ℝ] F) × E => z.1 z.2) :=
    continuous_fst.clm_apply continuous_snd
  have ht := (hu.continuousAt_fderiv one_ne_zero).tendsto.comp h.value
  have hl := (hc.tendsto _).comp (ht.prodMk_nhds (h.slope i))
  change Tendsto _ _ (𝓝 (fderiv ℝ u a 0)) at hl
  rw [map_zero] at hl
  apply hl.congr'
  filter_upwards [h.diff,reg] with x hx hr
  change fderiv ℝ u (f x x) (d x • fderiv ℝ (f x) x (spatialDirection i)) =
    d x • fderiv ℝ (u ∘ f x) x (spatialDirection i)
  rw [fderiv_comp x hr hx,ContinuousLinearMap.comp_apply,map_smul]

end JSPPenrose.FixedProfileJet.Exterior
