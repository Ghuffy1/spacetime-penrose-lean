import JSPPenrose.LocalFirstHolder

/-! Extracting regularity of the full first jet and recovering a third derivative from the partial derivatives. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open MeasureTheory Metric Filter Set
open EllipticPdes.Sobolev EllipticPdes.Regularity JSPPenrose.NonlinearEvans
open scoped Topology ContDiff RealInnerProductSpace ENNReal NNReal Matrix.Norms.Elementwise

open TopologicalSpace EllipticPdes EllipticPdes.Embedding WeakRegularizedSource
open CompactFlatHessian VectorWeakChain


open FiniteJetCalculus

theorem FirstHolder.congr {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {u v : SpatialPoint → X} (h : FirstHolder u) (eq : v =ᶠ[𝓝 0] u) : FirstHolder v := by
  refine ⟨h.regular.congr_of_eventuallyEq eq,?_⟩
  intro i
  apply (h.holder i).congr
  filter_upwards [eq.eventuallyEq_nhds] with x hx
  unfold dir
  rw [hx.fderiv_eq]

theorem firstHolder_jet {f : SpatialPoint → ℝ} (cf : ContDiffAt ℝ 2 f 0)
    (hf : ∀ i, HolderAtZero (_root_.gradient (partialD i f))) : FirstHolder (jetOf 1 f) := by
  have pair := (firstHolder_of_C2 (u:=fun x => x) contDiffAt_id).pair (firstHolder_of_C2 cf)
  have top : FirstHolder (fun x (w : Word 1) => wordPartial 1 w f x) := by
    apply firstHolder_pi
    intro w
    have eq : w = fun _ => w 0 := funext (fun i => congrArg w (Subsingleton.elim _ _))
    rw [eq,wordPartial_one]
    exact firstHolder_scalar (classical_first_at cf _) (hf _)
  exact pair.pair top

theorem three_of_partials {f : SpatialPoint → ℝ} (cf : ContDiffAt ℝ 2 f 0)
    (h : ∀ i, ContDiffAt ℝ 2 (partialD i f) 0) : ContDiffAt ℝ 3 f 0 := by
  apply (contDiffAt_succ_iff_hasFDerivAt (n:=2)).mpr
  refine ⟨fderiv ℝ f,⟨{x | DifferentiableAt ℝ f x},
    cf.eventually_differentiableAt (by norm_num),fun x hx =>
      (show DifferentiableAt ℝ f x from hx).hasFDerivAt⟩,?_⟩
  have cg : ContDiffAt ℝ 2 (_root_.gradient f) 0 := by
    apply (contDiffAt_piLp 2).mpr
    intro i
    simpa only [gradient_coordinate_apply] using! h i
  apply ((InnerProductSpace.toDual ℝ SpatialPoint).contDiff.contDiffAt.comp 0 cg).congr_of_eventuallyEq
  exact Eventually.of_forall fun x => by simp [_root_.gradient]

end JSPPenrose.FixedProfileJet.ExhaustionData
