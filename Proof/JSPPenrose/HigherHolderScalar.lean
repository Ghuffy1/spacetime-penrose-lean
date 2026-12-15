import JSPPenrose.HigherHolderCalculus
import JSPPenrose.LinearDriftTests

/-! Coordinate derivatives, gradients, divergence and chart jets at arbitrary finite orders. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open MeasureTheory Metric Filter Set
open EllipticPdes.Sobolev EllipticPdes.Regularity JSPPenrose.NonlinearEvans
open scoped Topology ContDiff RealInnerProductSpace ENNReal NNReal Matrix.Norms.Elementwise

open TopologicalSpace EllipticPdes EllipticPdes.Embedding WeakRegularizedSource
open CompactFlatHessian VectorWeakChain


variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {n : ℕ} {u : SpatialPoint → E} {v : SpatialPoint → F}

open FiniteJetCalculus

variable {f : SpatialPoint → ℝ}

theorem HigherHolder.partial (h : HigherHolder (n+1) f) (i : SpatialIndex) :
    HigherHolder n (partialD i f) := h.direction i

theorem HigherHolder.gradient (h : HigherHolder (n+1) f) :
    HigherHolder n (_root_.gradient f) := by
  let g : SpatialPoint → CartesianPoint := fun x i => partialD i f x
  have hg : HigherHolder n g := higherHolder_pi (fun i => h.partial i)
  let p : CartesianPoint → SpatialPoint := WithLp.toLp 2
  have cb : ContDiff ℝ (⊤:ℕ∞) p := PiLp.contDiff_toLp
  apply (hg.comp cb.contDiffAt).congr
  exact Eventually.of_forall fun x => by
    ext i
    exact gradient_coordinate_apply f x i

theorem HigherHolder.fderiv_scalar (h : HigherHolder (n+1) f) :
    HigherHolder n (fderiv ℝ f) := by
  apply (h.gradient.comp (InnerProductSpace.toDual ℝ SpatialPoint).contDiff.contDiffAt).congr
  exact Eventually.of_forall fun x => by simp [_root_.gradient]

theorem HigherHolder.regular (h : HigherHolder n f) : ContDiffAt ℝ n f 0 := by
  induction n generalizing f with
  | zero =>
    rw [Nat.cast_zero, contDiffAt_zero]
    obtain ⟨U,hU,_,_,hp,hb⟩ := (show HolderAtZero f from h)
    exact ⟨U,hU,hb.continuousOn hp⟩
  | succ k ih =>
    rw [Nat.cast_add_one]
    apply (contDiffAt_succ_iff_hasFDerivAt (n:=k)).mpr
    refine ⟨fderiv ℝ f,⟨{x | DifferentiableAt ℝ f x},
      h.first.eventually_differentiableAt le_rfl,fun x hx =>
        (show DifferentiableAt ℝ f x from hx).hasFDerivAt⟩,?_⟩
    have cg : ContDiffAt ℝ (k:ℕ∞ω) (_root_.gradient f) 0 := by
      apply (contDiffAt_piLp 2).mpr
      intro i
      simpa only [gradient_coordinate_apply] using! ih (h.partial i)
    apply ((InnerProductSpace.toDual ℝ SpatialPoint).contDiff.contDiffAt.comp 0 cg).congr_of_eventuallyEq
    exact Eventually.of_forall fun x => by simp [_root_.gradient]

theorem higherHolder_two (cf : ContDiffAt ℝ 2 f 0)
    (hf : ∀ i, HolderAtZero (_root_.gradient (partialD i f))) : HigherHolder 2 f :=
  ⟨cf.of_le (by norm_num),fun i =>
    let w := firstHolder_scalar (classical_first_at cf i) (hf i)
    ⟨w.regular,w.holder⟩⟩

theorem HigherHolder.jet (h : HigherHolder (n+1) f) :
    HigherHolder n (jetOf 1 f) := by
  have both := (HigherHolder.smooth n (u:=fun x => x) contDiffAt_id).pair h.lower
  have top : HigherHolder n (fun x (w : Word 1) => wordPartial 1 w f x) := by
    apply higherHolder_pi
    intro w
    have eq : w = fun _ => w 0 := funext (fun i => congrArg w (Subsingleton.elim _ _))
    rw [eq,wordPartial_one]
    exact h.partial _
  exact both.pair top

theorem HigherHolder.divergence {b : SpatialPoint → SpatialPoint}
    (h : HigherHolder (n+1) b) : HigherHolder n (fieldDiv b) := by
  have h' : HigherHolder n (fun x i => dir b i x i) :=
    higherHolder_pi (fun i => (h.direction i).comp (g:=EuclideanSpace.proj (𝕜:=ℝ) i)
      (EuclideanSpace.proj (𝕜:=ℝ) i).contDiff.contDiffAt)
  exact h'.comp (g:=fun a : CartesianPoint => ∑ i, a i)
    (by fun_prop)

end JSPPenrose.FixedProfileJet.ExhaustionData
