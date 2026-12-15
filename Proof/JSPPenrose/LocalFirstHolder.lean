import JSPPenrose.LocalHolderFinite

/-! First coordinate derivatives with local Hölder control under products and smooth composition. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open MeasureTheory Metric Filter Set
open EllipticPdes.Sobolev EllipticPdes.Regularity JSPPenrose.NonlinearEvans
open scoped Topology ContDiff RealInnerProductSpace ENNReal NNReal Matrix.Norms.Elementwise

open TopologicalSpace EllipticPdes EllipticPdes.Embedding WeakRegularizedSource
open CompactFlatHessian VectorWeakChain


variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def dir (u : SpatialPoint → E) (i : SpatialIndex) (x : SpatialPoint) :=
  fderiv ℝ u x (spatialDirection i)

structure FirstHolder (u : SpatialPoint → E) : Prop where
  regular : ContDiffAt ℝ 1 u 0
  holder : ∀ i, HolderAtZero (dir u i)

variable {u : SpatialPoint → E} {v : SpatialPoint → F}

theorem HolderAtZero.apply_map {a : SpatialPoint → E →L[ℝ] F}
    (h : HolderAtZero a) (hu : HolderAtZero u) :
    HolderAtZero (fun x => a x (u x)) :=
  (h.pair hu).comp (v := fun p : (E →L[ℝ] F) × E => p.1 p.2) (contDiffAt_fst.clm_apply contDiffAt_snd)

theorem firstHolder_of_C2 (h : ContDiffAt ℝ 2 u 0) : FirstHolder u := by
  refine ⟨h.of_le (by norm_num),fun i => holder_of_C1 ?_⟩
  exact (h.fderiv_right (m:=1) (by norm_num)).clm_apply contDiffAt_const

theorem FirstHolder.pair (a : FirstHolder u) (b : FirstHolder v) :
    FirstHolder (fun x => (u x,v x)) := by
  refine ⟨a.regular.prodMk b.regular,?_⟩
  intro i
  apply ((a.holder i).pair (b.holder i)).congr
  filter_upwards [a.regular.eventually_differentiableAt le_rfl,
    b.regular.eventually_differentiableAt le_rfl] with x hx hy
  unfold dir
  rw [(hx.hasFDerivAt.prodMk hy.hasFDerivAt).fderiv]
  rfl

theorem FirstHolder.comp {g : E → F} (a : FirstHolder u) (b : ContDiffAt ℝ 2 g (u 0)) :
    FirstHolder (g ∘ u) := by
  refine ⟨(b.of_le (by norm_num)).comp 0 a.regular,?_⟩
  intro i
  have h : HolderAtZero (fderiv ℝ g ∘ u) := holder_of_C1
    ((b.fderiv_right (m:=1) (by norm_num)).comp 0 a.regular)
  apply (h.apply_map (a.holder i)).congr
  filter_upwards [a.regular.eventually_differentiableAt le_rfl,
    a.regular.continuousAt.eventually (b.eventually_differentiableAt (by norm_num))] with x hx hy
  unfold dir
  rw [fderiv_comp x hy hx]
  rfl

theorem firstHolder_scalar {f : SpatialPoint → ℝ} (a : ContDiffAt ℝ 1 f 0)
    (h : HolderAtZero (_root_.gradient f)) : FirstHolder f := by
  refine ⟨a,fun i => ?_⟩
  simpa only [gradient_coordinate_apply] using! h.component i

theorem firstHolder_pi {ι : Type*} [Fintype ι] {f : SpatialPoint → ι → E}
    (h : ∀ i, FirstHolder (fun x => f x i)) : FirstHolder f := by
  have reg : ContDiffAt ℝ 1 f 0 := contDiffAt_pi.mpr (fun i => (h i).regular)
  refine ⟨reg,fun j => holder_pi fun i => ?_⟩
  apply ((h i).holder j).congr
  filter_upwards [reg.eventually_differentiableAt le_rfl] with x hx
  let pr := (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : ι => E) i)
  have hd := (pr.hasFDerivAt.comp x hx.hasFDerivAt).fderiv
  exact (congrArg (fun L : SpatialPoint →L[ℝ] E => L (spatialDirection j)) hd).symm

theorem firstHolder_fderiv {f : SpatialPoint → ℝ} (a : ContDiffAt ℝ 2 f 0)
    (h : ∀ i, HolderAtZero (_root_.gradient (partialD i f))) :
    FirstHolder (fderiv ℝ f) := by
  let g : SpatialPoint → CartesianPoint := fun x i => partialD i f x
  have hg : FirstHolder g :=
    firstHolder_pi (f := g) (fun i => firstHolder_scalar (classical_first_at a i) (h i))
  let b : CartesianPoint → SpatialPoint := WithLp.toLp 2
  have cb : ContDiff ℝ 2 b := PiLp.contDiff_toLp
  have eq : fderiv ℝ f = ((InnerProductSpace.toDual ℝ SpatialPoint) ∘ b) ∘ g := by
    funext x
    have e : b (g x) = _root_.gradient f x := by
      ext k
      exact (gradient_coordinate_apply f x k).symm
    simp only [Function.comp_apply,e,_root_.gradient,LinearIsometryEquiv.apply_symm_apply]
  rw [eq]
  exact hg.comp (((InnerProductSpace.toDual ℝ SpatialPoint).contDiff.comp cb).contDiffAt)

end JSPPenrose.FixedProfileJet.ExhaustionData
