import JSPPenrose.KruskalSmooth
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-!
# Smoothness of the future unit normal determined by the first jet

Augment the three orthogonality equations with angular tangency and a
specified first null component. Solve this linear system before unit
normalization. No derivative of the previously chosen normal is used.
-/
noncomputable section
namespace PenroseSpec.Kruskal
open Manifold Set Filter Function
open scoped ContDiff Manifold Topology RealInnerProductSpace
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
set_option backward.isDefEq.respectTransparency false

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "K" => (ℝ × ℝ) × V
local notation "R" => (ℝ × ℝ) × (V →L[ℝ] ℝ)
local notation "B" => metric
variable {m : ℝ} {y n : K} {D : V →L[ℝ] K}

lemma plus (m : ℝ) (p v w u : K) : B m p (v+w) u = B m p v u + B m p w u := by
  simp only [metric,pairing,Prod.fst_add,Prod.snd_add,inner_add_left]
  ring
lemma scale (m : ℝ) (p : K) (a : ℝ) (v u : K) :
    B m p (a • v) u = a * B m p v u := by
  simp only [metric,pairing,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,real_inner_smul_left]
  ring
lemma swap (m : ℝ) (p v w : K) : B m p v w = B m p w v := by
  unfold metric pairing
  rw [real_inner_comm]
  ring
lemma zero_left (m : ℝ) (p v : K) : B m p 0 v = 0 := by simp [metric,pairing]

structure Frame (m : ℝ) (p : K) (D : V →L[ℝ] K) (n : K) : Prop where
  sphere : ‖p.2‖ = 1
  time : 0 < n.1.1
  unit : B m p n n = -1
  radial : ⟪p.2,n.2⟫ = 0
  angular : ∀ v, ⟪p.2,(D v).2⟫ = 0
  ortho : ∀ v, B m p n (D v) = 0
  positive : ∀ v ≠ 0, 0 < B m p (D v) (D v)

def extend (p n : K) (D : V →L[ℝ] K) : K →ₗ[ℝ] K where
  toFun z := D z.2 + z.1.1 • n + z.1.2 • ((0,p.2) : K)
  map_add' a b := by simp only [Prod.fst_add,Prod.snd_add,add_smul,map_add]; abel
  map_smul' a b := by simp [smul_add,smul_smul]

lemma Frame.span (h : Frame m y D n) (w : K) (hw : ⟪y.2,w.2⟫ = 0) :
    ∃ (v : V) (a : ℝ), w = D v + a • n := by
  have ang (z : K) : ⟪y.2,(extend y n D z).2⟫ = z.1.2 := by
    simp [extend,inner_add_right,real_inner_smul_right,h.radial,h.angular,
      h.sphere]
  have hi : Injective (extend y n D) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro z hz
    have hu : z.1.2 = 0 := by rw [← ang z,hz];simp
    change D z.2 + z.1.1 • n + z.1.2 • ((0,y.2) : K) = 0 at hz
    rw [hu,zero_smul,add_zero] at hz
    have hb := congrArg (fun v => B m y v n) hz
    rw [plus,scale,swap _ _ (D _),h.ortho,h.unit,zero_left] at hb
    have hv : z.1.1 = 0 := by linarith
    rw [hv,zero_smul,add_zero] at hz
    have hw' : z.2 = 0 := by
      by_contra hn
      have ht := h.positive z.2 hn
      rw [hz,zero_left] at ht
      exact lt_irrefl _ ht
    exact Prod.ext (Prod.ext hv hu) hw'
  obtain ⟨z,rfl⟩ := (LinearMap.injective_iff_surjective.mp hi) w
  rw [ang] at hw
  refine ⟨z.2,z.1.1,?_⟩
  change _ + _ + z.1.2 • ((0,y.2) : K) = _
  rw [hw,zero_smul,add_zero]

def lower (m : ℝ) (p : K) (D : V →L[ℝ] K) (n : K) : V →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => B m p n (D v)
      map_add' := by
        intro v w
        rw [map_add,swap,plus,swap _ _ (D v),swap _ _ (D w)]
      map_smul' := by
        intro c v
        rw [map_smul,swap,scale,swap _ _ (D v)]
        rfl }

def system (m : ℝ) (p : K) (D : V →L[ℝ] K) : K →L[ℝ] R :=
  LinearMap.toContinuousLinearMap
    { toFun := fun n => ((n.1.1,⟪p.2,n.2⟫),lower m p D n)
      map_add' := by
        intro v w
        refine Prod.ext (Prod.ext rfl (inner_add_right _ _ _)) ?_
        apply ContinuousLinearMap.ext
        intro x
        exact plus m p v w (D x)
      map_smul' := by
        intro c v
        refine Prod.ext (Prod.ext rfl (real_inner_smul_right _ _ _)) ?_
        apply ContinuousLinearMap.ext
        intro x
        exact scale m p c v (D x) }

lemma Frame.invertible (h : Frame m y D n) : (system m y D).IsInvertible := by
  have hi : Injective (system m y D).toLinearMap := by
    apply (injective_iff_map_eq_zero _).mpr
    intro w hw
    change ((w.1.1,⟪y.2,w.2⟫),lower m y D w) = ((0,0),0) at hw
    simp only [Prod.mk.injEq] at hw
    obtain ⟨⟨h₀,h₁⟩,h₂⟩ := hw
    obtain ⟨v,a,rfl⟩ := h.span w h₁
    have he : B m y (D v+a • n) (D v) = 0 := DFunLike.congr_fun h₂ v
    rw [plus,scale,h.ortho,mul_zero,add_zero] at he
    have hv : v = 0 := by
      by_contra hne
      exact (h.positive _ hne).ne' he
    rw [hv,map_zero,zero_add] at h₀ ⊢
    have ha : a = 0 := (mul_eq_zero.mp (show a*n.1.1=0 from h₀)).resolve_right h.time.ne'
    rw [ha,zero_smul]
  have hdim : Module.finrank ℝ K = Module.finrank ℝ R := by
    simp only [Module.finrank_prod]
    exact congrArg (fun x => Module.finrank ℝ ℝ + Module.finrank ℝ ℝ + x)
      (InnerProductSpace.toDual ℝ V).toLinearEquiv.finrank_eq
  have hs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hi
  exact ⟨(LinearEquiv.ofBijective _ ⟨hi,hs⟩).toContinuousLinearEquiv,rfl⟩

def raw (m : ℝ) (p : K) (D : V →L[ℝ] K) := (system m p D).inverse ((1,0),0)

def future (m : ℝ) (p : K) (D : V →L[ℝ] K) :=
  let w := raw m p D
  (Real.sqrt (-B m p w w))⁻¹ • w

lemma Frame.solve (h : Frame m y D n) : raw m y D = n.1.1⁻¹ • n := by
  apply h.invertible.inverse_apply_eq.mpr
  rw [map_smul]
  have he : system m y D n = ((n.1.1,0),0) := by
    refine Prod.ext (Prod.ext rfl h.radial) ?_
    exact ContinuousLinearMap.ext h.ortho
  rw [he]
  simp [h.time.ne']

lemma Frame.sign (h : Frame m y D n) :
    -B m y (raw m y D) (raw m y D) = (n.1.1⁻¹)^2 := by
  rw [h.solve,scale,swap,scale,h.unit]
  ring

theorem Frame.identify (h : Frame m y D n) : future m y D = n := by
  dsimp only [future]
  rw [h.sign,Real.sqrt_sq (inv_nonneg.mpr h.time.le),inv_inv,h.solve,smul_inv_smul₀ h.time.ne']

lemma regular_family {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {f : E → F →L[ℝ] G} {z : E}
    (h : ∀ w, ContDiffAt ℝ ∞ (fun x => f x w) z) : ContDiffAt ℝ ∞ f z :=
  contDiffWithinAt_univ.mp (contDiffWithinAt_clm_apply.mpr fun w =>
    contDiffWithinAt_univ.mpr (h w))

lemma metric_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {z : E}
    {P U W : E → K} (m : ℝ) (hp : -1 < value (P z))
    (h : ContDiffAt ℝ ∞ P z) (hu : ContDiffAt ℝ ∞ U z) (hw : ContDiffAt ℝ ∞ W z) :
    ContDiffAt ℝ ∞ (fun a => B m (P a) (U a) (W a)) z := by
  have ht : ContDiffAt ℝ ∞ (fun a => value (P a)) z := by unfold value;fun_prop
  obtain ⟨hc,ha⟩ := smooth m hp
  exact (((hc.comp z ht).mul ((hu.fst.fst.mul hw.fst.snd).add (hu.fst.snd.mul hw.fst.fst))).add
    ((ha.comp z ht).mul (hu.snd.inner ℝ hw.snd)))

theorem Frame.smooth {q : K} (h : Frame m q D n) (hq : -1 < value q) :
    ContDiffAt ℝ ∞ (fun z : K × (V →L[ℝ] K) => future m z.1 z.2) (q,D) := by
  have hc : ContDiffAt ℝ ∞ (fun z : K × (V →L[ℝ] K) => system m z.1 z.2) (q,D) := by
    apply regular_family
    intro v
    have hl : ContDiffAt ℝ ∞ (fun z : K × (V →L[ℝ] K) => lower m z.1 z.2 v) (q,D) := by
      apply regular_family
      intro w
      exact metric_comp (P := Prod.fst) m hq contDiffAt_fst (contDiffAt_const (c := v))
        (contDiffAt_snd.clm_apply (contDiffAt_const (c := w)))
    exact (contDiffAt_const.prodMk (contDiffAt_fst.snd.inner ℝ contDiffAt_const)).prodMk hl
  have hr : ContDiffAt ℝ ∞ (fun z : K × (V →L[ℝ] K) => raw m z.1 z.2) (q,D) :=
    (h.invertible.contDiffAt_map_inverse.comp (q,D) hc).clm_apply contDiffAt_const
  have hp : 0 < -B m q (raw m q D) (raw m q D) := by
    rw [h.sign]
    exact sq_pos_of_pos (inv_pos.mpr h.time)
  have hh := (metric_comp (P := Prod.fst) m hq contDiffAt_fst hr hr).neg
  exact ((hh.sqrt hp.ne').inv (Real.sqrt_pos.mpr hp).ne').smul hr
open Bundle FiberBundle
local notation "I₃" => 𝓡∂ 3
universe u
variable {X : Type u} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 3) X]
    [IsManifold I₃ ∞ X] {d : Data X} {A N : X → K}

theorem normal_smooth (hA : ContMDiff I₃ 𝓘(ℝ,K) ∞ A)
    (region : ∀ p, -1 < value (A p) ∧ ‖(A p).2‖ = 1)
    (ht : ∀ p, atPoint d m A p (N p)) : ContMDiff I₃ 𝓘(ℝ,K) ∞ N := by
  intro p
  let T := trivializationAt V (TangentSpace I₃ : X → Type _) p
  let M := inTangentCoordinates I₃ 𝓘(ℝ,K) id A (mfderiv I₃ 𝓘(ℝ,K) A) p
  have hj : ContMDiffAt I₃ 𝓘(ℝ,V →L[ℝ] K) ∞ M p :=
    (hA p).mfderiv_const (by simp)
  have fr (q : X) (hq : q ∈ T.baseSet) : Frame m (A q) (M q) (N q) := by
    have he (v : V) : M q v = mfderiv I₃ 𝓘(ℝ,K) A q (T.symm q v) := by
      let S := trivializationAt K (TangentSpace 𝓘(ℝ,K) : K → Type _) (A p)
      change S.continuousLinearMapAt ℝ (A q)
        (mfderiv I₃ 𝓘(ℝ,K) A q (T.symmL ℝ q v)) = _
      dsimp only [S]
      rw [TangentBundle.continuousLinearMapAt_model_space,T.symmL_apply hq]
      rfl
    obtain ⟨hn,hu,hr,ho,hg,_⟩ := ht q
    refine ⟨(region q).2,hn.1,hu,hr,?_,?_,?_⟩
    · intro v
      rw [he]
      exact (ho _).2
    · intro v
      rw [he]
      exact (ho _).1
    · intro v hv
      rw [he,← hg]
      apply d.g.pos
      rw [← T.linearEquivAt_symm_apply («R» := ℝ) q hq]
      intro he
      exact hv ((T.linearEquivAt ℝ q hq).symm.injective (he.trans (map_zero _).symm))
  have fi := fr p (mem_baseSet_trivializationAt V (TangentSpace I₃ : X → Type _) p)
  have hu := fi.smooth (region p).1
  have hi : ContMDiffAt I₃ 𝓘(ℝ,K) ∞ (fun q => future m (A q) (M q)) p :=
    hu.contMDiffAt.comp p ((hA p).prodMk_space hj)
  apply hi.congr_of_eventuallyEq
  filter_upwards [T.open_baseSet.mem_nhds (mem_baseSet_trivializationAt V
    (TangentSpace I₃ : X → Type _) p)] with q hq
  exact (fr q hq).identify.symm

end PenroseSpec.Kruskal
