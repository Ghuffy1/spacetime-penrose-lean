import JSPPenrose.KruskalFirst

/-!
# From the acceleration to the derivative of the unit normal

Differentiate orthogonality against a fixed coordinate direction near a
point of the slice. Symmetry of the coordinate Hessian and polarization
supply the ordered normal derivative formula for every pair of vectors.
The argument includes boundary points.
-/
noncomputable section
namespace PenroseSpec.Kruskal
open Manifold Set Filter
open scoped ContDiff Manifold Topology RealInnerProductSpace
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 180000

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "K" => (ℝ × ℝ) × V
local notation "I₃" => 𝓡∂ 3
local notation "D" => mvfderiv (I := 𝓡∂ 3)

universe u
variable {X : Type u} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 3) X]
    [IsManifold I₃ ∞ X]


def triple (m : ℝ) (t : K × K × K) := metric m t.1 t.2.1 t.2.2

lemma triple_diff (m : ℝ) {y : K} (hy : -1 < value y) (a b : K) :
    DifferentiableAt ℝ (triple m) (y,a,b) := by
  obtain ⟨h₁,h₂⟩ := smooth m hy
  have hc := h₁.differentiableAt (by simp)
  have ha := h₂.differentiableAt (by simp)
  have hj : DifferentiableAt ℝ (fun t : K × K × K => value t.1) (y,a,b) := by
    unfold value
    fun_prop
  have hs : DifferentiableAt ℝ (fun t : K × K × K =>
      t.2.1.1.1 * t.2.2.1.2 + t.2.1.1.2 * t.2.2.1.1) (y,a,b) := by fun_prop
  have f : DifferentiableAt ℝ (fun t : K × K × K => t.2.1.2) (y,a,b) := by fun_prop
  have g : DifferentiableAt ℝ (fun t : K × K × K => t.2.2.2) (y,a,b) := by fun_prop
  exact ((hc.comp (f:=fun t : K × K × K => value t.1) (y,a,b) hj).mul hs).add ((ha.comp (f:=fun t : K × K × K => value t.1) (y,a,b) hj).mul (f.inner ℝ g))

lemma move {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (x v : E) :
    HasDerivAt (fun t : ℝ => x+t • v) v 0 := by
  simpa using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x

lemma triple_rate (m : ℝ) {y : K} (hy : -1 < value y) (a b u v w : K) :
    fderiv ℝ (triple m) (y,a,b) (u,v,w) =
      variation m y u a b + metric m y v b + metric m y a w := by
  have hs := triple_diff m hy a b
  let f := fun t : ℝ => (y+t • u,a+t • v,b+t • w)
  have hf : HasDerivAt f (u,v,w) 0 := (move y u).prodMk ((move a v).prodMk (move b w))
  have h₀ : f 0 = (y,a,b) := by simp [f]
  have hf' := hs.hasFDerivAt.comp_hasDerivAt_of_eq (0:ℝ) hf h₀.symm
  apply hf'.unique
  have hd := product_rate y u
  obtain ⟨h₁,h₂⟩ := smooth m hy
  have hj : value (y+(0:ℝ) • u) = value y := by simp
  have hc := (h₁.differentiableAt (by simp)).hasDerivAt.comp_of_eq (0:ℝ) hd hj.symm
  have ha := (h₂.differentiableAt (by simp)).hasDerivAt.comp_of_eq (0:ℝ) hd hj.symm
  have hsq := ((move a.1.1 v.1.1).mul (move b.1.2 w.1.2)).add
    ((move a.1.2 v.1.2).mul (move b.1.1 w.1.1))
  have hin := HasDerivAt.inner ℝ (move a.2 v.2) (move b.2 w.2)
  have h := (hc.mul hsq).add (ha.mul hin)
  convert h using 1
  · rfl
  · simp only [metric,variation,pairing,Pi.add_apply,Pi.mul_apply,Function.comp_apply,zero_smul,add_zero]
    ring

omit [IsManifold I₃ ∞ X] in
lemma pair_D {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : X → E} {g : X → F} {x : X}
    (hf : MDifferentiableAt I₃ 𝓘(ℝ,E) f x) (hg : MDifferentiableAt I₃ 𝓘(ℝ,F) g x)
    (v : T x) : D (fun q => (f q,g q)) x v = (D f x v,D g x v) := by
  have hd : HasMFDerivAt I₃ 𝓘(ℝ,E × F) (fun q => (f q,g q)) x
      ((D f x).prod (D g x)) := by
    have h := hf.hasMFDerivAt
    have k := hg.hasMFDerivAt
    exact ⟨hf.continuousAt.prodMk_nhds hg.continuousAt,h.2.prodMk k.2⟩
  unfold mvfderiv
  rw [hd.mfderiv]
  rfl

variable {m : ℝ} {A N B : X → K} {p : X}

omit [IsManifold I₃ ∞ X] in
lemma metric_deriv_zero (hy : -1 < value (A p))
    (hA : MDifferentiableAt I₃ 𝓘(ℝ,K) A p) (hN : MDifferentiableAt I₃ 𝓘(ℝ,K) N p)
    (hB : MDifferentiableAt I₃ 𝓘(ℝ,K) B p)
    (he : ∀ᶠ q in 𝓝 p, metric m (A q) (N q) (B q) = 0) (v : T p) :
    variation m (A p) (D A p v) (N p) (B p) +
      metric m (A p) (D N p v) (B p) + metric m (A p) (N p) (D B p v) = 0 := by
  let F := fun q => (A q,N q,B q)
  have hF : MDifferentiableAt I₃ 𝓘(ℝ,K × K × K) F p := hA.prodMk_space (hN.prodMk_space hB)
  have heq : triple m ∘ F =ᶠ[𝓝 p] (fun _ => (0:ℝ)) := he
  have dh : D F p v = (D A p v,D N p v,D B p v) := by
    exact (pair_D hA (hN.prodMk_space hB) v).trans (congrArg (Prod.mk _) (pair_D hN hB v))
  have hx : mfderiv I₃ 𝓘(ℝ,ℝ) (triple m ∘ F) p v = 0 := by
    rw [heq.mfderiv_eq,mfderiv_const]
    rfl
  have hj : MDifferentiableAt 𝓘(ℝ,K × K × K) 𝓘(ℝ,ℝ) (triple m) (F p) :=
    (triple_diff m hy (N p) (B p)).mdifferentiableAt
  rw [mfderiv_comp _ hj hF,mfderiv_eq_fderiv,ContinuousLinearMap.comp_apply] at hx
  change fderiv ℝ (triple m) (F p) (D F p v) = 0 at hx
  rw [dh] at hx
  exact (triple_rate m hy _ _ _ _ _).symm.trans hx

variable {c : X → V} {G : V → K}

omit [IsManifold I₃ ∞ X] in
lemma coordinate_rate (he : A =ᶠ[𝓝 p] G ∘ c)
    (hc : MDifferentiableAt I₃ 𝓘(ℝ,V) c p) (hg : DifferentiableAt ℝ G (c p))
    (v : T p) : D A p v = fderiv ℝ G (c p) (D c p v) := by
  unfold mvfderiv
  rw [he.mfderiv_eq,mfderiv_comp _ hg.mdifferentiableAt hc,mfderiv_eq_fderiv]
  rfl

lemma local_orthogonality
    (hinj : ∀ q, Function.Injective (D A q))
    (ho : ∀ (q : X) (v : T q), metric m (A q) (N q) (D A q v) = 0)
    (hc : chartAtPoint c p) (hg : ContDiffAt ℝ ∞ G (c p)) (he : A =ᶠ[𝓝 p] G ∘ c)
    (b : V) :
    ∀ᶠ q in 𝓝 p, metric m (A q) (N q) (fderiv ℝ G (c q) b) = 0 := by
  have h₁ : ∀ᶠ q in 𝓝 p, ContMDiffAt I₃ 𝓘(ℝ,V) 1 c q :=
    (contMDiffAt_iff_contMDiffAt_nhds (by simp)).1 (hc.1.of_le (by simp))
  have h₂ : ∀ᶠ z in 𝓝 (c p), ContDiffAt ℝ 1 G z :=
    (hg.of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)).eventually (by simp)
  filter_upwards [h₁,hc.1.continuousAt.eventually h₂,he.eventuallyEq_nhds] with q hq h₃ h₄
  have eq := coordinate_rate h₄ (hq.mdifferentiableAt one_ne_zero)
    (h₃.differentiableAt one_ne_zero)
  have hs : Function.Surjective (D c q) := by
    apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (D c q).toLinearMap) rfl).mp
    intro v w hw
    apply hinj q
    rw [eq,eq]
    exact congrArg (fderiv ℝ G (c q)) hw
  obtain ⟨u,hu⟩ := hs b
  simpa only [eq,hu] using ho q u

def velocity (G : V → K) (b : V) (x : V) := fderiv ℝ G x b
def hess (G : V → K) (x a b : V) := fderiv ℝ (fderiv ℝ G) x a b

lemma speed {x : V} (hg : ContDiffAt ℝ ∞ G x) (b : V) :
    ContDiffAt ℝ ∞ (velocity G b) x :=
  (hg.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const

lemma speed_deriv {x : V} (hg : ContDiffAt ℝ ∞ G x) (a b : V) :
    fderiv ℝ (velocity G b) x a = hess G x a b := by
  have hd := (hg.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  unfold velocity hess
  rw [fderiv_clm_apply hd (differentiableAt_const b)]
  simp

theorem differentiated
    (hinj : ∀ q, Function.Injective (D A q))
    (ho : ∀ (q : X) (v : T q), metric m (A q) (N q) (D A q v) = 0)
    (hy : -1 < value (A p))
    (hA : ContMDiff I₃ 𝓘(ℝ,K) ∞ A) (hN : ContMDiff I₃ 𝓘(ℝ,K) ∞ N)
    (hc : chartAtPoint c p) (hg : ContDiffAt ℝ ∞ G (c p)) (he : A =ᶠ[𝓝 p] G ∘ c)
    (v w : T p) :
    variation m (A p) (D A p v) (N p) (D A p w) +
      metric m (A p) (D N p v) (D A p w) +
        metric m (A p) (N p) (hess G (c p) (D c p v) (D c p w)) = 0 := by
  let b := D c p w
  have hq := hc.1.mdifferentiableAt (by simp)
  have ht := (speed hg b).differentiableAt (by simp)
  have h := metric_deriv_zero (B := velocity G b ∘ c) hy
    (hA.mdifferentiable (by simp) p) (hN.mdifferentiable (by simp) p)
    (ht.mdifferentiableAt.comp p hq) (local_orthogonality hinj ho hc hg he b) v
  have he₁ : (velocity G b ∘ c) p = D A p w :=
    (coordinate_rate he hq (hg.differentiableAt (by simp)) w).symm
  have he₂ : D (velocity G b ∘ c) p v = hess G (c p) (D c p v) b :=
    (coordinate_rate (A:=velocity G b ∘ c) Filter.EventuallyEq.rfl hq ht v).trans
      (speed_deriv hg _ _)
  rw [he₁,he₂] at h
  exact h

lemma pair_flip (m : ℝ) (y v w : K) : metric m y v w = metric m y w v := by
  unfold metric pairing
  rw [real_inner_comm v.2]
  ring

lemma var_flip (m : ℝ) (y u v w : K) :
    variation m y u v w = variation m y u w v := by
  unfold variation pairing
  rw [real_inner_comm v.2]
  ring

lemma pair_add (m : ℝ) (y u v w : K) :
    metric m y (u+v) w = metric m y u w + metric m y v w := by
  simp only [metric,pairing,Prod.fst_add,Prod.snd_add,inner_add_left]
  ring

lemma var_first (m : ℝ) (y u v w t : K) :
    variation m y (u+v) w t = variation m y u w t + variation m y v w t := by
  simp only [variation,tangentValue,Prod.fst_add,Prod.snd_add]
  ring

lemma var_middle (m : ℝ) (y u v w t : K) :
    variation m y u (v+w) t = variation m y u v t + variation m y u w t := by
  simp only [variation,pairing,Prod.fst_add,Prod.snd_add,inner_add_left]
  ring

lemma var_last (m : ℝ) (y u v w t : K) :
    variation m y u v (w+t) = variation m y u v w + variation m y u v t := by
  simp only [variation,pairing,Prod.fst_add,Prod.snd_add,inner_add_right]
  ring

theorem polarized {x : V} (hg : ContDiffAt ℝ ∞ G x) (a b : V) (m : ℝ) (n : K) :
    let u := fderiv ℝ G x a
    let v := fderiv ℝ G x b
    let y := G x
    (bending m G x n a + bending m G x n b - bending m G x n (a+b))/4 =
      -metric m y n (hess G x a b) -
        (variation m y u n v + variation m y v u n - variation m y n u v)/2 := by
  have h : hess G x b a = hess G x a b := (hg.isSymmSndFDerivAt (by simp)).eq b a
  have hsum : hess G x (a+b) (a+b) = (hess G x a a + hess G x a b) +
      (hess G x b a + hess G x b b) := by
    simp only [hess,map_add,add_apply]
    ac_rfl
  have ident (t : V) : bending m G x n t =
      2 * metric m (G x) (hess G x t t) n +
      2 * variation m (G x) (fderiv ℝ G x t) (fderiv ℝ G x t) n -
      variation m (G x) n (fderiv ℝ G x t) (fderiv ℝ G x t) := by
    rw [← speed_deriv hg]
    rfl
  dsimp only
  rw [ident,ident,ident,hsum,h,map_add]
  simp only [pair_add,var_first,var_middle,var_last]
  rw [pair_flip m _ n (hess G x a b),
    var_flip m _ (fderiv ℝ G x a) (fderiv ℝ G x b) n,
    var_flip m _ n (fderiv ℝ G x b) (fderiv ℝ G x a)]
  ring

theorem normal_derivative {d : Data X}
    (hinj : ∀ q, Function.Injective (D A q))
    (hy : -1 < value (A p))
    (hA : ContMDiff I₃ 𝓘(ℝ,K) ∞ A) (hN : ContMDiff I₃ 𝓘(ℝ,K) ∞ N)
    (ht : ∀ q, atPoint d m A q (N q)) (v w : T p) :
    d.k p v w = secondForm m A N p v w := by
  have ho (q : X) (u : T q) : metric m (A q) (N q) (D A q u) = 0 :=
    ((ht q).2.2.2.1 u).1
  obtain ⟨_,_,_,_,_,c,G,hc,hg,he,hk⟩ := ht p
  have hd := differentiated hinj ho hy hA hN hc hg he v w
  have hc' := coordinate_rate he (hc.1.mdifferentiableAt (by simp))
    (hg.differentiableAt (by simp))
  have hw := polarized hg (D c p v) (D c p w) m (N p)
  dsimp only at hw
  have heq : G (c p) = A p := he.eq_of_nhds.symm
  rw [← hc' v,← hc' w,heq] at hw
  refine (hk v w).trans (hw.trans ?_)
  unfold secondForm dg
  dsimp only
  rw [(metric_rate m hy _ _ _).deriv,(metric_rate m hy _ _ _).deriv,
    (metric_rate m hy _ _ _).deriv]
  linarith only [hd]

theorem to_direct (d : Data X) (m : ℝ) (h : realization d m) : direct d m := by
  obtain ⟨hm,A,N,hproper,hemb,hA,hi,hregion,hint,hbd,hN,ht⟩ := h
  refine ⟨hm,A,N,hproper,hemb,hA,hi,hN,hint,hbd,fun p => ?_⟩
  obtain ⟨hp,hq⟩ := hregion p
  obtain ⟨hn,hu,hs,ho,hg,_⟩ := ht p
  exact ⟨hp,hq,hn.1,hn.2,hs,hu,fun v => ⟨(ho v).2,(ho v).1⟩,
    fun v w => ⟨hg v w,normal_derivative hi hp hA hN ht v w⟩⟩

end PenroseSpec.Kruskal
