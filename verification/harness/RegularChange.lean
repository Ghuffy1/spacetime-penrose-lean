import JSPPenrose.KruskalAngular
import JSPPenrose.SchwarzschildGraphCurvature

/-! Compatibility of the exterior metric with one regular double-null metric,
including the points of the horizon. This is an additional external audit. -/
noncomputable section
namespace OneMetric
open Manifold Set Filter
open JSPPenrose JSPPenrose.FixedProfileJet.ExhaustionData
open JSPPenrose.SchwarzschildGraph Robinson.Kruskal
open scoped ContDiff Manifold Topology RealInnerProductSpace
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "E" => (V × ℝ)
variable {m : ℝ} {z : E}

def ρ (z : E) := ‖z.1‖
def ℓ (m : ℝ) (z : E) := (1 - m/(2*ρ z)) / (1+m/(2*ρ z))
def direction (z : E) := (ρ z)⁻¹ • z.1
def nullMap (m : ℝ) (z : E) : Space := event m (ℓ m z) z.2 (direction z)

lemma bounds (hm : 0 < m) (hz : m/2 < ρ z) :
    0 < ρ z ∧ 0 < ℓ m z ∧ ℓ m z ^ 2 < 1 := by
  have hp : 0 < ρ z := by linarith
  have hi : 0 < m / (2 * ρ z) := by positivity
  have hu : m / (2 * ρ z) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have hl : 0 < ℓ m z := div_pos (by linarith) (by positivity)
  have hd : ℓ m z < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  exact ⟨hp,hl,by nlinarith⟩

lemma regular (hm : 0 < m) (hz : m/2 < ρ z) :
    ContDiffAt ℝ ∞ ρ z ∧ ContDiffAt ℝ ∞ (ℓ m) z ∧ ContDiffAt ℝ ∞ direction z ∧
      ContDiffAt ℝ ∞ (nullMap m) z := by
  obtain ⟨hr,_,hs⟩ := bounds hm hz
  have hn : z.1 ≠ 0 := norm_pos_iff.mp hr
  have h : ContDiffAt ℝ ∞ ρ z := (contDiffAt_norm ℝ hn).comp z contDiffAt_fst
  have l : ContDiffAt ℝ ∞ (ℓ m) z := by
    unfold ℓ
    fun_prop (disch := positivity)
  have a : ContDiffAt ℝ ∞ direction z := by
    unfold direction
    fun_prop (disch := positivity)
  refine ⟨h,l,a,?_⟩
  have hw := (weight_smooth hs).comp z l
  unfold nullMap event
  exact ((hw.mul ((contDiffAt_const.mul contDiffAt_snd).exp)).neg.prodMk
    (hw.mul ((contDiffAt_const.mul contDiffAt_snd).exp))).prodMk a

lemma sphere (hr : 0 < ρ z) : ‖direction z‖ = 1 := by
  rw [direction, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
  exact inv_mul_cancel₀ hr.ne'

lemma parameters (hm : 0 < m) (hr : 0 < ρ z) :
    ℓ m z * (2 * ρ z + m) = 2 * ρ z - m := by
  unfold ℓ
  field_simp

lemma radius_change (hm : 0 < m) (hz : m/2 < ρ z) (v : E) :
    fderiv ℝ (ℓ m) z v =
      4 * m / (2 * ρ z + m)^2 * fderiv ℝ ρ z v := by
  obtain ⟨hr,hl,_,_⟩ := regular hm hz
  have hp := (bounds hm hz).1
  have hu : ∀ᶠ t : ℝ in 𝓝 0, 0 < ρ (z + t • v) := by
    have hc : Continuous (fun t : ℝ => ρ (z + t • v)) := by unfold ρ; fun_prop
    apply hc.continuousAt.eventually
    simpa using (lt_mem_nhds hp)
  have hd := line_deriv (hr.differentiableAt (by simp)) v
  have h := line_deriv (hl.differentiableAt (by simp)) v
  have hi := ((h.mul ((hd.const_mul 2).add_const m))).unique
    (((hd.const_mul 2).sub_const m).congr_of_eventuallyEq
      (hu.mono fun _ ht => parameters hm ht))
  simp only [zero_smul,add_zero] at hi
  have h1 := parameters hm hp
  field_simp
  linear_combination (2*ρ z+m)*hi - 2*fderiv ℝ ρ z v*h1

lemma radial_split (hm : 0 < m) (hz : m/2 < ρ z) (v : E) :
    ‖v.1‖ ^ 2 = ρ z ^ 2 * ‖fderiv ℝ direction z v‖ ^ 2 + (fderiv ℝ ρ z v)^2 := by
  obtain ⟨hr,_,ha,_⟩ := regular hm hz
  have hp := (bounds hm hz).1
  have hu : ∀ᶠ t : ℝ in 𝓝 0, 0 < ρ (z + t • v) := by
    have hc : Continuous (fun t : ℝ => ρ (z + t • v)) := by unfold ρ; fun_prop
    apply hc.continuousAt.eventually
    simpa using (lt_mem_nhds hp)
  have hd := line_deriv (hr.differentiableAt (by simp)) v
  have h := line_deriv (ha.differentiableAt (by simp)) v
  have ht : ∀ᶠ t : ℝ in 𝓝 0, ⟪direction (z + t • v),direction (z + t • v)⟫ = 1 := by
    filter_upwards [hu] with t h
    rw [real_inner_self_eq_norm_sq,sphere h,one_pow]
  have hi := (h.inner ℝ h).unique ((hasDerivAt_const 0 (1:ℝ)).congr_of_eventuallyEq ht)
  simp only [zero_smul,add_zero] at hi
  rw [real_inner_comm (fderiv ℝ direction z v)] at hi
  have ho : ⟪fderiv ℝ direction z v, direction z⟫ = 0 := by linarith
  have hw : HasDerivAt (fun t : ℝ => z.1 + t • v.1) v.1 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const v.1).const_add z.1
  have hj : ∀ᶠ t : ℝ in 𝓝 0, ρ (z + t • v) • direction (z + t • v) = z.1 + t • v.1 := by
    filter_upwards [hu] with t h
    rw [direction,smul_inv_smul₀ h.ne']
    rfl
  have ho' := (hd.smul h).unique (hw.congr_of_eventuallyEq hj)
  simp only [zero_smul,add_zero] at ho'
  have he := congrArg (fun a : V => ‖a‖^2) ho'
  simp only [norm_add_sq_real,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,
    real_inner_smul_left,real_inner_smul_right,sphere hp,ho] at he
  linarith

lemma express (hm : 0 < m) (hp : 0 < ρ z) :
    1 - ℓ m z ^ 2 = 8 * m * ρ z / (2 * ρ z + m)^2 := by
  rw [show ℓ m z = (2*ρ z-m)/(2*ρ z+m) from
    (eq_div_iff (by positivity)).mpr (parameters hm hp)]
  field_simp
  ring

lemma polar (hm : 0 < m) (hz : m/2 < ρ z) (v : E) :
    square m (ℓ m z ^ 2) (fderiv ℝ (nullMap m) z v) = metric m z.1 v v := by
  obtain ⟨hp,hl,hs⟩ := bounds hm hz
  obtain ⟨_,hL,ha,hg⟩ := regular hm hz
  have hj := square_curve (L := ℓ m) (T := Prod.snd) (A := direction)
    hm hl hs (hL.differentiableAt (by simp)) differentiableAt_snd
    (ha.differentiableAt (by simp)) (hg.differentiableAt (by simp))
    (EventuallyEq.rfl) v
  rw [hj,metric,real_inner_self_eq_norm_sq,radial_split hm hz v,
    fderiv_snd,show (ContinuousLinearMap.snd ℝ V ℝ) v = v.2 from rfl,radiusOfNorm,radius_change hm hz,
    express hm hp,spatialFactor]
  have hf : phi m z.1 = (2 * ρ z + m)/(2*ρ z) := by
    change 1 + m/(2*ρ z) = _
    field_simp
  rw [hf, show lapseSq m z.1 = ℓ m z ^ 2 from rfl]
  field_simp
  ring

theorem isometry (hm : 0 < m) (hz : m/2 < ρ z) (v w : E) :
    bil m (ℓ m z ^ 2) (fderiv ℝ (nullMap m) z v) (fderiv ℝ (nullMap m) z w) =
      metric m z.1 v w := by
  have hi := polar hm hz (v+w)
  rw [map_add,polarize,polar hm hz,polar hm hz] at hi
  simp only [metric,Prod.fst_add,Prod.snd_add,inner_add_left,inner_add_right,
    real_inner_comm w.1 v.1] at hi ⊢
  linarith only [hi]

end OneMetric



/-!
# Second derivatives of the exterior change of coordinates

The first lemmas adapt the three-dimensional calculation in KruskalNormRate,
KruskalVariation, KruskalTwoJet and KruskalAngular to a four-dimensional source.
In the last identity the test vector is arbitrary. It can be the future unit
normal to a spacelike graph.
-/
noncomputable section
namespace OneMetric
open Manifold Set Filter
open JSPPenrose JSPPenrose.FixedProfileJet.ExhaustionData
open JSPPenrose.SchwarzschildGraph Robinson.Kruskal
open scoped ContDiff Manifold Topology RealInnerProductSpace
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "E" => (V × ℝ)
variable {m : ℝ} {z : E}


open ContinuousLinearMap
lemma norm_rateFour {g : E → Space} {N : E → ℝ} {p : E}
    (hg : DifferentiableAt ℝ g p) (hN : DifferentiableAt ℝ N p)
    (hs : N p < 1) (he : product ∘ g =ᶠ[𝓝 p] capacity ∘ N) (v : E) :
    changeNorm (N p) (g p) (fderiv ℝ g p v) = fderiv ℝ N p v := by
  have ht : Tendsto (fun r : ℝ => p + r • v) (𝓝 0) (𝓝 p) := by
    have hc : Continuous (fun r : ℝ => p + r • v) := by fun_prop
    simpa using (hc.continuousAt (x := 0)).tendsto
  have hv : N (p+(0:ℝ) • v) < 1 := by simpa using hs
  have hn := (capacity_deriv hv).comp (h := fun r : ℝ => N (p + r • v)) 0 (line_deriv hN v)
  have hh := (product_diff (line_deriv hg v)).unique
    (hn.congr_of_eventuallyEq (ht.eventually he))
  simp only [zero_smul,add_zero] at hh
  rw [changeNorm,hh,mul_comm,mul_div_cancel_right₀ _ (slope_pos hs).ne']

lemma movingFour (m : ℝ) {Y₁ W : E → Space} {N : E → ℝ} {p : E}
    (hn : N p < 1) (hN : DifferentiableAt ℝ N p) (hv : DifferentiableAt ℝ Y₁ p)
    (hw : DifferentiableAt ℝ W p) (d : E) :
    fderiv ℝ (fun z => bil m (N z) (Y₁ z) (W z)) p d =
      fderiv ℝ N p d * dot m (N p) (Y₁ p) (W p) +
        bil m (N p) (fderiv ℝ Y₁ p d) (W p) + bil m (N p) (Y₁ p) (fderiv ℝ W p d) := by
  have hd : DifferentiableAt ℝ (fun z => bil m (N z) (Y₁ z) (W z)) p := by
    have ha := ((alpha_smooth m hn).differentiableAt (by simp)).comp p hN
    have hb := ((beta_smooth m hn).differentiableAt (by simp)).comp p hN
    exact (ha.mul ((hv.fst.fst.mul hw.fst.snd).add (hv.fst.snd.mul hw.fst.fst))).add
      (hb.mul (hv.snd.inner ℝ hw.snd))
  have h1 : N (p+(0:ℝ) • d) < 1 := by simpa using hn
  have he := (line_deriv hd d).unique
    (bil_deriv m h1 (line_deriv hN d) (line_deriv hv d) (line_deriv hw d))
  simpa only [zero_smul,add_zero] using he

variable {g : E → Space} {N : E → ℝ} {p : E}
def velFour (g : E → Space) (v : E) (p : E) := fderiv ℝ g p v
def secondFour (g : E → Space) (p v w : E) := fderiv ℝ (velFour g w) p v

lemma vel_regFour (hg : ContDiffAt ℝ ∞ g p) (v : E) :
    ContDiffAt ℝ ∞ (velFour g v) p :=
  (hg.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const

lemma second_eqFour (hg : ContDiffAt ℝ ∞ g p) (v w : E) :
    secondFour g p v w = fderiv ℝ (fderiv ℝ g) p v w := by
  have hd := (hg.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  unfold secondFour velFour
  rw [fderiv_clm_apply hd (differentiableAt_const w)]
  simp

lemma second_symmFour (hg : ContDiffAt ℝ ∞ g p) (v w : E) :
    secondFour g p v w = secondFour g p w v := by
  rw [second_eqFour hg,second_eqFour hg]
  exact (hg.isSymmSndFDerivAt (by simp)).eq v w

theorem tangent_rateFour (m : ℝ) (hg : ContDiffAt ℝ ∞ g p) (hN : DifferentiableAt ℝ N p)
    (hs : N p < 1) (he : product ∘ g =ᶠ[𝓝 p] capacity ∘ N) (v w : E) :
    acceleration m (N p) (g p) (velFour g v p) (secondFour g p v v) (velFour g w p) =
      2*fderiv ℝ (fun z => bil m (N z) (velFour g v z) (velFour g w z)) p v -
      fderiv ℝ (fun z => bil m (N z) (velFour g v z) (velFour g v z)) p w := by
  have hd (u) := (vel_regFour hg u).differentiableAt (by simp)
  have ht (u) : changeNorm (N p) (g p) (velFour g u p) = fderiv ℝ N p u :=
    norm_rateFour (hg.differentiableAt (by simp)) hN hs he u
  rw [movingFour m hs hN (hd v) (hd w),movingFour m hs hN (hd v) (hd v),acceleration,ht,ht]
  have hj : fderiv ℝ (velFour g v) p w = secondFour g p v w := second_symmFour hg _ _
  rw [hj,bil_symm _ _ (secondFour g p v w) (velFour g v p)]
  unfold secondFour
  ring

lemma angle_orthogonalFour (hg : DifferentiableAt ℝ g p)
    (h : ∀ᶠ y in 𝓝 p, ‖(g y).2‖ = 1) (v : E) :
    inner ℝ (g p).2 (fderiv ℝ g p v).2 = 0 := by
  have hv := (rates (line_deriv hg v)).2.2
  have ht : Tendsto (fun r : ℝ => p + r • v) (𝓝 0) (𝓝 p) := by
    have hc : Continuous (fun r : ℝ => p + r • v) := by fun_prop
    simpa using (hc.continuousAt (x := 0)).tendsto
  have he : (fun r : ℝ => inner ℝ (g (p+r • v)).2 (g (p+r • v)).2) =ᶠ[𝓝 0] fun _ => 1 := by
    filter_upwards [ht.eventually h] with r hr
    rw [real_inner_self_eq_norm_sq,hr,one_pow]
  have hq := (hv.inner ℝ hv).unique ((hasDerivAt_const (0:ℝ) (1:ℝ)).congr_of_eventuallyEq he)
  simp only [zero_smul,add_zero] at hq
  rw [real_inner_comm (fderiv ℝ g p v).2] at hq
  rw [real_inner_comm]
  linarith only [hq]


lemma dual_rate (hm : 0 < m) (hz : m/2 < ρ z) (v w u : E) :
    fderiv ℝ (fun y : E => bil m (ℓ m y ^ 2)
      (velFour (nullMap m) v y) (velFour (nullMap m) w y)) z u =
    fderiv ℝ (fun x => metric m x v w) z.1 u.1 := by
  have hl : ∀ᶠ y in 𝓝 z, m/2 < ρ y := (regular hm hz).1.continuousAt.eventually (lt_mem_nhds hz)
  have he : (fun y : E => bil m (ℓ m y ^ 2)
      (velFour (nullMap m) v y) (velFour (nullMap m) w y)) =ᶠ[𝓝 z]
        (fun x => metric m x v w) ∘ Prod.fst := hl.mono fun _ h => isometry hm h v w
  obtain ⟨hb,hn⟩ := smooth_coefficients hm (x := z.1) hz
  have hf : DifferentiableAt ℝ (fun x => metric m x v w) z.1 :=
    ((hb.differentiableAt (by simp)).mul_const _).sub
      (((hn.differentiableAt (by simp)).mul_const _).mul_const _)
  rw [he.fderiv_eq, fderiv_comp z hf differentiableAt_fst, fderiv_fst]
  rfl

theorem connection_change (hm : 0 < m) (hz : m/2 < ρ z) (v n : E) :
    acceleration m (ℓ m z ^ 2) (nullMap m z) (velFour (nullMap m) v z)
      (secondFour (nullMap m) z v v) (velFour (nullMap m) n z) =
    2 * metric m z.1 (connection m z.1 v v) n := by
  obtain ⟨_,hl,_,hg⟩ := regular hm hz
  have hs := (bounds hm hz).2.2
  have hN : DifferentiableAt ℝ (fun y => ℓ m y ^ 2) z := (hl.differentiableAt (by simp)).pow _
  have he : product ∘ nullMap m =ᶠ[𝓝 z] capacity ∘ (fun y => ℓ m y ^ 2) :=
    Eventually.of_forall fun y => radius_eq m (ℓ m y) y.2 (direction y)
  rw [tangent_rateFour m hg hN hs he, dual_rate hm hz, dual_rate hm hz,
    schwarzschild_koszul hm (x := z.1) hz]
  ring

lemma time_generator (hm : 0 < m) (hz : m/2 < ρ z) :
    fderiv ℝ (nullMap m) z (0,1) = generator m (nullMap m z) := by
  obtain ⟨_,hl,hs⟩ := bounds hm hz
  have hd := line_deriv ((regular hm hz).2.2.2.differentiableAt (by simp)) ((0,1) : E)
  have h := rate_deriv m (L := fun _ => ℓ m z) (s := 0) hl hs
    (hasDerivAt_const 0 _) ((hasDerivAt_id' (0:ℝ)).const_add z.2)
    (hasDerivAt_const 0 (direction z))
  have he : (fun t : ℝ => nullMap m (z + t • ((0,1) : E))) =
      fun t : ℝ => event m (ℓ m z) (z.2 + t) (direction z) := by
    ext t <;> simp [nullMap, ℓ, ρ, direction]
  rw [he] at hd
  rw [hd.unique h]
  simp [Robinson.Kruskal.rate, generator, nullMap, event]
  constructor <;> ring

lemma future_normal (hm : 0 < m) (hz : m/2 < ρ z) (n : E)
    (ht : 0 < n.2) (hu : metric m z.1 n n = -1) :
    let w := fderiv ℝ (nullMap m) z n
    bil m (ℓ m z ^ 2) w w = -1 ∧ 0 < w.1.1 ∧ 0 < w.1.2 := by
  dsimp only
  have h := (isometry hm hz n n).trans hu
  have hb := bounds hm hz
  have hp : 0 < Robinson.Kruskal.weight (ℓ m z) := mul_pos (factor_pos hb.2.2) hb.2.1
  have hl : (nullMap m z).1.1 < 0 := neg_neg_of_pos (mul_pos hp (Real.exp_pos _))
  have hr : 0 < (nullMap m z).1.2 := mul_pos hp (Real.exp_pos _)
  refine ⟨h,future_oriented hm hl hr h ?_⟩
  rw [← time_generator hm hz,isometry hm hz,metric]
  simp only [inner_zero_left,mul_zero,zero_sub,mul_one]
  have hlap : 0 < lapseSq m z.1 := sq_pos_of_pos hb.2.1
  exact neg_lt_zero.mpr (mul_pos hlap ht)

lemma angular (hm : 0 < m) (hz : m/2 < ρ z) (n : E) :
    inner ℝ (nullMap m z).2 (fderiv ℝ (nullMap m) z n).2 = 0 := by
  have hr := regular hm hz
  apply angle_orthogonalFour (hr.2.2.2.differentiableAt (by simp)) _ n
  exact (hr.1.continuousAt.eventually (lt_mem_nhds (bounds hm hz).1)).mono
    fun y h => sphere h

variable {H : V → ℝ} {x : V}

def immersion (m : ℝ) (H : V → ℝ) := nullMap m ∘ graph H
lemma graph_smooth (h : ContDiffAt ℝ ∞ H x) : ContDiffAt ℝ ∞ (graph H) x :=
  contDiffAt_id.prodMk h

lemma push (hm : 0 < m) (hx : m/2 < ‖x‖) (h : DifferentiableAt ℝ H x) (v : V) :
    fderiv ℝ (immersion m H) x v =
      fderiv ℝ (nullMap m) (graph H x) (tangent H x v) := by
  have hz : m/2 < ρ (graph H x) := hx
  rw [immersion, fderiv_comp x ((regular hm hz).2.2.2.differentiableAt (by simp))
    (differentiableAt_id.prodMk h),comp_apply,graph_derivative h]

lemma push_two (hm : 0 < m) (hx : m/2 < ‖x‖) (h : ContDiffAt ℝ ∞ H x) (v : V) :
    second (immersion m H) x v v =
      secondFour (nullMap m) (graph H x) (tangent H x v) (tangent H x v) +
      fderiv ℝ (nullMap m) (graph H x) (fderiv ℝ (fun y => tangent H y v) x v) := by
  have hz : m/2 < ρ (graph H x) := hx
  have hs := (regular hm hz).2.2.2
  have hd := (hs.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have he : vel (immersion m H) v =ᶠ[𝓝 x]
      fun y => (fderiv ℝ (nullMap m) ∘ graph H) y (tangent H y v) := by
    filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds hx),
      (h.of_le (show (1 : WithTop ℕ∞) ≤ ∞ by norm_num)).eventually (by norm_num)] with y hy hj
    exact push hm hy hj.differentiableAt_one v
  have hg := (graph_smooth h).differentiableAt (by simp)
  have hv : DifferentiableAt ℝ (fun y => tangent H y v) x :=
    (differentiableAt_const v).prodMk
      ((h.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp) |>.clm_apply
        (differentiableAt_const v))
  rw [second,he.fderiv_eq, fderiv_clm_apply (hd.comp x hg) hv,
    fderiv_comp x hd hg,second_eqFour hs]
  simp [add_comm,graph_derivative (h.differentiableAt (by simp))]


lemma metric_flip (m : ℝ) (x : V) (v w : E) :
    metric m x v w = metric m x w v := by
  rw [metric,metric,real_inner_comm]
  ring

lemma metric_left (m : ℝ) (x : V) (v u w : E) :
    metric m x (v+u) w = metric m x v w + metric m x u w := by
  simp only [metric,Prod.fst_add,Prod.snd_add,inner_add_left]
  ring

/-- Twice the pairing of the covariant acceleration along the given vector and
the normal. The expression on the left is in Kruskal coordinates. -/
theorem graph_change (hm : 0 < m) (hx : m/2 < ‖x‖) (h : ContDiffAt ℝ ∞ H x)
    (v : V) (n : E) :
    Robinson.Patch.bending m (immersion m H) (ℓ m (graph H x) ^ 2) x v
      (fderiv ℝ (nullMap m) (graph H x) n) =
    2 * metric m x n (graphAcceleration m H x v v) := by
  have hz : m/2 < ρ (graph H x) := hx
  have hi := connection_change hm hz (tangent H x v) n
  change acceleration m _ (nullMap m (graph H x)) (fderiv ℝ (immersion m H) x v)
      (second (immersion m H) x v v) _ = _
  rw [push hm hx (h.differentiableAt (by simp)),push_two hm hx h,
    acceleration,bil_add,isometry hm hz,metric_flip m x n,graphAcceleration,metric_left]
  unfold acceleration velFour at hi
  change 2 * bil m _ _ _ + _ - _ = 2 * metric m x (connection m x _ _) n at hi
  change 2 * (_ + metric m x _ n) + _ - _ = _
  linarith only [hi]

end OneMetric
