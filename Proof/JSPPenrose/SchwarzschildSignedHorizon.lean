module
public import JSPPenrose.SchwarzschildOriginalTensors

@[expose] public section
noncomputable section
namespace JSPPenrose.SchwarzschildGraph
open Set
open scoped Topology ContDiff

def kappa (m : ℝ) := 1 / (4*m)
def radiusOfNorm (m N : ℝ) := 2*m / (1-N)
def horizonFactor (N : ℝ) := Real.exp (1/(2*(1-N))) / Real.sqrt (1-N)

/-- Standard Schwarzschild exterior null coordinates (U,V), with U<0<V. -/
def kruskal (m R T : ℝ) : ℝ × ℝ :=
  (-Real.exp ((R-T)/(4*m)) * Real.sqrt (R/(2*m)-1),
    Real.exp ((R+T)/(4*m)) * Real.sqrt (R/(2*m)-1))

theorem kruskal_lapse_coordinates {m N : ℝ} (hm : 0 < m) (hN : 0 < N) (hn : N < 1) (T : ℝ) :
    kruskal m (radiusOfNorm m N) T =
      (-(horizonFactor N * Real.sqrt N * Real.exp (-kappa m*T)),
        horizonFactor N * Real.sqrt N * Real.exp (kappa m*T)) := by
  have hd : 0 < 1-N := by linarith
  have hr : radiusOfNorm m N/(2*m)-1 = N/(1-N) := by unfold radiusOfNorm; field_simp; ring
  have hu : (radiusOfNorm m N-T)/(4*m) = 1/(2*(1-N)) + -kappa m*T := by
    unfold radiusOfNorm kappa; field_simp; ring
  have hv : (radiusOfNorm m N+T)/(4*m) = 1/(2*(1-N)) + kappa m*T := by
    unfold radiusOfNorm kappa; field_simp; ring
  unfold kruskal horizonFactor
  rw [hr,hu,hv,Real.exp_add,Real.exp_add,Real.sqrt_div hN.le]
  apply Prod.ext <;> dsimp <;> ring

/-- The two regular branches with arbitrary smooth remainder B. True is the
future-horizon branch (U=0, V>0); false is the past branch (V=0, U<0). -/
def regularBranch (future : Bool) (m N B : ℝ) : ℝ × ℝ :=
  (-(horizonFactor N*Real.exp (-kappa m*B)) * (if future then N else 1),
    (horizonFactor N*Real.exp (kappa m*B)) * (if future then 1 else N))

theorem signed_kruskal_graph {m N : ℝ} (hm : 0 < m) (hN : 0 < N) (hn : N < 1)
    (future : Bool) (B : ℝ) :
    kruskal m (radiusOfNorm m N) (-(if future then (1:ℝ) else -1)/(2*kappa m)*Real.log N+B) =
      regularBranch future m N B := by
  have hk : 0 < kappa m := by unfold kappa; positivity
  have hs : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN
  have hsq := Real.sq_sqrt hN.le
  have hex : Real.exp (Real.log N / 2) = Real.sqrt N := by
    rw [Real.sqrt_eq_rpow,Real.rpow_def_of_pos hN]; congr 1; ring
  have hinv : Real.exp (-(Real.log N / 2)) = (Real.sqrt N)⁻¹ := by rw [Real.exp_neg,hex]
  rw [kruskal_lapse_coordinates hm hN hn]
  cases future <;> simp only [regularBranch,Bool.false_eq_true,ite_false,ite_true,eq_self]
  · have e : -kappa m * (-(-1)/(2*kappa m)*Real.log N+B) = -(Real.log N/2) + -kappa m*B := by field_simp ; ring
    have f : kappa m * (-(-1)/(2*kappa m)*Real.log N+B) = Real.log N/2 + kappa m*B := by field_simp
    rw [e,f,Real.exp_add,Real.exp_add,hinv,hex]
    apply Prod.ext <;> dsimp <;> field_simp; rw [hsq]
  · have e : -kappa m * (-(1:ℝ)/(2*kappa m)*Real.log N+B) = Real.log N/2 + -kappa m*B := by field_simp ; ring
    have f : kappa m * (-(1:ℝ)/(2*kappa m)*Real.log N+B) = -(Real.log N/2) + kappa m*B := by field_simp
    rw [e,f,Real.exp_add,Real.exp_add,hinv,hex]
    apply Prod.ext <;> dsimp <;> field_simp; rw [hsq]

private theorem factor_smooth {N : ℝ} (hn : N < 1) : ContDiffAt ℝ ∞ horizonFactor N := by
  have hp : 0 < 1-N := by linarith
  unfold horizonFactor
  fun_prop (disch := first | positivity | assumption)

theorem regular_branch_smooth (future : Bool) (m : ℝ) (p : ℝ × ℝ) (hp : p.1 < 1) :
    ContDiffAt ℝ ∞ (fun z : ℝ × ℝ => regularBranch future m z.1 z.2) p := by
  have hf := (factor_smooth hp).comp p (contDiffAt_fst (𝕜 := ℝ))
  cases future <;> unfold regularBranch <;> simp only [Bool.false_eq_true,ite_false,ite_true,eq_self]
  all_goals fun_prop

theorem regular_branch_transverse (m : ℝ) (B : ℝ → ℝ) (hB : DifferentiableAt ℝ B 0) :
    (regularBranch true m 0 (B 0)).1 = 0 ∧ 0 < (regularBranch true m 0 (B 0)).2 ∧
    deriv (fun t => (regularBranch true m t (B t)).1) 0 < 0 ∧
    (regularBranch false m 0 (B 0)).2 = 0 ∧ (regularBranch false m 0 (B 0)).1 < 0 ∧
    0 < deriv (fun t => (regularBranch false m t (B t)).2) 0 := by
  have hf := (factor_smooth (N := 0) (by norm_num)).differentiableAt (by simp)
  have hp : 0 < horizonFactor 0 := by unfold horizonFactor; positivity
  have hu : DifferentiableAt ℝ (fun t => -(horizonFactor t * Real.exp (-kappa m * B t))) 0 := by fun_prop
  have hv : DifferentiableAt ℝ (fun t => horizonFactor t * Real.exp (kappa m * B t)) 0 := by fun_prop
  have hdu := hu.hasDerivAt.mul (hasDerivAt_id' (0:ℝ))
  have hdv := hv.hasDerivAt.mul (hasDerivAt_id' (0:ℝ))
  simp only [Pi.mul_def] at hdu hdv
  simp only [regularBranch,Bool.false_eq_true,ite_true,ite_false,mul_zero,mul_one,eq_self,true_and]
  rw [hdu.deriv,hdv.deriv]
  simp only [mul_one,mul_zero,zero_add,neg_lt_zero]
  exact ⟨mul_pos hp (Real.exp_pos _),mul_pos hp (Real.exp_pos _),mul_pos hp (Real.exp_pos _),mul_pos hp (Real.exp_pos _)⟩

/-- Signed coordinate chart through the bifurcation sphere, using a=sqrt N as
the inward defining coordinate and a regular Schwarzschild time B. -/
def bifurcation (m a B : ℝ) : ℝ × ℝ :=
  (-(horizonFactor (a^2)*Real.exp (-kappa m*B))*a,
    horizonFactor (a^2)*Real.exp (kappa m*B)*a)

theorem bifurcation_extends_kruskal {m a : ℝ} (hm : 0 < m) (ha : 0 < a) (ha' : a^2 < 1) (B : ℝ) :
    kruskal m (radiusOfNorm m (a^2)) B = bifurcation m a B := by
  rw [kruskal_lapse_coordinates hm (sq_pos_of_pos ha) ha',Real.sqrt_sq ha.le]
  unfold bifurcation
  apply Prod.ext <;> dsimp <;> ring

theorem bifurcation_smooth (m : ℝ) (p : ℝ × ℝ) (hp : p.1^2 < 1) :
    ContDiffAt ℝ ∞ (fun z : ℝ × ℝ => bifurcation m z.1 z.2) p := by
  have hf := (factor_smooth hp).comp p ((contDiffAt_fst (𝕜 := ℝ)).pow 2)
  unfold bifurcation; fun_prop

theorem bifurcation_transverse (m : ℝ) (B : ℝ → ℝ) (hB : DifferentiableAt ℝ B 0) :
    bifurcation m 0 (B 0) = (0,0) ∧ deriv (fun a => (bifurcation m a (B a)).1) 0 < 0 ∧
      0 < deriv (fun a => (bifurcation m a (B a)).2) 0 := by
  have h0 : (0:ℝ)^2 < 1 := by norm_num
  have hh : ContDiffAt ℝ ∞ (fun a : ℝ => a^2) 0 := by fun_prop
  have hf := ((factor_smooth h0).comp (f := fun a : ℝ => a^2) 0 hh).differentiableAt (by simp)
  have hp : 0 < horizonFactor 0 := by unfold horizonFactor; positivity
  have hu : DifferentiableAt ℝ (fun t => -(horizonFactor (t^2) * Real.exp (-kappa m * B t))) 0 := by fun_prop
  have hv : DifferentiableAt ℝ (fun t => horizonFactor (t^2) * Real.exp (kappa m * B t)) 0 := by fun_prop
  have hdu := hu.hasDerivAt.mul (hasDerivAt_id' (0:ℝ))
  have hdv := hv.hasDerivAt.mul (hasDerivAt_id' (0:ℝ))
  simp only [Pi.mul_def] at hdu hdv
  simp only [bifurcation,mul_zero,eq_self,true_and]
  rw [hdu.deriv,hdv.deriv]
  simp only [mul_one,mul_zero,zero_add,zero_pow (by decide : 2 ≠ 0),neg_lt_zero]
  exact ⟨mul_pos hp (Real.exp_pos _),mul_pos hp (Real.exp_pos _)⟩

/-- Positive area equality fixes the mass in the graph construction uniquely
from the original ADM charges; the surface gravity of this mass is 1/(4m). -/
theorem mass_at_equality (E : ℝ) (P : SpatialPoint) {A : ℝ} (hA : 0 < A)
    (heq : A = 16*Real.pi*(E^2-‖P‖^2)) :
    0 < invariantMass E ‖P‖ ∧ invariantMass E ‖P‖ = Real.sqrt (A/(16*Real.pi)) ∧
      kappa (invariantMass E ‖P‖) = (4*Real.sqrt (A/(16*Real.pi)))⁻¹ := by
  have h : E^2-‖P‖^2 = A/(16*Real.pi) := (eq_div_iff (by positivity : (16:ℝ)*Real.pi ≠ 0)).mpr (by linarith [heq])
  unfold invariantMass kappa; rw [h,one_div]
  exact ⟨Real.sqrt_pos.mpr (div_pos hA (by positivity)),rfl,rfl⟩

end JSPPenrose.SchwarzschildGraph

