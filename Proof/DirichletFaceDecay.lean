module
public import DirichletFaceContraction
public import ChartFreezing
import all ChartFreezing

/-! Rescaling and iteration of the normal affine-slope bracket. -/
@[expose] public section
noncomputable section
namespace JSPPenrose.FlatDirichlet
open Filter MeasureTheory Metric Set CompactFlatHessian Elliptic FixedAxisFreezing
open scoped ContDiff Topology RealInnerProductSpace

private def faceCoordinate : SpatialPoint →L[ℝ] ℝ :=
  PiLp.proj (𝕜:=ℝ) 2 (fun _ : SpatialIndex => ℝ) 0

private theorem scale_mem_upper {r s : ℝ} (hs : 0<s) {x : SpatialPoint}
    (hx : x∈upperBall r) : s • x ∈ upperBall (s*r) := by
  refine ⟨mem_ball.mpr ?_,?_⟩
  · rw [dist_zero_right,norm_smul,Real.norm_of_nonneg hs.le]
    exact mul_lt_mul_of_pos_left (by simpa using hx.1) hs
  · exact mul_pos hs (show 0<x 0 from hx.2)

private theorem scale_mem_upperClosed {r s : ℝ} (hs : 0<s) {x : SpatialPoint}
    (hx : x∈upperClosedBall r) : s • x ∈ upperClosedBall (s*r) := by
  refine ⟨mem_closedBall.mpr ?_,?_⟩
  · rw [dist_zero_right,norm_smul,Real.norm_of_nonneg hs.le]
    exact mul_le_mul_of_nonneg_left (by simpa using hx.1) hs.le
  · exact mul_nonneg hs.le (show 0≤x 0 from hx.2)

theorem improve_physical_slope_bracket {d ρ ε γ : ℝ}
    (step : contractsNormalSlopes d ρ ε γ)
    (A : TensorField) (f : SpatialPoint → ℝ) {r m M : ℝ}
    (hr : 0<r) (hw : m<M) (hdata : HalfBallCordesData A f r d)
    (hbr : ∀ x∈upperClosedBall r, m*x 0 ≤ f x ∧ f x ≤ M*x 0)
    (hsource : ∀ x∈upperBall r, r*|principalValue A f x|≤(M-m)*ε) :
    ∃ m' M' : ℝ, m≤m' ∧ m'≤M' ∧ M'≤M ∧ M'-m'=(M-m)*(1-γ) ∧
      ∀ x∈upperClosedBall (r*ρ), m'*x 0≤f x ∧ f x≤M'*x 0 := by
  let w := M-m
  have hw0 : 0<w := sub_pos.mpr hw
  let T := fun x : SpatialPoint => r • x
  let g := gradientRescale f 0 r
  let p := m • faceCoordinate
  let u := normalizedAffineError g p 0 w
  let B := fun x : SpatialPoint => A (T x)
  have hT : Continuous T := by dsimp only [T]; fun_prop
  have hO : MapsTo T (upperBall 1) (upperBall r) := fun x hx => by
    simpa only [T,mul_one] using scale_mem_upper hr hx
  have hD : MapsTo T (upperClosedBall 1) (upperClosedBall r) := fun x hx => by
    simpa only [T,mul_one] using scale_mem_upperClosed hr hx
  have hG : ContDiffOn ℝ 2 g (upperBall 1) := fun x hx =>
    (gradientRescale_contDiffAt f 0 r x (by
      rw [zero_add]
      exact hdata.smooth.contDiffAt ((upperBall_open r).mem_nhds (hO hx)))).contDiffWithinAt
  have hGc : ContinuousOn g (upperClosedBall 1) := by
    change ContinuousOn (fun y => r⁻¹*f (0+r • y)) (upperClosedBall 1)
    simp only [zero_add]
    exact continuousOn_const.mul (hdata.continuous.comp hT.continuousOn hD)
  have hdata' : HalfBallCordesData B u 1 d :=
    ⟨contDiffOn_const.mul (hG.sub (p.contDiff.contDiffOn.add contDiffOn_const)),
      continuousOn_const.mul (hGc.sub (p.continuous.continuousOn.add continuousOn_const)),
      fun i j => (hdata.entries i j).comp hT.continuousOn hO,
      fun x hx => hdata.symmetric _ (hO hx),fun x hx => hdata.defect _ (hO hx)⟩
  have hu (x : SpatialPoint) : u x = w⁻¹*(r⁻¹*f (T x)-m*x 0) := by
    change w⁻¹*(r⁻¹*f (0+r • x)-(m*x 0+0)) = _
    simp [T]
  have hbr' (x : SpatialPoint) (hx : x∈upperClosedBall 1) :=
    hbr (T x) (hD hx)
  have hgr (x : SpatialPoint) (hx : x∈upperClosedBall 1) :
      m*x 0 ≤ r⁻¹*f (T x) ∧ r⁻¹*f (T x) ≤ M*x 0 := by
    have h := hbr' x hx
    change m*(r*x 0) ≤ f (T x) ∧ f (T x) ≤ M*(r*x 0) at h
    have h1 := mul_le_mul_of_nonneg_left h.1 (inv_nonneg.mpr hr.le)
    have h2 := mul_le_mul_of_nonneg_left h.2 (inv_nonneg.mpr hr.le)
    constructor <;> field_simp [hr.ne'] at * <;> nlinarith only [h.1,h.2]
  have hbase : ∀ x∈upperClosedBall 1, 0≤u x ∧ u x≤x 0 := by
    intro x hx
    rw [hu,← div_eq_inv_mul]
    constructor
    · exact div_nonneg (sub_nonneg.mpr (hgr x hx).1) hw0.le
    · apply (div_le_iff₀ hw0).2
      dsimp only [w]
      linarith [(hgr x hx).2]
  have hs (x : SpatialPoint) (hx : x∈upperBall 1) : |principalValue B u x|≤ε := by
    have hn := normalized_principal_at B (upperBall_open 1) hG hx p 0 w
    have hr' := gradientRescale_principal (A (T x)) f 0 hr x (by
      rw [zero_add]
      exact hdata.smooth.contDiffAt ((upperBall_open r).mem_nhds (hO hx)))
    change principalValue B u x = w⁻¹ * principalValue B g x at hn
    have heq : principalValue B g x = r * principalValue A f (T x) := by
      simpa only [B,g,T,zero_add,principalValue] using hr'
    rw [hn,heq,abs_mul,abs_of_nonneg (inv_nonneg.mpr hw0.le),abs_mul,abs_of_pos hr,← div_eq_inv_mul]
    exact (div_le_iff₀ hw0).2 (by simpa only [mul_comm ε w] using hsource (T x) (hO hx))
  obtain ⟨lo,hi,hlo,hhi,hhi1,hwidth,hfit⟩ := step B u hdata' hbase hs
  refine ⟨m+w*lo,m+w*hi,by nlinarith only [mul_nonneg hw0.le hlo],
    by linarith only [mul_le_mul_of_nonneg_left hhi hw0.le],?_,?_,?_⟩
  · have h := mul_le_mul_of_nonneg_left hhi1 hw0.le
    dsimp only [w] at *
    linarith
  · rw [show m+w*hi-(m+w*lo)=w*(hi-lo) by ring,hwidth]
  · intro x hx
    let y := r⁻¹ • x
    have hy : y ∈ upperClosedBall ρ := by
      have h := scale_mem_upperClosed (inv_pos.mpr hr) hx
      rwa [←mul_assoc,inv_mul_cancel₀ hr.ne',one_mul] at h
    have hxy : T y=x := by simp [T,y,smul_smul,hr.ne']
    have hy0 : y 0=r⁻¹*x 0 := rfl
    have h := hfit y hy
    rw [hu,hxy,hy0] at h
    have hw' : r*w>0 := mul_pos hr hw0
    constructor <;> first
      | have hh := mul_le_mul_of_nonneg_left h.1 hw'.le
        field_simp [hr.ne',hw0.ne'] at hh ⊢
        linarith only [hh]
      | have hh := mul_le_mul_of_nonneg_left h.2 hw'.le
        field_simp [hr.ne',hw0.ne'] at hh ⊢
        linarith only [hh]

theorem upperClosedBall_mono {s r : ℝ} (h : s≤r) : upperClosedBall s ⊆ upperClosedBall r :=
  inter_subset_inter (closedBall_subset_closedBall h) Subset.rfl

private theorem upperBall_mono {s r : ℝ} (h : s≤r) : upperBall s ⊆ upperBall r :=
  inter_subset_inter (ball_subset_ball h) Subset.rfl

theorem HalfBallCordesData.restrict {A : TensorField} {f : SpatialPoint → ℝ} {r s d : ℝ}
    (h : HalfBallCordesData A f r d) (hs : s≤r) : HalfBallCordesData A f s d :=
  ⟨h.smooth.mono (upperBall_mono hs),h.continuous.mono (upperClosedBall_mono hs),
    fun i j => (h.entries i j).mono (upperBall_mono hs),
    fun _ hx => h.symmetric _ (upperBall_mono hs hx),fun _ hx => h.defect _ (upperBall_mono hs hx)⟩

theorem all_scale_boundary_affine_decay {d : ℝ} (hd : 0≤d) (hd1 : d<1) :
    ∃ ρ > (0:ℝ), ρ≤1/16 ∧ ∃ ε > (0:ℝ), ∃ q > (0:ℝ), q<1 ∧
    ∀ (A : TensorField) (f : SpatialPoint → ℝ) (r m M : ℝ),
      0<r → m<M → HalfBallCordesData A f r d →
      (∀ x∈upperClosedBall r, m*x 0 ≤ f x ∧ f x ≤ M*x 0) →
      (∀ x∈upperBall r, r*|principalValue A f x|≤(M-m)*ε) →
      ∃ slope ∈ Icc m M, ∀ n : ℕ, ∀ x∈upperClosedBall (r*ρ^n),
        |f x-slope*x 0| ≤ (M-m)*q^n*x 0 := by
  obtain ⟨ρ,hρ,hρ1,ε,hε,_,γ,hγ,hγ1,step⟩ := exists_boundary_normal_slope_contraction hd hd1
  let q := 1-γ
  have hq : 0<q := by dsimp [q]; linarith
  have hq1 : q<1 := by dsimp [q]; linarith
  have hρq : ρ≤q := by dsimp [q]; linarith
  refine ⟨ρ,hρ,hρ1,ε,hε,q,hq,hq1,?_⟩
  intro A f r m M hr hw hdata hbr hs
  let rN := fun n : ℕ => r*ρ^n
  have hrp (n : ℕ) : 0<rN n := by dsimp [rN]; positivity
  have hrle (n : ℕ) : rN n ≤ r := by
    dsimp only [rN]
    exact mul_le_of_le_one_right hr.le (pow_le_one₀ hρ.le (hρ1.trans (by norm_num)))
  have intervals (n : ℕ) : ∃ a b : ℝ, b-a=(M-m)*q^n ∧
      ∀ x ∈ upperClosedBall (rN n), a*x 0≤f x ∧ f x≤b*x 0 := by
    induction n with
    | zero => exact ⟨m,M,by simp,by simpa only [rN,pow_zero,mul_one] using hbr⟩
    | succ n ih =>
      obtain ⟨a,b,hwidth,hfit⟩ := ih
      have hab : a<b := by
        have hp : 0<(M-m)*q^n := mul_pos (sub_pos.mpr hw) (pow_pos hq _)
        linarith
      have hsmall (x : SpatialPoint) (hx : x ∈ upperBall (rN n)) :
          rN n*|principalValue A f x|≤(b-a)*ε := by
        have hh := hs x (upperBall_mono (hrle n) hx)
        have hp := pow_le_pow_left₀ hρ.le hρq n
        calc _ = (r*|principalValue A f x|)*ρ^n := by dsimp only [rN]; ring
             _ ≤ ((M-m)*ε)*ρ^n := mul_le_mul_of_nonneg_right hh (pow_nonneg hρ.le _)
             _ ≤ ((M-m)*ε)*q^n := mul_le_mul_of_nonneg_left hp (mul_nonneg (sub_nonneg.mpr hw.le) hε.le)
             _ = (b-a)*ε := by rw [hwidth]; ring
      obtain ⟨a',b',_,_,_,hab',hfit'⟩ := improve_physical_slope_bracket
        step A f (hrp n) hab (hdata.restrict (hrle n)) hfit hsmall
      refine ⟨a',b',?_,?_⟩
      · rw [hab',hwidth,pow_succ]
        dsimp only [q]
        ring
      · simpa only [rN,pow_succ,mul_assoc] using hfit'
  let normal := spatialDirection (0:SpatialIndex)
  let samples := fun n : ℕ => f (rN n • normal)/(rN n)
  have hpoint (i j : ℕ) (hij : i≤j) : rN j • normal ∈ upperClosedBall (rN i) := by
    have hrji : rN j ≤ rN i := mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one hρ.le (hρ1.trans (by norm_num)) hij) hr.le
    constructor
    · simpa [mem_closedBall,dist_zero_right,norm_smul,normal,spatialDirection,abs_of_pos (hrp j)] using hrji
    · change 0≤rN j*normal 0
      simpa [normal,spatialDirection] using (hrp j).le
  have hsamp {n j : ℕ} {a b : ℝ} (hj : n≤j)
      (hfit : ∀ x∈upperClosedBall (rN n), a*x 0≤f x ∧ f x≤b*x 0) : samples j ∈ Icc a b := by
    obtain ⟨hl,hh⟩ := hfit _ (hpoint n j hj)
    change a*(rN j*normal 0) ≤ _ at hl
    change _ ≤ b*(rN j*normal 0) at hh
    have hn0 : normal 0=1 := by simp [normal,spatialDirection]
    rw [hn0,mul_one] at hl hh
    exact ⟨(le_div_iff₀ (hrp j)).2 hl,(div_le_iff₀ (hrp j)).2 hh⟩
  obtain ⟨s,hsI,φ,hφ,hlimit⟩ := isCompact_Icc.tendsto_subseq
    (fun n => hsamp (n:=0) (a:=m) (b:=M) (Nat.zero_le n) (by simpa only [rN,pow_zero,mul_one] using hbr))
  refine ⟨s,hsI,?_⟩
  intro n x hx
  obtain ⟨a,b,hwid,hfit⟩ := intervals n
  have hlim : s ∈ Icc a b := isClosed_Icc.mem_of_tendsto hlimit (by
    filter_upwards [eventually_ge_atTop n] with j hj
    exact hsamp (hj.trans (hφ.id_le j)) hfit)
  obtain ⟨hl,hh⟩ := hfit x hx
  have hx0 : 0≤x 0 := hx.2
  rw [← hwid]
  exact abs_le.mpr ⟨by nlinarith only [hl,mul_le_mul_of_nonneg_right hlim.2 hx0],
    by nlinarith only [hh,mul_le_mul_of_nonneg_right hlim.1 hx0]⟩

end JSPPenrose.FlatDirichlet
#print axioms JSPPenrose.FlatDirichlet.improve_physical_slope_bracket
#print axioms JSPPenrose.FlatDirichlet.all_scale_boundary_affine_decay
