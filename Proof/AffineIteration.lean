module

public import SlopeMargin
public import DiscreteAlternatives
public import PoissonPorts.GradientRescaling

/-! Propagation of affine accuracy in the nonzero-slope branch. -/
@[expose] public section
noncomputable section
namespace JSPPenrose.FixedAxisFreezing

open Filter MeasureTheory Metric Set CompactFlatHessian
open EllipticPdes.Sobolev EllipticPdes.Regularity
open scoped ContDiff Topology Matrix.Norms.Elementwise

/-- An ordinary-coordinate unit-ball estimate. The coefficient fields include
the inverse metric and the scalar axial eigenvalue. -/
def improvesAffineApproximation (ℓ S β ρ δ : ℝ) : Prop :=
  ∀ (G : TensorField) (χ f : SpatialPoint → ℝ) (U : Set SpatialPoint)
    (p : SpatialPoint →L[ℝ] ℝ) (b σ e : ℝ),
    IsOpen U → closedBall (0:SpatialPoint) 1 ⊆ U → ContDiffOn ℝ 2 f U →
    (∀ i j, ContinuousOn (fun y => G y i j) U) → ContinuousOn χ U →
    (∀ i j, ContinuousOn (fun y => metricAxialPrincipal (G y) (χ y) (gradient f y) i j) U) →
    1/2 ≤ ‖p‖ → 0 < σ → 0 ≤ e → e ≤ ℓ/54 → e ≤ δ → σ ≤ δ →
    (∀ y ∈ closedBall (0:SpatialPoint) 1, ‖Elliptic.matrixCLM (G y)-1‖ ≤ e) →
    (∀ y ∈ closedBall (0:SpatialPoint) 1, ℓ ≤ χ y ∧ χ y ≤ 1) →
    (∀ y ∈ closedBall (0:SpatialPoint) 1, |f y-(p y+b)| ≤ σ) →
    (∀ y ∈ closedBall (0:SpatialPoint) 1,
      |principalValue (fun z => metricAxialPrincipal (G z) (χ z) (gradient f z)) f y| ≤ σ*S) →
    ∃ (q : SpatialPoint →L[ℝ] ℝ) (d : ℝ), 1/4 ≤ ‖q‖ ∧ ‖q-p‖+|d-b| ≤ (4/ρ+2)*σ ∧
      ∀ y ∈ closedBall (0:SpatialPoint) ρ, |f y-(q y+d)| ≤ σ*ρ^(1+β)

/-- Scaling the independent variable leaves the gradient direction unchanged
and multiplies the ordinary source by the radius. There are no derivatives of
the leading matrix in this nondivergence equation. -/
theorem moving_axial_principal_rescale (G : TensorField) (χ f : SpatialPoint → ℝ)
    (center : SpatialPoint) {s : ℝ} (hs : 0 < s) (x : SpatialPoint)
    (hf : ContDiffAt ℝ 2 f (center+s • x)) :
    let T := fun y : SpatialPoint => center+s • y
    let u := gradientRescale f center s
    principalValue (fun y => metricAxialPrincipal (G (T y)) (χ (T y)) (gradient u y)) u x =
      s*principalValue (fun y => metricAxialPrincipal (G y) (χ y) (gradient f y)) f (T x) := by
  intro T u
  have h := gradientRescale_principal (metricAxialPrincipal (G (T x)) (χ (T x)) (gradient f (T x)))
    f center hs x hf
  simpa only [principalValue,T,u,gradientRescale_gradient f center hs] using h

private theorem mem_dilated_ball (center : SpatialPoint) {s r : ℝ} (hs : 0 < s)
    {x : SpatialPoint} (hx : x ∈ closedBall (0:SpatialPoint) r) :
    center+s • x ∈ closedBall center (s*r) := by
  rw [mem_closedBall_zero_iff] at hx
  rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg hs.le]
  exact mul_le_mul_of_nonneg_left hx hs.le

private theorem affine_improvement_on_ball {ℓ S β ρ δ : ℝ}
    (improve : improvesAffineApproximation ℓ S β ρ δ)
    (G : TensorField) (χ f : SpatialPoint → ℝ) (U : Set SpatialPoint)
    (center : SpatialPoint) {s amplitude e : ℝ} (p : SpatialPoint →L[ℝ] ℝ) (b : ℝ)
    (hU : IsOpen U) (hnear : closedBall center s ⊆ U) (hf : ContDiffOn ℝ 2 f U)
    (hG : ∀ i j, ContinuousOn (fun x => G x i j) U) (hχ : ContinuousOn χ U)
    (hA : ∀ i j, ContinuousOn (fun x => metricAxialPrincipal (G x) (χ x) (gradient f x) i j) U)
    (hs : 0 < s) (hp : 1/2 ≤ ‖p‖) (hσ : 0 < amplitude) (he : 0 ≤ e)
    (hsmall : e ≤ ℓ/54) (heδ : e ≤ δ) (hσδ : amplitude ≤ δ)
    (hmetric : ∀ x ∈ closedBall center s, ‖Elliptic.matrixCLM (G x)-1‖ ≤ e)
    (hrange : ∀ x ∈ closedBall center s, ℓ ≤ χ x ∧ χ x ≤ 1)
    (hflat : ∀ x ∈ closedBall center s, |f x-(p (x-center)+b)| ≤ s*amplitude)
    (hsource : ∀ x ∈ closedBall center s,
      s * |principalValue (fun z => metricAxialPrincipal (G z) (χ z) (gradient f z)) f x| ≤ amplitude*S) :
    ∃ (q : SpatialPoint →L[ℝ] ℝ) (d : ℝ), ‖q-p‖ ≤ (4/ρ+2)*amplitude ∧
      ∀ x ∈ closedBall center (s*ρ), |f x-(q (x-center)+d)| ≤ s*amplitude*ρ^(1+β) := by
  let T := fun y : SpatialPoint => center+s • y
  let u := gradientRescale f center s
  have hT : Continuous T := by dsimp only [T]; fun_prop
  have hm (y : SpatialPoint) (hy : y ∈ closedBall (0:SpatialPoint) 1) : T y ∈ closedBall center s := by
    simpa only [T,mul_one] using mem_dilated_ball center hs hy
  have hu : ContDiffOn ℝ 2 u (T ⁻¹' U) := fun y hy =>
    (gradientRescale_contDiffAt f center s y (hf.contDiffAt (hU.mem_nhds hy))).contDiffWithinAt
  have hflat' (y : SpatialPoint) (hy : y ∈ closedBall (0:SpatialPoint) 1) :
      |u y-(p y+b/s)| ≤ amplitude := by
    have h := hflat (T y) (hm y hy)
    have hid : u y-(p y+b/s) = (f (T y)-(p (T y-center)+b))/s := by
      dsimp only [u,gradientRescale,T]
      rw [add_sub_cancel_left,map_smul,smul_eq_mul]
      field_simp
    rw [hid,abs_div,abs_of_pos hs]
    exact (div_le_iff₀ hs).mpr (h.trans_eq (mul_comm _ _))
  obtain ⟨q,b',_,hq,hclose⟩ := improve (G ∘ T) (χ ∘ T) u (T ⁻¹' U) p (b/s) amplitude e
    (hU.preimage hT) (fun y hy => hnear (hm y hy)) hu
    (fun i j => ((hG i j).comp hT.continuousOn (fun _ hy => hy)))
    (hχ.comp hT.continuousOn (fun _ hy => hy))
    (fun i j => by
      simpa only [Function.comp_def,u,gradientRescale_gradient f center hs,T] using
        ((hA i j).comp hT.continuousOn (Set.mapsTo_preimage T U)))
    hp hσ he hsmall heδ hσδ (fun y hy => hmetric _ (hm y hy)) (fun y hy => hrange _ (hm y hy)) hflat'
    (fun y hy => by
      change |principalValue (fun z => metricAxialPrincipal (G (T z)) (χ (T z)) (gradient u z)) u y| ≤ _
      rw [moving_axial_principal_rescale G χ f center hs y (hf.contDiffAt (hU.mem_nhds (hnear (hm y hy)))),
        abs_mul,abs_of_pos hs]
      exact hsource _ (hm y hy))
  refine ⟨q,s*b',by linarith only [hq,abs_nonneg (b'-b/s)],?_⟩
  intro x hx
  let y := s⁻¹ • (x-center)
  have hid : T y = x := by
    dsimp only [T,y]
    rw [smul_smul,mul_inv_cancel₀ hs.ne',one_smul,add_sub_cancel]
  have hy : y ∈ closedBall (0:SpatialPoint) ρ := by
    rw [mem_closedBall,dist_eq_norm] at hx
    rw [mem_closedBall_zero_iff]
    dsimp only [y]
    rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr hs).le,← div_eq_inv_mul]
    exact (div_le_iff₀ hs).mpr (hx.trans_eq (mul_comm _ _))
  have hrec : f x-(q (x-center)+s*b') = s*(u y-(q y+b')) := by
    change _ = s*(s⁻¹*f (T y)-(q y+b'))
    rw [hid]
    dsimp only [y]
    rw [map_smul,smul_eq_mul]
    field_simp
  rw [hrec,abs_mul,abs_of_pos hs]
  exact (mul_le_mul_of_nonneg_left (hclose y hy) hs.le).trans_eq (mul_assoc _ _ _).symm

/-- On an initially flat ball, one unit-ball improvement can be repeated at every
radius for the same solution. The total change of affine slope stays below the
available margin. The original forcing bound is given just once on the outer ball. -/
theorem nonzero_affine_decay_from_unit_estimate {ℓ S β ρ δ : ℝ}
    (improve : improvesAffineApproximation ℓ S β ρ δ)
    (hβ : 0 < β) (hβ₁ : β < 1) (hρ : 0 < ρ) (hρ₁ : ρ < 1) (hS : 0 ≤ S)
    (G : TensorField) (χ f : SpatialPoint → ℝ) (U : Set SpatialPoint)
    (center : SpatialPoint) {R σ e : ℝ} (p₀ : SpatialPoint →L[ℝ] ℝ) (b₀ : ℝ)
    (hU : IsOpen U) (hOU : closedBall center R ⊆ U) (hf : ContDiffOn ℝ 2 f U)
    (hG : ∀ i j, ContinuousOn (fun x => G x i j) U) (hχ : ContinuousOn χ U)
    (hA : ∀ i j, ContinuousOn (fun x => metricAxialPrincipal (G x) (χ x) (gradient f x) i j) U)
    (hR : 0 < R) (hp₀ : 5/8 ≤ ‖p₀‖) (hσ : 0 < σ) (he : 0 ≤ e)
    (hsmall : e ≤ ℓ/54) (heδ : e ≤ δ) (hσδ : σ ≤ δ) (hbudget : (4/ρ+2)*σ/(1-ρ^β) ≤ 1/8)
    (hmetric : ∀ x ∈ closedBall center R, ‖Elliptic.matrixCLM (G x)-1‖ ≤ e)
    (hrange : ∀ x ∈ closedBall center R, ℓ ≤ χ x ∧ χ x ≤ 1)
    (hflat : ∀ x ∈ closedBall center R, |f x-(p₀ (x-center)+b₀)| ≤ R*σ)
    (hsource : ∀ x ∈ closedBall center R,
      R*|principalValue (fun z => metricAxialPrincipal (G z) (χ z) (gradient f z)) f x| ≤ σ*S) :
    ∀ r, 0 < r → r ≤ R → ∃ (p : SpatialPoint →L[ℝ] ℝ) (b : ℝ), 1/2 ≤ ‖p‖ ∧
      ∀ x ∈ closedBall center r, |f x-(p (x-center)+b)| ≤
        σ*R/ρ^(1+β)*(r/R)^(1+β) := by
  let t := ρ^β
  let rad := fun n : ℕ => R*ρ^n
  let amp := fun n : ℕ => σ*t^n
  have ht : 0 < t := Real.rpow_pos_of_pos hρ _
  have ht₁ : t < 1 := Real.rpow_lt_one hρ.le hρ₁ hβ
  have hρt : ρ ≤ t := by
    simpa using Real.rpow_le_rpow_of_exponent_ge hρ hρ₁.le (show β ≤ 1 from hβ₁.le)
  let Valid := fun (n : ℕ) (p : SpatialPoint →L[ℝ] ℝ) (b : ℝ) =>
    ∀ x ∈ closedBall center (rad n), |f x-(p (x-center)+b)| ≤ rad n*amp n
  have hinit : Valid 0 p₀ b₀ := by simpa only [Valid,rad,amp,pow_zero,mul_one] using hflat
  have hstep (n : ℕ) (p : SpatialPoint →L[ℝ] ℝ) (b : ℝ) (hv : Valid n p b) (hp : 1/2 ≤ ‖p‖) :
      ∃ q d, Valid (n+1) q d ∧ ‖q-p‖ ≤ ((4/ρ+2)*σ)*t^n := by
    have hr : 0 < rad n := mul_pos hR (pow_pos hρ n)
    have ha : 0 < amp n := mul_pos hσ (pow_pos ht n)
    have hrR : rad n ≤ R := mul_le_of_le_one_right hR.le (pow_le_one₀ hρ.le hρ₁.le)
    have haσ : amp n ≤ σ := mul_le_of_le_one_right hσ.le (pow_le_one₀ ht.le ht₁.le)
    have hsub := closedBall_subset_closedBall (x:=center) hrR
    have hsrc (x) (hx : x ∈ closedBall center (rad n)) :
        rad n*|principalValue (fun z => metricAxialPrincipal (G z) (χ z) (gradient f z)) f x| ≤ amp n*S := by
      let v := |principalValue (fun z => metricAxialPrincipal (G z) (χ z) (gradient f z)) f x|
      calc
        rad n*v = ρ^n*(R*v) := by dsimp only [rad]; ring
        _ ≤ ρ^n*(σ*S) := mul_le_mul_of_nonneg_left (hsource x (hsub hx)) (pow_nonneg hρ.le n)
        _ ≤ t^n*(σ*S) := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hρ.le hρt n) (mul_nonneg hσ.le hS)
        _ = amp n*S := by dsimp only [amp]; ring
    obtain ⟨q,d,hq,hacc⟩ := affine_improvement_on_ball improve G χ f U center p b hU
      (hsub.trans hOU) hf hG hχ hA hr hp ha he hsmall heδ (haσ.trans hσδ)
      (fun x hx => hmetric x (hsub hx)) (fun x hx => hrange x (hsub hx)) hv hsrc
    refine ⟨q,d,?_,by simpa only [amp,mul_assoc] using hq⟩
    have hrnext : rad (n+1) = rad n*ρ := by simp only [rad,pow_succ,mul_assoc]
    have hanext : amp (n+1) = amp n*t := by simp only [amp,pow_succ,mul_assoc]
    intro x hx
    rw [hrnext] at hx
    rw [hrnext,hanext]
    calc _ ≤ _ := hacc x hx
         _ = _ := by rw [Real.rpow_add hρ,Real.rpow_one]; dsimp only [t]; ring
  have hdisc := InteriorAffine.affine_refinements_preserve_slope Valid p₀ b₀ ((4/ρ+2)*σ) t
    hinit hp₀ (by positivity) ht.le ht₁ hbudget hstep
  intro r hr hrR
  obtain ⟨n,hlow,hhigh⟩ := exists_nat_pow_near_of_lt_one (div_pos hr hR) ((div_le_one hR).mpr hrR) hρ hρ₁
  obtain ⟨p,b,hv,hp,_⟩ := hdisc n
  have hrad : r ≤ rad n := by simpa only [rad,mul_comm R] using (div_le_iff₀ hR).mp hhigh
  have hρn : ρ^n ≤ (r/R)/ρ := by
    apply (le_div_iff₀ hρ).mpr
    simpa only [pow_succ] using hlow.le
  refine ⟨p,b,hp,?_⟩
  intro x hx
  calc
    _ ≤ rad n*amp n := hv x (closedBall_subset_closedBall hrad hx)
    _ = σ*R*(ρ^n)^(1+β) := by
      dsimp only [rad,amp,t]
      have hcomm (j : ℕ) : (ρ^j)^β = (ρ^β)^j := by
        induction j with
        | zero => simp
        | succ j ih => rw [pow_succ,Real.mul_rpow (pow_nonneg hρ.le _) hρ.le,ih,pow_succ]
      rw [Real.rpow_add (pow_pos hρ n),Real.rpow_one,hcomm n]
      ring
    _ ≤ σ*R*((r/R)/ρ)^(1+β) := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (pow_nonneg hρ.le n) hρn (by positivity)) (mul_nonneg hσ.le hR.le)
    _ = _ := by rw [Real.div_rpow (div_nonneg hr.le hR.le) hρ.le]; ring

end JSPPenrose.FixedAxisFreezing

