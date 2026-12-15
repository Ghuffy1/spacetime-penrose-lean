module
public import JSPPenrose.SmallAmplitudeEstimate
public import JSPPenrose.CompactNondivergenceCalculus

@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
noncomputable section
namespace JSPPenrose.LocalLpFreezing
open Finset Set MeasureTheory Filter CompactFlatHessian EllipticPdes.Regularity EllipticPdes.Sobolev
open scoped ENNReal ContDiff
def cutProfile (η u : E → ℝ) : E → ℝ := fun x => η x * η x * u x
def cutPartial (η u : E → ℝ) (i : Fin 3) (x : E) := η x * partialD i u x
def cutSq (η u : E → ℝ) (x : E) := ∑ i, (cutPartial η u i x)^2

theorem classicalPrincipal_eq_partial {u : E → ℝ} (A : E → Mat) {x : E}
    (hu : ContDiffAt ℝ 2 u x) :
    classicalPrincipal A u x = ∑ i, ∑ j, A x i j * partialD i (partialD j u) x := by
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  apply congrArg (fun t : ℝ => A x i j * t)
  exact (Elliptic.secondPartial_eq_fderiv_fderiv hu i j).symm

theorem cutoff_hessian_entry {η u : E → ℝ} {x : E}
    (hη : ContDiffAt ℝ 2 η x) (hu : ContDiffAt ℝ 2 u x) (i j : Fin 3) :
    partialD i (partialD j (cutProfile η u)) x - η x^2 * partialD i (partialD j u) x =
      (2 * η x * partialD i (partialD j η) x + 2 * partialD i η x * partialD j η x) * u x
        + 2 * partialD j η x * cutPartial η u i x + 2 * partialD i η x * cutPartial η u j x := by
  unfold cutProfile
  rw [second_partial_product_at (hη.mul hη) hu,
    second_partial_product_at hη hη,
    partialD_product_at (hη.differentiableAt (by norm_num)) (hη.differentiableAt (by norm_num)),
    partialD_product_at (hη.differentiableAt (by norm_num)) (hη.differentiableAt (by norm_num))]
  dsimp only [cutPartial]
  ring

private theorem twice_product_le {a t L : ℝ} (ha : |a| ≤ L) :
    |2*a*t| ≤ L^2+t^2 := by
  rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)]
  have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha zero_le_two) (abs_nonneg t)
  nlinarith only [h, sq_nonneg (L-|t|), sq_abs t]

def cutError (L m : ℝ) := (2*L+2*L^2)*m + 2*L^2

theorem cutoff_entry_error {η u : E → ℝ} {x : E} {L m : ℝ}
    (hη : ContDiffAt ℝ 2 η x) (hu : ContDiffAt ℝ 2 u x)
    (hηval : |η x| ≤ 1) (huval : |u x| ≤ m)
    (hD : ∀ i, |partialD i η x| ≤ L) (hH : ∀ i j, |partialD i (partialD j η) x| ≤ L)
    (i j : Fin 3) :
    |partialD i (partialD j (cutProfile η u)) x - η x^2 * partialD i (partialD j u) x| ≤
      cutError L m + (cutPartial η u i x)^2 + (cutPartial η u j x)^2 := by
  rw [cutoff_hessian_entry hη hu]
  have hL := (abs_nonneg _).trans (hD i)
  have hm := (abs_nonneg _).trans huval
  have hsum : |2*η x*partialD i (partialD j η) x + 2*partialD i η x*partialD j η x| ≤ 2*L+2*L^2 := by
    apply (abs_add_le ..).trans
    simp only [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    rw [pow_two]
    calc
      _ ≤ 2*1*L + 2*L*L := by gcongr <;> first | exact hηval | apply hD | apply hH
      _ = _ := by ring
  have hB := mul_le_mul hsum huval (abs_nonneg _) (by positivity)
  rw [← abs_mul] at hB
  unfold cutError
  linarith only [abs_add_le
    ((2*η x*partialD i (partialD j η) x + 2*partialD i η x*partialD j η x)*u x +
      2*partialD j η x*cutPartial η u i x) (2*partialD i η x*cutPartial η u j x),
    abs_add_le ((2*η x*partialD i (partialD j η) x+2*partialD i η x*partialD j η x)*u x)
      (2*partialD j η x*cutPartial η u i x), hB, twice_product_le (t:=cutPartial η u i x) (hD j),
    twice_product_le (t:=cutPartial η u j x) (hD i)]

theorem principal_cutoff_growth_source {A : E → Mat} {η u : E → ℝ} {x : E} {L m Λ K b : ℝ}
    (hη : ContDiffAt ℝ 2 η x) (hu : ContDiffAt ℝ 2 u x)
    (hηval : |η x| ≤ 1) (huval : |u x| ≤ m)
    (hD : ∀ i, |partialD i η x| ≤ L) (hH : ∀ i j, |partialD i (partialD j η) x| ≤ L)
    (hA : ∀ i j, |A x i j| ≤ Λ) (hK : 0 ≤ K)
    (hb : 0 ≤ b) (hsrc : |classicalPrincipal A u x| ≤ b + K*(∑ i : Fin 3, (partialD i u x)^2)) :
    |classicalPrincipal A (cutProfile η u) x| ≤
      b + 9*Λ*cutError L m + (K+18*Λ)*cutSq η u x := by
  have hΛ := (abs_nonneg _).trans (hA 0 0)
  have hL := (abs_nonneg _).trans (hD 0)
  have hm := (abs_nonneg _).trans huval
  have hE : 0 ≤ cutError L m := by dsimp only [cutError]; positivity
  have he (i : Fin 3) : cutPartial η u i x ^ 2 ≤ cutSq η u x :=
    single_le_sum (fun k _ => sq_nonneg (cutPartial η u k x)) (mem_univ i)
  have hval : η x^2 ≤ 1 := by
    nlinarith only [sq_abs (η x),mul_nonneg (sub_nonneg.mpr hηval) (show 0 ≤ 1 + |η x| by positivity)]
  have hs (i j : Fin 3) :=
    (cutoff_entry_error hη hu hηval huval hD hH i j).trans
      (show _ ≤ cutError L m + 2*cutSq η u x by linarith only [he i,he j])
  let err (i j : Fin 3) := partialD i (partialD j (cutProfile η u)) x - η x^2 * partialD i (partialD j u) x
  have hsplit : classicalPrincipal A (cutProfile η u) x = η x^2 * classicalPrincipal A u x +
      ∑ i, ∑ j, A x i j * err i j := by
    have hcut : ContDiffAt ℝ 2 (cutProfile η u) x := (hη.mul hη).mul hu
    rw [classicalPrincipal_eq_partial A hcut,classicalPrincipal_eq_partial A hu]
    simp only [err,Fin.sum_univ_three]
    ring
  have herr : |∑ i, ∑ j, A x i j * err i j| ≤ 9*Λ*(cutError L m+2*cutSq η u x) := by
    apply (Finset.abs_sum_le_sum_abs ..).trans
    calc
      _ ≤ ∑ _i : Fin 3, ∑ _j : Fin 3, Λ*(cutError L m+2*cutSq η u x) := by
        apply sum_le_sum
        intro i _
        apply (Finset.abs_sum_le_sum_abs ..).trans
        apply sum_le_sum
        intro j _
        rw [abs_mul]
        exact mul_le_mul (hA i j) (hs i j) (abs_nonneg _) hΛ
      _ = _ := by simp [Fin.sum_univ_three]; ring
  have hbase : |η x^2 * classicalPrincipal A u x| ≤ b+K*cutSq η u x := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
    apply (mul_le_mul_of_nonneg_left hsrc (sq_nonneg _)).trans
    have hc := mul_le_mul_of_nonneg_right hval hb
    simp only [Fin.sum_univ_three,cutSq,cutPartial] at *
    linarith only [hc]
  rw [hsplit]
  apply (abs_add_le ..).trans
  linarith only [hbase,herr]

end JSPPenrose.LocalLpFreezing
