import JSPPenrose.AMOuterBernstein

/-! Weights of all noncoercive terms in the Bernstein inequality. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000
namespace JSPPenrose.AMOuter.Curvature

open Filter Set Metric
open scoped Topology ContDiff
namespace Higher

variable {ι : Type*} [Fintype ι] {v : ι → Field} {p : SpatialPoint}
    {S : Scale} {x : ℕ → SpatialPoint} {V : ℕ → ι → Field} {A : ℕ → V₂}
    {q k d e : ℕ} {F : Seq} {c : ℝ}

variable {χ : Field} {M : ℝ}

theorem Weight.bilinear {a b : ℕ} {f g : ℕ → V₁}
    (ha : ∀ i j, Weight S 0 (fun n => A n i j))
    (hf : ∀ i, Weight S a (fun n => f n i))
    (hg : ∀ i, Weight S b (fun n => g n i)) :
    Weight S (a+b) (fun n => bil (A n) (f n) (g n)) := by
  simp only [bil_sum]
  exact Weight.sum (fun i => Weight.sum fun j =>
    (((ha i j).mul (hf i)).mul (hg j)).mono (by omega))

structure Terms (S : Scale) (x : ℕ → SpatialPoint) (A : ℕ → V₂)
    (V : ℕ → ι → Field) : Prop where
  regular : ∀ᶠ n in atTop, ∀ i, Germ (V n i) (x n)
  op_bound : ∀ i j, Weight S 0 (fun n => A n i j)
  base : ∀ i, Weight S 0 (fun n => V n i (x n))
  first : ∀ i, Weight S 1 (fun n => der (V n) i (x n))
  second : ∀ i, Weight S 2 (fun n => der (der (V n)) i (x n))
  low : ∀ i, Weight S 1 (fun n => op (A n) (V n i) (x n))
  high : ∀ i, Weight S 2 (fun n => op (A n) (der (V n) i) (x n))

theorem Terms.error0 (h : Terms S x A V) (M : ℝ) :
    Weight S 3 (fun n => Higher.error0 (A n) M (V n) (x n)) :=
  (((fixed S M).sub (energy_order (V:=V) (x:=x) h.base)).mul (source_order (A:=A) (V:=fun n => der (V n)) (x:=x) h.first h.high)).add
    ((energy_order (V:=fun n => der (V n)) (x:=x) h.first).mul (source_order (A:=A) (V:=V) (x:=x) h.base h.low))

theorem Terms.error1 (h : Terms S x A V) (M : ℝ)
    (hc : Rated S x 2 2 (fun _ => χ)) :
    Weight S 3 (fun n => Higher.error1 (A n) χ M (V n) (x n)) := by
  have he := energy_pd_order (x:=x) (V:=fun n => der (V n))
    (h.regular.mono fun _ hn => der_germ hn) h.first h.second
  have ht := fun i => (hc.pdiff i).value
  exact ((fixed S M).sub (energy_order (V:=V) (x:=x) h.base)).mul
    ((Weight.bilinear (A:=A) (a:=0) (b:=3) (f:=fun n => grad χ (x n))
      (g:=fun n => grad (energy (der (V n))) (x n)) h.op_bound ht he).add
      (Weight.bilinear (A:=A) (a:=3) (b:=0) (f:=fun n => grad (energy (der (V n))) (x n))
        (g:=fun n => grad χ (x n)) h.op_bound he ht))

theorem Terms.error2 (h : Terms S x A V) (M : ℝ)
    (hc : Rated S x 2 2 (fun _ => χ)) :
    Weight S 2 (fun n => Higher.error2 (A n) χ M (V n) (x n)) := by
  have hj (i j : I) := (h.op_bound i j).mul (((hc.pdiff i).pdiff j).value)
  have hl := Weight.sum fun i => Weight.sum (hj i)
  have ht := fun i => (hc.pdiff i).value
  exact (((fixed S M).sub (energy_order (V:=V) (x:=x) h.base)).mul (energy_order (V:=fun n => der (V n)) (x:=x) h.first)).mul
    ((hc.value.mul hl).add (Weight.bilinear (A:=A) (f:=fun n => grad χ (x n))
      (g:=fun n => grad χ (x n)) h.op_bound ht ht))

theorem Terms.errors (h : Terms S x A V) (M : ℝ)
    (hc : Rated S x 2 2 (fun _ => χ))
    (hl : Tendsto (fun n => S n / χ (x n)) atTop (𝓝 0)) :
    Tendsto (fun n => S n ^ 4 * (Higher.error0 (A n) M (V n) (x n) +
      Higher.error1 (A n) χ M (V n) (x n) / χ (x n) +
      Higher.error2 (A n) χ M (V n) (x n) / χ (x n) ^ 2)) atTop (𝓝 0) := by
  have h0 := (h.error0 M).vanish (show 3 < 4 by decide)
  have h1 := (h.error1 M hc).vanish_mul hl
  have hl' := hl.pow 2
  rw [zero_pow two_ne_zero] at hl'
  have h2 := (h.error2 M hc).vanish_mul hl'
  have hh := (h0.add h1).add h2
  rw [zero_add,zero_add] at hh
  refine hh.congr' (Eventually.of_forall fun n => ?_)
  simp only [div_eq_mul_inv,← inv_pow]
  ring

end Higher

end JSPPenrose.AMOuter.Curvature
