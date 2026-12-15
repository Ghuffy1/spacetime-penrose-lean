import JSPPenrose.AMOuterGauge
import JSPPenrose.AMOuterSimons

/-! The translated equation after division by the angle numerator. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace JSPPenrose.AMOuter.Curvature

open Filter Set
open scoped Topology ContDiff

def moved (R : Coefficients) (h d : Seq) (v : ℕ → V₁) : Seq :=
  fun n p => ∑ i, ∑ j, trans v d (R i j) n p * sf h i j n p

def quadratic (R : Coefficients) (g : Seq) : Seq :=
  fun n p => ∑ i, ∑ j, R i j n p * (der g i n p * der g j n p)

variable {R : Coefficients} {h d : Seq} {v : ℕ → V₁} {a : ℕ → ℝ}
    {A B : V₂} {T : V₃} {y w : V₁} {l : ℝ}

theorem trans_equation {n : ℕ} {p : SpatialPoint} (hs : Germ (h n) p)
    (hr : ∀ i j, Germ (R i j n) p) (hd : d = angle h v a) (hz : d n p ≠ 0) :
    equation R (logCtr d) n p =
      trans v d (equation R h) n p - moved R h d v n p - quadratic R (logCtr d) n p := by
  subst d
  have hg (i j : I) := (hr i j).mul ((hs.pdiff i).pdiff j)
  have H (i j : I) :
      trans v (angle h v a) (fun k z => R i j k z * sf h i j k z) n p =
        trans v (angle h v a) (R i j) n p * sf h i j n p +
          R i j n p * sf (logCtr (angle h v a)) i j n p +
            R i j n p * (der (logCtr (angle h v a)) i n p * der (logCtr (angle h v a)) j n p) := by
    rw [trans_mul (hr i j) ((hs.pdiff i).pdiff j)]
    change _ + _ * trans v (angle h v a) (sf h i j) n p = _
    rw [trans_sf hs hz,mul_add,add_assoc]
  have hi (i : I) :
      trans v (angle h v a) (fun k z => ∑ j, R i j k z * sf h i j k z) n p =
        ∑ j, trans v (angle h v a) (fun k z => R i j k z * sf h i j k z) n p :=
    trans_sum (f:=fun j k z => R i j k z * sf h i j k z) (hg i)
  have he := trans_sum (v:=v) (d:=angle h v a)
    (f:=fun i k z => ∑ j, R i j k z * sf h i j k z) (fun i => germ_sum (hg i))
  unfold equation moved quadratic
  rw [he]
  simp only [hi,H,Finset.sum_add_distrib]
  ring

theorem trans_summation (ha : Sym A) (y : V₁) :
    (∑ i, ∑ j, A i j • (0 - (y i • A j + y j • A i))) =
      0 - (2 : ℝ) • mv (sqMat A) y := by
  ext k
  have he : ∑ i, ∑ j, A i j * (y i * A j k) = d₁ (sqMat A k) y := by
    unfold d₁ sqMat
    simp only [d₁,Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [ha j k]
    ring
  have hf : ∑ i, ∑ j, A i j * (y j * A i k) = d₁ (sqMat A k) y := by
    rw [Finset.sum_comm,← he]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [ha i j]
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.sub_apply,Pi.zero_apply,Pi.add_apply,
    mul_sub,mul_add,mul_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_const_zero,
    he,hf,mv]
  ring

theorem Gauge.moved (G : Gauge R h d v a A T y B w l) :
    J₁ (Curvature.moved R h d v) 0 (0 - (2 : ℝ) • mv (sqMat A) y) := by
  have ht := J₁.sum fun i => J₁.sum fun j => (G.prm i j).mul (G.curv i j)
  simp only [zero_mul,zero_smul,add_zero,Finset.sum_const_zero,trans_summation G.sym] at ht
  exact ht

theorem quadratic_limit {g : Seq} {b : ℝ} {C : V₂} (F : Frame R h A T)
    (hg : J₂ g b y C) (hc : Sym C) :
    J₁ (quadratic R g) (d₁ y y) ((2 : ℝ) • mv C y) := by
  have ht := J₁.sum fun i => J₁.sum fun j =>
    (F.metric i j).toJ₁.mul ((hg.derivative i).mul (hg.derivative j))
  refine ht.rewrite ?_ ?_
  · exact Finset.sum_congr rfl fun i _ => eye_dot (fun j => y i * y j) i
  · simp only [smul_zero,zero_add]
    ext k
    rw [Finset.sum_apply]
    change _ = 2 * ∑ j, C k j * y j
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [eye_mul (fun j => y j • C i + y i • C j) i,hc k i]
    simp; ring

end JSPPenrose.AMOuter.Curvature
