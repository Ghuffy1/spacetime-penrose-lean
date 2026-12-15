import JSPPenrose.AMOuterOperator

/-! Bernstein energies and coercivity of the positive second-derivative term. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace JSPPenrose.AMOuter.Curvature

open Filter Set Metric
open scoped Topology ContDiff
namespace Higher

def energy {ι : Type*} [Fintype ι] (v : ι → Field) : Field :=
  fun z => ∑ i, v i z * v i z

def der {ι : Type*} (v : ι → Field) : ι × I → Field :=
  fun a => pd a.2 (v a.1)

def source {ι : Type*} [Fintype ι] (A : V₂) (v : ι → Field) : Field :=
  fun z => ∑ i, v i z * op A (v i) z

def gamma {ι : Type*} [Fintype ι] (A : V₂) (v : ι → Field) : Field :=
  fun z => ∑ i, bil A (grad (v i) z) (grad (v i) z)

def coercive (A : V₂) (c : ℝ) : Prop := ∀ v, c * d₁ v v ≤ bil A v v

variable {ι : Type*} [Fintype ι] {v : ι → Field} {p : SpatialPoint}
    {S : Scale} {x : ℕ → SpatialPoint} {V : ℕ → ι → Field} {A : ℕ → V₂}
    {q k d e : ℕ} {F : Seq} {c : ℝ}

theorem energy_nn (v : ι → Field) (p : SpatialPoint) : 0 ≤ energy v p :=
  Finset.sum_nonneg fun _ _ => mul_self_nonneg _

theorem le_energy (v : ι → Field) (p : SpatialPoint) (i : ι) :
    v i p ^ 2 ≤ energy v p := by
  rw [sq]
  exact Finset.single_le_sum (f:=fun j => v j p * v j p)
    (fun j _ => mul_self_nonneg _) (Finset.mem_univ i)

theorem der_germ (h : ∀ i, Germ (v i) p) (i : ι × I) : Germ (der v i) p := (h i.1).pdiff i.2

theorem energy_germ (h : ∀ i, Germ (v i) p) : Germ (energy v) p :=
  germ_sum (fun i => (h i).mul (h i))

theorem energy_op (A : V₂) (h : ∀ i, Germ (v i) p) :
    op A (energy v) p = 2 * source A v p + 2 * gamma A v p := by
  unfold energy source gamma
  rw [op_sum A (fun i => (h i).mul (h i)),Finset.mul_sum,Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [op_mul _ (h i) (h i)]; ring

theorem gamma_lower {R : V₂} (h : coercive R c) (v : ι → Field) (p : SpatialPoint) :
    c * energy (der v) p ≤ gamma R v p := by
  rw [energy,Fintype.sum_prod_type,Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => h _

theorem source_order (hv : ∀ i, Weight S d (fun n => V n i (x n)))
    (hop : ∀ i, Weight S e (fun n => op (A n) (V n i) (x n))) :
    Weight S (d+e) (fun n => source (A n) (V n) (x n)) :=
  Weight.sum (fun i => (hv i).mul (hop i))

theorem energy_order (hv : ∀ i, Weight S d (fun n => V n i (x n))) :
    Weight S (d+d) (fun n => energy (V n) (x n)) :=
  Weight.sum (fun i => (hv i).mul (hv i))

theorem energy_pd_order (h : ∀ᶠ n in atTop, ∀ i, Germ (V n i) (x n))
    (hv : ∀ i, Weight S d (fun n => V n i (x n)))
    (hd : ∀ i, Weight S e (fun n => der (V n) i (x n))) (j : I) :
    Weight S (d+e) (fun n => pd j (energy (V n)) (x n)) := by
  refine (Weight.sum fun i => ((hd (i,j)).prod (hv i) (show e+d ≤ d+e by omega)).add ((hv i).mul (hd (i,j)))).congr ?_
  filter_upwards [h] with n hn
  unfold energy
  rw [pd_word_sum (fun i => (hn i).mul (hn i))]
  exact Finset.sum_congr rfl fun i _ => (pd_mul (hn i) (hn i) j).symm

end Higher

end JSPPenrose.AMOuter.Curvature
