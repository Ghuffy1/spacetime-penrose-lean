module

public import ProfileEstimates.JoinWeakEquation
public import JSPPenrose.ReflectedCoefficientExtension

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace JSPPenrose.FixedProfileJet

open Filter Set Matrix Metric MeasureTheory NeumannReflection
open EllipticPdes.Sobolev EllipticPdes.Regularity EllipticPdes.Embedding
open scoped Topology NNReal

private theorem quadratic_loss (A B : CovariantTensor) (h : ℝ) (hh : 0 ≤ h)
    (hclose : ∀ i k, |A i k-B i k| ≤ h) (v : CartesianPoint) :
    (∑ i, ∑ k, A i k*v i*v k) - (∑ i, ∑ k, B i k*v i*v k) ≤ 3*h*(∑ i, (v i)^2) := by
  have hterm (i k : SpatialIndex) : A i k*v i*v k - B i k*v i*v k ≤ h*((v i)^2+(v k)^2)/2 := by
    calc
      _ = (A i k-B i k)*(v i*v k) := by ring
      _ ≤ |(A i k-B i k)*(v i*v k)| := le_abs_self _
      _ = |A i k-B i k| * (|v i| * |v k|) := by rw [abs_mul,abs_mul]
      _ ≤ h*(|v i| * |v k|) := mul_le_mul_of_nonneg_right (hclose i k) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      _ ≤ _ := by
        have hprod : |v i| * |v k| ≤ ((v i)^2+(v k)^2)/2 := by
          nlinarith only [sq_nonneg (|v i| - |v k|),sq_abs (v i),sq_abs (v k)]
        linarith only [mul_le_mul_of_nonneg_left hprod hh]
  have ha := Finset.sum_le_sum (s := Finset.univ) fun (i : SpatialIndex) _ =>
    Finset.sum_le_sum (s := Finset.univ) fun (k : SpatialIndex) _ => hterm i k
  simp only [Finset.sum_sub_distrib] at ha
  apply ha.trans
  simp only [Fin.sum_univ_three]
  linarith only

/-- A C¹ matrix that is coercive at the center of a chart has a Lipschitz
uniformly elliptic extension agreeing with it on a neighborhood of that
point. Projection keeps every coefficient value inside one closed ball. -/
theorem local_height_operator_of_coercive_matrix (A : TensorField) (x : SpatialPoint)
    (hA : ∀ i k, ContDiffAt ℝ 1 (fun y => A y i k) x)
    (lam : ℝ) (hlam : 0 < lam)
    (hcenter : ∀ v : CartesianPoint, lam * (∑ i, (v i)^2) ≤ ∑ i, ∑ k, A x i k * v i * v k) :
    ∃ (L : FullEllipticOp 3) (_ : IsLipCoeff L.toEllipticCoeff),
      L.b = (fun _ _ => 0) ∧ L.c = (fun _ => 0) ∧ ∀ᶠ y in 𝓝 x, ∀ i k, L.a y i k = A y i k := by
  classical
  choose K V hV hLip using fun i k => (hA i k).exists_lipschitzOnWith
  have hpert (i k : SpatialIndex) : ∀ᶠ y in 𝓝 x, |A x i k - A y i k| < lam/6 := by
    have ht := (((continuousAt_const (y := A x i k)).sub (hA i k).continuousAt).abs).tendsto
    change Tendsto (fun y => |A x i k-A y i k|) (𝓝 x) (𝓝 |A x i k-A x i k|) at ht
    rw [sub_self,abs_zero] at ht
    exact ht.eventually (eventually_lt_nhds (show 0 < lam/6 by positivity))
  have hnear : ∀ᶠ y in 𝓝 x, ∀ i k, y ∈ V i k ∧ |A x i k-A y i k| < lam/6 :=
    Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr fun k =>
      Filter.Eventually.and (hV i k) (hpert i k)
  obtain ⟨r,hr,hrV⟩ := Metric.mem_nhds_iff.mp hnear
  let R := r/2
  have hR : 0 < R := half_pos hr
  let D := closedBall x R
  let proj := closedBallProjection x R hR.le
  let E := fun y => A (proj y)
  have hmem y : proj y ∈ D := closedBallProjection_mem x R hR.le y
  have hd : D ⊆ ball x r := closedBall_subset_ball (half_lt_self hr)
  have hlocal (y : SpatialPoint) (hy : y ∈ D) := hrV (hd hy)
  have he (i k : SpatialIndex) : LipschitzWith (K i k) (fun y => E y i k) := by
    have h := (hLip i k).comp ((closedBallProjection_lipschitzWith x R hR.le).lipschitzOnWith (s := univ))
      (fun y _ => (hlocal _ (hmem y) i k).1)
    simpa only [mul_one,lipschitzOnWith_univ,Function.comp_def] using h
  let Q : ℝ := ∑ i, ∑ k, |A x i k|
  have hQ : 0 ≤ Q := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun k _ => abs_nonneg _
  have hentry (i k : SpatialIndex) : |A x i k| ≤ Q :=
    (Finset.single_le_sum (fun j _ => abs_nonneg (A x i j)) (Finset.mem_univ k)).trans
      (Finset.single_le_sum (fun a _ => Finset.sum_nonneg fun j _ => abs_nonneg (A x a j)) (Finset.mem_univ i))
  have hbound (i k : SpatialIndex) (y : SpatialPoint) : |E y i k| ≤ Q + lam/6 := by
    have h := ((hlocal _ (hmem y) i k).2).le
    have h' := abs_add_le (A x i k) (E y i k - A x i k)
    rw [add_sub_cancel] at h'
    rw [abs_sub_comm] at h
    exact h'.trans (add_le_add (hentry i k) h)
  let a : EllipticCoeff 3 := {
    a := E
    lam := lam/2
    Λ := Q + lam/6
    lam_pos := half_pos hlam
    Λ_nonneg := by positivity
    measurable := fun i k => (he i k).continuous.measurable
    bdd := fun i k => Eventually.of_forall (hbound i k)
    elliptic := Eventually.of_forall fun y v => by
      have h := quadratic_loss (A x) (E y) (lam/6) (by positivity)
        (fun i k => ((hlocal _ (hmem y) i k).2).le) v
      linarith only [h,hcenter v] }
  let L : FullEllipticOp 3 := { a with
    b := fun _ _ => 0
    c := fun _ => 0
    Bsup := 0
    Csup := 0
    Bsup_nonneg := le_rfl
    Csup_nonneg := le_rfl
    b_meas := fun _ => measurable_const
    c_meas := measurable_const
    b_bdd := fun _ => Eventually.of_forall fun _ => by simp
    c_bdd := Eventually.of_forall fun _ => by simp }
  let G : ℝ≥0 := ∑ i, ∑ k, K i k
  have hK (i k : SpatialIndex) : K i k ≤ G :=
    (Finset.single_le_sum (fun j _ => (bot_le : (0:ℝ≥0) ≤ K i j)) (Finset.mem_univ k)).trans
      (Finset.single_le_sum (fun a _ => (bot_le : (0:ℝ≥0) ≤ ∑ j, K a j)) (Finset.mem_univ i))
  have hL : IsLipCoeff L.toEllipticCoeff := {
    A1 := G
    A1_nonneg := G.property
    lip := fun i k y z => by
      have h := ((he i k).weaken (hK i k)).dist_le_mul y z
      rw [Real.dist_eq,dist_eq_norm] at h
      exact h }
  refine ⟨L,hL,rfl,rfl,?_⟩
  filter_upwards [closedBall_mem_nhds x hR] with y hy i k
  change A (proj y) i k = A y i k
  rw [show proj y = y from closedBallProjection_eq_self x R hR.le hy]

end JSPPenrose.FixedProfileJet
