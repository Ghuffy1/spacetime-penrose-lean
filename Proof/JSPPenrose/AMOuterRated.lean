import JSPPenrose.AMOuterWords

/-! A derivative filtration for the quasilinear commutator estimate. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace JSPPenrose.AMOuter.Curvature

open Filter Set Metric
open scoped Topology ContDiff
namespace Higher

def Regular (x : ℕ → SpatialPoint) (F : Seq) : Prop := ∀ᶠ n in atTop, Germ (F n) (x n)

def values (x : ℕ → SpatialPoint) (F : Seq) (w : List I) : ℕ → ℝ :=
  fun n => part w (F n) (x n)

structure Rated (S : Scale) (x : ℕ → SpatialPoint) (q k : ℕ) (F : Seq) : Prop where
  reg : Regular x F
  cost : ∀ w : List I, w.length ≤ k → Weight S (w.length-q) (values x F w)

variable {S : Scale} {x : ℕ → SpatialPoint} {q k a b j : ℕ}
    {F G : Seq} {u v w : List I}

theorem product_order (hF : Regular x F) (hG : Regular x G) (w : List I)
    (h : ∀ u v : List I, u.length + v.length = w.length →
      Weight S a (fun n => values x F u n * values x G v n)) :
    Weight S a (values x (fun n z => F n z * G n z) w) := by
  induction w generalizing F G with
  | nil => exact h [] [] rfl
  | cons i w ih =>
    have h1 := ih (F:=fun n => pd i (F n)) (G:=G)
      (hF.mono fun _ hc => hc.pdiff i) hG
      (fun u v h' => h (i::u) v (by simp only [List.length_cons]; omega))
    have h2 := ih (F:=F) (G:=fun n => pd i (G n)) hF
      (hG.mono fun _ hc => hc.pdiff i)
      (fun u v h' => h u (i::v) (by simp only [List.length_cons]; omega))
    exact (h1.add h2).congr ((hF.and hG).mono fun _ hc =>
      (part_mul_cons i w hc.1 hc.2).symm)

theorem commutator_order (hF : Regular x F) (hG : Regular x G) (w : List I)
    (h : ∀ u v : List I, 0 < u.length → u.length + v.length = w.length →
      Weight S a (fun n => values x F u n * values x G v n)) :
    Weight S a (fun n => values x (fun n z => F n z * G n z) w n -
      F n (x n) * values x G w n) := by
  induction w generalizing G with
  | nil =>
    exact ((fixed S 0).mono (Nat.zero_le a)).congr
      (Eventually.of_forall fun n => (sub_self _).symm)
  | cons i w ih =>
    have h1 := product_order (F:=fun n => pd i (F n)) (G:=G)
      (hF.mono fun _ hc => hc.pdiff i) hG w
      (fun u v h' => h (i::u) v (by simp) (by simp only [List.length_cons]; omega))
    have h2 := ih (G:=fun n => pd i (G n))
      (hG.mono fun _ hc => hc.pdiff i)
      (fun u v hu h' => h u (i::v) hu (by simp only [List.length_cons]; omega))
    refine (h1.add h2).congr ?_
    filter_upwards [hF,hG] with n hf hg
    simp only [values,part_mul_cons i w hf hg,part_cons]
    ring

theorem Rated.restrict (h : Rated S x q k F) (ha : a ≤ q) (hb : b ≤ k) : Rated S x a b F :=
  ⟨h.reg,fun w hw => (h.cost w (hw.trans hb)).mono (by omega)⟩

theorem Rated.value (h : Rated S x q k F) :
    Weight S 0 (fun n => F n (x n)) := by
  have hh := h.cost [] (by simp)
  rw [List.length_nil,Nat.zero_sub] at hh
  exact hh

theorem Rated.const {f : ℕ → ℝ} (h : Weight S 0 f) :
    Rated S x q k (fun n _ => f n) := by
  refine ⟨Eventually.of_forall fun _ => germ_const _ _,?_⟩
  intro w hw
  cases w with
  | nil => rw [List.length_nil,Nat.zero_sub]; exact h
  | cons i w =>
    refine ((fixed S 0).mono (Nat.zero_le _)).congr ?_
    exact Eventually.of_forall fun _ => by simp only [values,part_const,List.cons_ne_nil,ite_false]

theorem Rated.fixed (S : Scale) (x : ℕ → SpatialPoint) (q k : ℕ) (r : ℝ) :
    Rated S x q k (fun _ _ => r) := .const (Higher.fixed _ _)

theorem Rated.congr (h : Rated S x q k F)
    (he : ∀ᶠ n in atTop, F n =ᶠ[𝓝 (x n)] G n) : Rated S x q k G :=
  ⟨(h.reg.and he).mono fun _ a => a.1.congr a.2,fun w hw =>
    (h.cost w hw).congr (he.mono fun _ a => (part_congr w a).self_of_nhds)⟩

theorem Rated.add (h : Rated S x q k F) (e : Rated S x q k G) :
    Rated S x q k (fun n z => F n z + G n z) :=
  ⟨(h.reg.and e.reg).mono fun _ a => a.1.add a.2,
    fun w hw => ((h.cost w hw).add (e.cost w hw)).congr
      ((h.reg.and e.reg).mono fun _ a => (part_add w a.1 a.2).symm)⟩

theorem Rated.sub (h : Rated S x q k F) (e : Rated S x q k G) :
    Rated S x q k (fun n z => F n z - G n z) :=
  ⟨(h.reg.and e.reg).mono fun _ a => a.1.sub a.2,
    fun w hw => ((h.cost w hw).sub (e.cost w hw)).congr
      ((h.reg.and e.reg).mono fun _ a => (part_sub w a.1 a.2).symm)⟩

theorem Rated.mul (h : Rated S x q k F) (e : Rated S x q k G) :
    Rated S x q k (fun n z => F n z * G n z) := by
  refine ⟨(h.reg.and e.reg).mono fun _ a => a.1.mul a.2,?_⟩
  intro w hw
  apply product_order h.reg e.reg
  intro u v hu
  exact (h.cost u (by omega)).prod (e.cost v (by omega)) (by omega)

theorem Rated.sum {ι : Type*} [Fintype ι] {f : ι → Seq}
    (h : ∀ i, Rated S x q k (f i)) : Rated S x q k (fun n z => ∑ i, f i n z) := by
  have hreg := eventually_all.mpr (fun i => (h i).reg)
  refine ⟨hreg.mono fun _ hn => germ_sum hn,?_⟩
  intro w hw
  exact (Weight.sum (fun i => (h i).cost w hw)).congr
    (hreg.mono fun _ hn => (part_sum w hn).symm)

theorem Rated.pdiff (h : Rated S x (q+1) (k+1) F) (i : I) :
    Rated S x q k (fun n => pd i (F n)) := by
  refine ⟨h.reg.mono fun _ hf => hf.pdiff i,?_⟩
  intro w hw
  have hh := h.cost (i::w) (by simpa using hw)
  rw [List.length_cons,Nat.add_sub_add_right] at hh
  exact hh

end Higher

end JSPPenrose.AMOuter.Curvature
