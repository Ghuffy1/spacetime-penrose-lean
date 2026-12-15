import JSPPenrose.AMOuterTableEnergy

/-! Tables of partial derivatives and the two successive energies. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace JSPPenrose.AMOuter.Curvature

open Filter Set Metric
open scoped Topology ContDiff
namespace Higher

abbrev Table (k : ℕ) := Fin k → I

def table (k : ℕ) (f : Field) (a : Table k) : Field :=
  part (List.ofFn a) f

def Uniform (F : Seq) (k : ℕ) (T : Set SpatialPoint) : Prop :=
  ∀ w : List I, w.length ≤ k → ∃ C : ℝ, 0 ≤ C ∧
    ∀ᶠ n in atTop, ∀ z ∈ T, |part w (F n) z| ≤ C

variable {S : Scale} {x : ℕ → SpatialPoint} {q k a b j : ℕ}
    {F G : Seq} {u v w : List I}

variable {T U : Set SpatialPoint} {φ : ℕ → ℕ} {A : CoeffSeq}

theorem table_germ {f : Field} {p : SpatialPoint} (k : ℕ) (h : Germ f p)
    (i : Table k) : Germ (table k f i) p := part_germ _ h

theorem part_table (h : w.length = k) :
    ∃ a : Table k, ∀ f, part w f = table k f a := by
  subst k
  exact ⟨w.get,fun f => by simp [table]⟩

theorem part_der (h : w.length = k+1) :
    ∃ a : Table k × I, ∀ f, part w f = der (table k f) a := by
  induction w using List.reverseRecOn with
  | nil => simp at h
  | append_singleton w i _ =>
    obtain ⟨a,ha⟩ := part_table (w:=w) (k:=k) (by simpa using h)
    exact ⟨(a,i),fun f => by rw [part_append,ha]; rfl⟩

theorem part_twice (h : w.length = k+2) :
    ∃ a : Table k × I × I, ∀ f,
      part w f = der (der (table k f)) ((a.1,a.2.1),a.2.2) := by
  induction w using List.reverseRecOn with
  | nil => simp at h
  | append_singleton w i _ =>
    obtain ⟨⟨a,j⟩,ha⟩ := part_der (w:=w) (k:=k) (by simpa using h)
    exact ⟨(a,j,i),fun f => by rw [part_append,ha]; rfl⟩

theorem Uniform.small (h : Uniform F k T) (hs : U ⊆ T) : Uniform F k U := by
  intro w hw
  obtain ⟨C,hC,hc⟩ := h w hw
  exact ⟨C,hC,hc.mono fun _ hn z hz => hn _ (hs hz)⟩

theorem Uniform.step (h : Uniform F k T) (hφ : Tendsto φ atTop atTop) :
    Uniform (F ∘ φ) k T := by
  intro w hw
  obtain ⟨C,hC,hc⟩ := h w hw
  exact ⟨C,hC,hφ.eventually hc⟩

theorem Uniform.weight (h : Uniform F k T) (ht : ∀ᶠ n in atTop, x n ∈ T)
    (S : Scale) (hw : w.length ≤ k) : Weight S 0 (values x F w) := by
  obtain ⟨C,hC,hc⟩ := h w hw
  exact bounded S (K:=C) ((hc.and ht).mono fun _ hn => hn.1 _ hn.2)

theorem Uniform.bound_energy (h : Uniform F k T) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ᶠ n in atTop, ∀ y ∈ T, 1 ≤ M - energy (table k (F n)) y := by
  choose C hc hC using fun a : Table k => h (List.ofFn a) (by simp)
  refine ⟨(∑ i, C i^2)+1,le_add_of_nonneg_left (Finset.sum_nonneg fun i _ => sq_nonneg _),?_⟩
  filter_upwards [eventually_all.mpr hC] with n hn y hy
  rw [le_sub_iff_add_le,add_comm 1]
  apply add_le_add_left
  exact Finset.sum_le_sum fun i _ => by
    rw [← sq,← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hn i y hy) _

theorem Equation.table {B : Seq} (h : Equation S x q F A B)
    (hF : Rated S x (q+2) (q+4) F) (a : Table (q+2)) :
    Weight S 1 (fun n => op (A n (x n)) (Higher.table (q+2) (F n) a) (x n)) := by
  have ht := h.commute hF (List.ofFn a) (by simp)
  rw [List.length_ofFn,show q+2-(q+1) = 1 by omega] at ht
  exact ht

theorem Equation.der {B : Seq} (h : Equation S x q F A B)
    (hF : Rated S x (q+2) (q+4) F) (a : Table (q+2) × I) :
    Weight S 2 (fun n => op (A n (x n)) (Higher.der (Higher.table (q+2) (F n)) a) (x n)) := by
  have ht := h.commute hF (List.ofFn a.1 ++ [a.2]) (by simp)
  rw [show (List.ofFn a.1 ++ [a.2]).length - (q+1) = 2 by
    simp only [List.length_append,List.length_ofFn,List.length_singleton]; omega] at ht
  simpa only [part_append] using! ht

end Higher

end JSPPenrose.AMOuter.Curvature
