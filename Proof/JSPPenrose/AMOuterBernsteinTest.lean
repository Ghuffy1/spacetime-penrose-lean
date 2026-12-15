import JSPPenrose.AMOuterEnergyErrors
import JSPPenrose.AMOuterScaleChoice
import JSPPenrose.AMOuterFields

/-! Blowing up the first unbounded order at a maximum of the localized quotient is impossible. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace JSPPenrose.AMOuter.Curvature

open Filter Set Metric
open scoped Topology ContDiff
namespace Higher

variable {ι : Type*} [Fintype ι] {v : ι → Field} {p : SpatialPoint}
    {S : Scale} {x : ℕ → SpatialPoint} {V : ℕ → ι → Field} {A : ℕ → V₂}
    {q k d e : ℕ} {F : Seq} {c : ℝ}

variable {χ : Field} {M : ℝ} {T : Set SpatialPoint}

def Admissible (F : Seq) (T : Set SpatialPoint) (c : ℝ) : Prop :=
  ∀ {φ : ℕ → ℕ} {x : ℕ → SpatialPoint}, Tendsto φ atTop atTop →
    (∀ᶠ n in atTop, x n ∈ T) →
    ∀ S : Scale, ∀ q : ℕ, Rated S x (q+2) (q+4) (F ∘ φ) →
    ∃ A B, Equation S x q (F ∘ φ) A B ∧ ∀ᶠ n in atTop, coercive (A n (x n)) c

theorem zoom_rated (hu : Uniform F (q+2) T) (ht : ∀ᶠ n in atTop, x n ∈ T) (hr : Regular x F)
    (hl : ∀ n, S n ^ 2 * energy (der (table (q+2) (F n))) (x n) ≤ 1)
    (hh : ∀ n, S n ^ 4 * energy (der (der (table (q+2) (F n)))) (x n) ≤ 1) :
    Rated S x (q+2) (q+4) F := by
  refine ⟨hr,?_⟩
  intro w hw
  by_cases h : w.length ≤ q+2
  · exact (hu.weight ht S h).mono (Nat.zero_le _)
  refine ⟨1,zero_le_one,Eventually.of_forall fun n => ?_⟩
  rcases (by omega : w.length = q+3 ∨ w.length = q+4) with h1|h2
  · obtain ⟨a,ha⟩ := part_der (k:=q+2) h1
    rw [values,ha,show w.length-(q+2)=1 by omega]
    exact single_lower (S.positive n) (le_energy _ _ _) (hl n)
  · obtain ⟨a,ha⟩ := part_twice (k:=q+2) h2
    rw [values,ha,show w.length-(q+2)=2 by omega]
    exact single_lower (S.positive n) (le_energy _ _ _) (hh n)

theorem zoom_terms {A : CoeffSeq} {B : Seq} (hf : Rated S x (q+2) (q+4) F)
    (he : Equation S x q F A B)
    (hl : ∀ n, S n ^ 2 * energy (der (table (q+2) (F n))) (x n) ≤ 1)
    (hh : ∀ n, S n ^ 4 * energy (der (der (table (q+2) (F n)))) (x n) ≤ 1) :
    Terms S x (fun n => A n (x n)) (fun n => table (q+2) (F n)) := by
  refine ⟨hf.reg.mono fun _ hn => table_germ _ hn,fun i j => (he.coeff i j).value,
    ?_,?_,?_,he.table hf,he.der hf⟩
  · intro i
    have h := hf.cost (List.ofFn i) (by simp)
    rw [List.length_ofFn,Nat.sub_self] at h
    exact h
  · exact fun i => ⟨1,zero_le_one,Eventually.of_forall fun n =>
      single_lower (S.positive n) (le_energy _ _ i) (hl n)⟩
  · exact fun i => ⟨1,zero_le_one,Eventually.of_forall fun n =>
      single_lower (S.positive n) (le_energy _ _ i) (hh n)⟩

theorem Terms.contradiction (h : Terms S x A V) (hc : 0 < c)
    (ha : ∀ᶠ n in atTop, coercive (A n) c)
    (hd : ∀ᶠ n in atTop, 1 ≤ M - energy (V n) (x n))
    (hχ : Rated S x 2 2 (fun _ => χ))
    (hp : ∀ᶠ n in atTop, 0 < χ (x n))
    (hl : Tendsto (fun n => S n / χ (x n)) atTop (𝓝 0))
    (hm : ∀ᶠ n in atTop, IsLocalMax (ratio χ M (V n)) (x n))
    (hh : ∀ᶠ n in atTop, 1/8 ≤ S n ^ 4 *
      (energy (der (V n)) (x n)^2 + energy (der (der (V n))) (x n))) : False := by
  have hi := (h.errors M hχ hl).eventually (lt_mem_nhds (show -(c* (1/8)) < 0 by
    exact neg_neg_of_pos (by positivity)))
  obtain ⟨n,ha',hd',hg,hp',hr,hm',hh',he⟩ :=
    (ha.and (hd.and (hχ.reg.and (hp.and (h.regular.and (hm.and (hh.and hi))))))).exists
  have hn := bernstein hc ha' hg hp' hr hd' hm'
  linarith only [he,mul_le_mul_of_nonneg_left hh' hc.le,
    mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ S n^4) hn]

theorem no_blowup {φ : ℕ → ℕ} (h : Admissible F T c) (hc : 0 < c)
    (hφ : Tendsto φ atTop atTop) (ht : ∀ᶠ n in atTop, x n ∈ T) (hr : Regular x (F ∘ φ))
    (hu : Uniform F (q+2) T) (hχ : ∀ S : Scale, Rated S x 2 2 (fun _ => χ))
    (hp : ∀ᶠ n in atTop, 0 < χ (x n))
    (hd : ∀ᶠ n in atTop, 1 ≤ M - energy (table (q+2) (F (φ n))) (x n))
    (hm : ∀ᶠ n in atTop, IsLocalMax (ratio χ M (table (q+2) (F (φ n)))) (x n))
    (he : Tendsto (fun n => energy (der (table (q+2) (F (φ n)))) (x n)) atTop atTop)
    (hy : Tendsto (fun n => χ (x n)^2 *
      energy (der (table (q+2) (F (φ n)))) (x n)) atTop atTop) : False := by
  obtain ⟨S,hl,h1,h2,hlower⟩ := zoom_scale
    (Y:=fun n => χ (x n)) (fun n => energy_nn (der (table (q+2) (F (φ n)))) (x n))
    (fun n => energy_nn (der (der (table (q+2) (F (φ n))))) (x n)) he hy
  have hf := zoom_rated (hu.step hφ) ht hr h1 h2
  obtain ⟨A,B,heq,hco⟩ := h hφ ht S q hf
  exact (zoom_terms hf heq h1 h2).contradiction hc hco hd (hχ S) hp hl hm hlower

end Higher

end JSPPenrose.AMOuter.Curvature
