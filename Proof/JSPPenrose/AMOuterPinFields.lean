import JSPPenrose.AMOuterMinJets
import JSPPenrose.AMOuterBackground

/-! Families of pinning tensors tending smoothly to zero. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace JSPPenrose.AMOuter.Curvature

open Filter Set Metric Higher
open scoped Topology ContDiff
namespace Pinning

abbrev Family := I → I → Seq

def vary (D : Background) (Ξ : Family) (n : ℕ) : Background :=
  { D with K := fun i j => Ξ i j n }

def extract (Ξ : Family) (φ : ℕ → ℕ) : Family := fun i j => Ξ i j ∘ φ

def moving (D : Background) (Ξ : Family) (L : ℕ → Plane) (h : Seq)
    (x : ℕ → SpatialPoint) (r u t : ℕ → ℝ) : Perturbation :=
  { Curvature.perturb D L h x r u t with tensor := fun i j n =>
      (Curvature.perturb (vary D Ξ n) L h x r u t).tensor i j n }

structure NullField (U : Set SpatialPoint) (F : Seq) : Prop where
  reg : ∀ n, ∀ z ∈ U, Germ (F n) z
  bound : ∀ w : List I, ∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ z ∈ U, |part w (F n) z| ≤ ε

def Null (U : Set SpatialPoint) (Ξ : Family) : Prop := ∀ i j, NullField U (Ξ i j)

variable {U V : Set SpatialPoint} {F : Seq} {Ξ : Family} {φ : ℕ → ℕ}

theorem NullField.pdiff (h : NullField U F) (i : I) : NullField U (fun n => pd i (F n)) :=
  ⟨fun n z hz => (h.reg n z hz).pdiff i,fun w => h.bound (i::w)⟩

theorem NullField.value (h : NullField U F) {y : ℕ → SpatialPoint}
    (hy : ∀ᶠ n in atTop, y n ∈ U) : Lim (fun n => F n (y n)) 0 := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hy,h.bound [] (ε/2) (half_pos hε)] with n hn hb
  rw [Real.dist_eq,sub_zero]
  exact (hb (y n) hn).trans_lt (half_lt_self hε)

theorem Null.subset (h : Null U Ξ) (hs : V ⊆ U) : Null V Ξ :=
  fun i j => ⟨fun n z hz => (h i j).reg n z (hs hz),fun w ε he =>
    ((h i j).bound w ε he).mono fun _ hn z hz => hn z (hs hz)⟩

theorem Null.extract (h : Null U Ξ) (hφ : Tendsto φ atTop atTop) :
    Null U (Pinning.extract Ξ φ) :=
  fun i j => ⟨fun n => (h i j).reg (φ n),fun w ε he => hφ.eventually ((h i j).bound w ε he)⟩

theorem Null.of_damped {e : ℕ → ℝ} {a : ℕ → ℕ}
    (hr : ∀ i j n, ∀ z ∈ U, Germ (Ξ i j n) z)
    (he : Lim e 0) (ha : Tendsto a atTop atTop)
    (hb : ∀ n, ∀ i j, ∀ w : List I, w.length ≤ a n →
      ∀ z ∈ U, |part w (Ξ i j n) z| ≤ e n) : Null U Ξ := by
  refine fun i j => ⟨hr i j,?_⟩
  intro w ε hε
  filter_upwards [ha.eventually (eventually_ge_atTop w.length),
    he.eventually (gt_mem_nhds hε)] with n hn ht
  exact fun z hz => (hb n i j w hn z hz).trans (le_of_lt ht)

end Pinning

end JSPPenrose.AMOuter.Curvature
