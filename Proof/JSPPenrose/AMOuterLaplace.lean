import JSPPenrose.AMOuterSecondJet

/-! Elliptic contractions of jets in a frame tending to an orthonormal frame. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace JSPPenrose.AMOuter.Curvature

open Filter Set
open scoped Topology ContDiff

variable {f g : Field} {x : SpatialPoint}

theorem hess_add (hf : Germ f x) (hg : Germ g x) :
    hess (fun p => f p + g p) x = hess f x + hess g x := by
  ext i j
  have he : pd i (fun p => f p + g p) =ᶠ[𝓝 x] fun p => pd i f p + pd i g p :=
    (hf.near.and hg.near).mono fun _ h => pd_add h.1 h.2 i
  exact (pd_congr he j).self_of_nhds.trans (pd_add (hf.pdiff i) (hg.pdiff i) j)

theorem hess_sub (hf : Germ f x) (hg : Germ g x) :
    hess (fun p => f p - g p) x = hess f x - hess g x := by
  ext i j
  have he : pd i (fun p => f p - g p) =ᶠ[𝓝 x] fun p => pd i f p - pd i g p :=
    (hf.near.and hg.near).mono fun _ h => pd_sub h.1 h.2 i
  exact (pd_congr he j).self_of_nhds.trans (pd_sub (hf.pdiff i) (hg.pdiff i) j)

theorem hess_mul (hf : Germ f x) (hg : Germ g x) :
    hess (fun p => f p * g p) x = g x • hess f x + f x • hess g x +
      ot (grad f x) (grad g x) + ot (grad g x) (grad f x) := by
  ext i j
  have he : pd i (fun p => f p * g p) =ᶠ[𝓝 x]
      fun p => pd i f p * g p + f p * pd i g p :=
    (hf.near.and hg.near).mono fun _ h => pd_mul h.1 h.2 i
  simp only [hess,grad,ot,Pi.smul_apply,smul_eq_mul,Pi.add_apply]
  rw [(pd_congr he j).self_of_nhds,pd_add ((hf.pdiff i).mul hg) (hf.mul (hg.pdiff i)),
    pd_mul (hf.pdiff i) hg,pd_mul hf (hg.pdiff i)]
  ring

theorem hess_sum {α : Type*} [Fintype α] {f : α → Field} (hf : ∀ i, Germ (f i) x) :
    hess (fun z => ∑ i, f i z) x = ∑ i, hess (f i) x := by
  ext i j
  have he : pd i (fun z => ∑ k, f k z) =ᶠ[𝓝 x] fun z => ∑ k, pd i (f k) z := by
    filter_upwards [eventually_all.mpr fun k => (hf k).near] with z hz
    exact partialDerivative_sum _ (fun k _ => (hz k).diff) i
  simp only [hess,grad,Finset.sum_apply]
  rw [(pd_congr he j).self_of_nhds]
  exact partialDerivative_sum _ (fun k _ => ((hf k).pdiff i).diff) j

theorem d₂_sum {α : Type*} [Fintype α] (R : V₂) (A : α → V₂) :
    d₂ R (∑ i, A i) = ∑ i, d₂ R (A i) := by
  simp only [d₂,d₁,Finset.sum_apply,Finset.mul_sum]
  calc
    _ = ∑ i, ∑ a, ∑ j, R i j * A a i j :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := Finset.sum_comm

abbrev Coeff (R : ℕ → V₂) : Prop := ∀ i j, Lim (fun n => R n i j) (eye i j)

def lap (R : V₂) (f : Field) : ℝ := d₂ R (hess f 0)

theorem d₂_limit {R M : ℕ → V₂} {A : V₂} (hR : Coeff R)
    (hM : ∀ i j, Lim (fun n => M n i j) (A i j)) :
    Lim (fun n => d₂ (R n) (M n)) (tr A) := by
  rw [tr,d₂_comm A eye]
  exact tendsto_finsetSum _ fun i _ =>
    tendsto_finsetSum _ fun j _ => (hR i j).mul (hM i j)

theorem lap_of_ot {R : ℕ → V₂} {f g : Seq} {a b : ℝ} {u v : V₁}
    (hR : Coeff R) (hf : J₁ f a u) (hg : J₁ g b v) :
    Lim (fun n => d₂ (R n) (ot (grad (f n) 0) (grad (g n) 0))) (d₁ u v) := by
  rw [← tr_ot]
  apply d₂_limit hR
  exact fun i j => (hf.pdlim i).mul (hg.pdlim j)

end JSPPenrose.AMOuter.Curvature
