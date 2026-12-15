import JSPPenrose.AMOuterRated

/-! Differentiating the equation isolates the principal part even at the last unbounded order. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace JSPPenrose.AMOuter.Curvature

open Filter Set Metric
open scoped Topology ContDiff
namespace Higher

def op (A : V₂) (f : Field) (z : SpatialPoint) : ℝ := d₂ A (hess f z)

abbrev CoeffSeq := ℕ → SpatialPoint → V₂

variable {S : Scale} {x : ℕ → SpatialPoint} {q k a b j : ℕ}
    {F G : Seq} {u v w : List I}

variable {A : CoeffSeq}

structure Equation (S : Scale) (x : ℕ → SpatialPoint) (q : ℕ) (F : Seq)
    (A : CoeffSeq) (B : Seq) : Prop where
  coeff : ∀ i j, Rated S x (q+1) (q+3) (fun n z => A n z i j)
  rhs : Rated S x (q+1) (q+3) B
  eqn : ∀ᶠ n in atTop, ∀ᶠ z in 𝓝 (x n), op (A n z) (F n) z = B n z

theorem Equation.commute {B : Seq} (h : Equation S x q F A B)
    (hF : Rated S x (q+2) (q+4) F) (w : List I) (hw : w.length ≤ q+3) :
    Weight S (w.length-(q+1)) (fun n => op (A n (x n)) (part w (F n)) (x n)) := by
  let W (i j : I) : Seq := fun n z => A n z i j * hess (F n) z i j
  have hc (i j : I) : Weight S (w.length-(q+1)) (fun n =>
      values x (W i j) w n - A n (x n) i j *
        values x (fun m z => hess (F m) z i j) w n) := by
    have hg := (hF.pdiff i).pdiff j
    apply commutator_order (h.coeff i j).reg hg.reg w
    intro u v hpu hs
    exact ((h.coeff i j).cost u (by omega)).prod (hg.cost v (by omega)) (by omega)
  refine ((h.rhs.cost w hw).sub (Weight.sum (fun i => Weight.sum (hc i)))).congr ?_
  filter_upwards [h.eqn,hF.reg,eventually_all.mpr fun i => eventually_all.mpr
    fun j => (h.coeff i j).reg] with n he hf ha
  have hh (i j : I) : Germ (W i j n) (x n) := (ha i j).mul ((hf.pdiff i).pdiff j)
  have ht : values x B w n = ∑ i, ∑ j, values x (W i j) w n := by
    have he' : B n =ᶠ[𝓝 (x n)] fun z => ∑ i, ∑ j, W i j n z := he.mono fun _ hz => hz.symm
    refine (part_congr w he').self_of_nhds.trans ?_
    rw [part_sum w (fun i => germ_sum (hh i))]
    exact Finset.sum_congr rfl (fun i _ => part_sum w (hh i))
  rw [ht]
  simp only [values,part_two w hf,Finset.sum_sub_distrib,sub_sub_cancel,op,d₂,d₁]

end Higher

end JSPPenrose.AMOuter.Curvature
