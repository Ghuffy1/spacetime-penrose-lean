import JSPPenrose.AMOuterOnGraph

/-! Hessian under the graph frame change. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace JSPPenrose.AMOuter.Curvature

open Filter Set
open scoped Topology ContDiff

variable {h : Seq} {L : ℕ → Plane} {n : ℕ} {p : SpatialPoint}
    {x : ℕ → SpatialPoint} {r : ℕ → ℝ} {f : Field}

def rowTerm (f : Field) (x : ℕ → SpatialPoint) (r : ℕ → ℝ) (L : ℕ → Plane)
    (h : Seq) (n : ℕ) (i k : I) : Field :=
  fun p => axis L h i k n p * pd k f (localMap x r L h n p)

theorem OnGraph.term (G : OnGraph f x r L h n p) (i k : I) :
    Germ (rowTerm f x r L h n i k) p :=
  (axis_germ G.high i k).mul (atPoint_germ (germ_position G.high) (G.base.pdiff k))

theorem OnGraph.row (G : OnGraph f x r L h n p) (i j : I) :
    pd j (fun z => ∑ k, rowTerm f x r L h n i k z) p =
      sf h i j n p * d₁ (L n).n (grad f (localMap x r L h n p)) +
        r n * reframe (axes (L n) (grad (h n) p)) (hess f (localMap x r L h n p)) i j := by
  refine (partialDerivative_sum _ (fun k _ => (G.term i k).diff) j).trans ?_
  unfold reframe bil d₁
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  change pd j (fun z => axis L h i k n z * pd k f (localMap x r L h n z)) p = _
  have hz : Germ (fun z => pd k f (localMap x r L h n z)) p :=
    atPoint_germ (germ_position G.high) (G.base.pdiff k)
  rw [pd_mul (axis_germ G.high i k) hz,
    axis_der G.high,pd_pull G.high (G.base.pdiff k)]
  change sf h i j n p * (L n).n k * pd k f _ +
      axis L h i k n p * (r n * d₁ (axes (L n) (grad (h n) p) j) (grad (pd k f) _)) =
    sf h i j n p * ((L n).n k * pd k f _) +
      r n * (axis L h i k n p * d₁ (grad (pd k f) _) (axes (L n) (grad (h n) p) j))
  rw [d₁_comm (grad (pd k f) _)]
  ring

theorem OnGraph.second (G : OnGraph f x r L h n p) (i j : I) :
    sf h i j n p * (d₁ (L n).n (grad f (localMap x r L h n p)) + (L n).a) +
      r n * reframe (axes (L n) (grad (h n) p)) (hess f (localMap x r L h n p)) i j = 0 := by
  have he : (fun z => (∑ k, rowTerm f x r L h n i k z) +
      ((L n).v i + (L n).a * der h i n z)) =ᶠ[𝓝 p] fun _ => 0 :=
    G.near.mono fun _ hz => hz.first i
  have hh := (pd_congr he j).self_of_nhds
  have hk := (germ_const p (L n).a).mul (G.high.pdiff i)
  rw [pd_add (germ_sum (G.term i)) ((germ_const _ _).add hk),G.row i j,
    pd_add (germ_const _ _) hk,pd_mul (germ_const _ _) (G.high.pdiff i),
    pd_const,pd_const,pd_const] at hh
  unfold sf der
  linarith

theorem OnGraph.hessian (G : OnGraph f x r L h n p) :
    hess (h n) p = (-r n * num (L n) (grad (h n) p)) •
      reframe (axes (L n) (grad (h n) p)) (hess f (localMap x r L h n p)) := by
  ext i j
  change sf h i j n p = -r n * num (L n) (grad (h n) p) *
    reframe (axes (L n) (grad (h n) p)) (hess f (localMap x r L h n p)) i j
  linear_combination num (L n) (grad (h n) p) * (G.second i j) -
    sf h i j n p * G.slope.inverse

end JSPPenrose.AMOuter.Curvature
