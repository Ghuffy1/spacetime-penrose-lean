import JSPPenrose.AMOuterRatedPerturb
import JSPPenrose.AMOuterCommutator

/-! Application of the derivative filtration to the rotated viscous Jang equation. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace JSPPenrose.AMOuter.Curvature

open Filter Set Metric
open scoped Topology ContDiff
namespace Higher

variable {S : Scale} {x y : ℕ → SpatialPoint} {q k : ℕ}
    {F G : Seq} {D : Background} {L : Plane} {P : Perturbation}
    {u t ν : ℕ → ℝ} {T U : Set SpatialPoint}


theorem Rated.angle (h : Rated S x (q+2) (k+1) F) (L : Plane) :
    Rated S x (q+1) k (Curvature.angle F (fun _ => L.v) (fun _ => L.a)) :=
  (Rated.fixed S x (q+1) k L.a).sub
    (Rated.sum fun i => (Rated.fixed _ _ _ _ (L.v i)).mul (h.pdiff i))

theorem Rated.length (h : Rated S x (q+2) (k+1) F) (hp : RatedPerturb S x (q+1) k P) :
    Rated S x (q+1) k (lengthSq P F) :=
  ((Rated.fixed S x (q+1) k 1).add
    (Rated.sum fun i => (h.pdiff i).mul (h.pdiff i))).add hp.normal

theorem rated_equation {d : Seq}
    (h : Rated S x (q+2) (q+4) F) (hp : RatedPerturb S x (q+1) (q+3) P)
    (ha : Rated S x (q+1) (q+3) d)
    (hd : ∀ᶠ n in atTop, d n (x n) ≠ 0)
    (hν : ∀ j : ℕ, Weight S 0 (fun n => ν n / d n (x n)^j))
    (hl : ∀ᶠ n in atTop, 1/2 ≤ lengthSq P F n (x n))
    (he : ∀ᶠ n in atTop, ∀ᶠ z in 𝓝 (x n),
      equation (principal P F d (fun _ => L.v) ν) F n z =
        force P F d (fun _ => L.v) ν n z) :
    Equation S x q F (asMat (principal P F d (fun _ => L.v) ν))
      (force P F d (fun _ => L.v) ν) := by
  let W := Rated.fixed S x (q+1) (q+3)
  have hw := h.length hp
  have hi := hw.inv (by norm_num) hl
  have hr := hw.sqrt (by norm_num) hl
  have hm (i : I) : Rated S x (q+1) (q+3) (mixed P F i) :=
    (hp.mixed i).sub (h.pdiff i)
  have hg (i j : I) : Rated S x (q+1) (q+3) (inverse P F i j) :=
    ((W (eye i j)).add (hp.tang i j)).sub (hi.mul ((hm i).mul (hm j)))
  have hv (i : I) : Rated S x (q+1) (q+3) (vertProj P F d (fun _ => L.v) i) :=
    (W (L.v i)).sub (ha.mul (hi.mul (hm i)))
  have hn (j : ℕ) := ha.quotient hd hν j
  have hR (i j : I) : Rated S x (q+1) (q+3) (principal P F d (fun _ => L.v) ν i j) :=
    (hg i j).add ((((hn 1).mul hr).mul (hg i j)).add
      (((((hn 3).mul hr).mul hw).mul (hv i)).mul (hv j)))
  refine ⟨hR,?_,he⟩
  exact ((W 0).sub (Rated.sum fun i => Rated.sum fun j => (hR i j).mul (hp.connect i j))).sub
    (hr.mul ((Rated.sum fun i => Rated.sum fun j => (hg i j).mul (hp.tensor i j)).add hp.press))

end Higher

end JSPPenrose.AMOuter.Curvature
