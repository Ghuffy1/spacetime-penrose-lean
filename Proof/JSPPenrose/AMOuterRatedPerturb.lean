import JSPPenrose.AMOuterRatedSingular
import JSPPenrose.AMOuterPDE

/-! Uniformly rated coefficients for the pulled back ambient tensors. -/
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

structure RegularBackground (D : Background) (U : Set SpatialPoint) : Prop where
  inv : ∀ i j, ∀ z ∈ U, Germ (D.inv i j) z
  conn : ∀ i j k, ∀ z ∈ U, Germ (D.conn i j k) z
  K : ∀ i j, ∀ z ∈ U, Germ (D.K i j) z

structure RatedPerturb (S : Scale) (x : ℕ → SpatialPoint) (q k : ℕ)
    (P : Perturbation) : Prop where
  tang : ∀ i j, Rated S x q k (P.tang i j)
  mixed : ∀ i, Rated S x q k (P.mixed i)
  normal : Rated S x q k P.normal
  connect : ∀ i j, Rated S x q k (P.connect i j)
  tensor : ∀ i j, Rated S x q k (P.tensor i j)
  press : Rated S x q k P.press

theorem Rated.line (hT : IsCompact T) (hx : ∀ᶠ n in atTop, x n ∈ T) (v : V₁) :
    Rated S x q k (fun _ => Curvature.line v) :=
  Rated.sum fun i => (Rated.fixed S x q k (v i)).mul (Rated.coordinate i hT hx)

theorem Rated.position (h : Rated S x q k F)
    (hT : IsCompact T) (hx : ∀ᶠ n in atTop, x n ∈ T)
    (hy : ∀ i, Weight S 0 (fun n => y n i)) (L : Plane) (i : I) :
    Rated S x q k (Curvature.position y (fun _ => 1) (fun _ => L) F i) :=
  (Rated.const (hy i)).add ((Rated.fixed S x q k 1).mul
    ((Rated.line hT hx (fun j => L.U j i)).add ((Rated.fixed _ _ _ _ (L.n i)).mul h)))

theorem Rated.perturb (h : Rated S x (q+2) (k+1) F)
    (hT : IsCompact T) (hx : ∀ᶠ n in atTop, x n ∈ T)
    (hy : ∀ i, Weight S 0 (fun n => y n i))
    (hU : IsCompact U) (hD : RegularBackground D U)
    (hm : ∀ᶠ n in atTop, localMap y (fun _ => 1) (fun _ => L) F n (x n) ∈ U)
    (hu : Weight S 0 u) (ht : Weight S 0 t) :
    RatedPerturb S x (q+1) k (Curvature.perturb D (fun _ => L) F y (fun _ => 1) u t) := by
  let X := Curvature.position y (fun _ => 1) (fun _ => L) F
  have hz := h.restrict (Nat.le_succ (q+1)) (Nat.le_succ k)
  have he : ∀ i, Rated S x (q+1) k (X i) := hz.position hT hx hy L
  have hg (i j : I) : Rated S x (q+1) k (pull X (diff D i j)) :=
    Rated.compose he hU (fun z hz => (hD.inv i j z hz).sub (germ_const _ _)) hm
  have hd (i : I) := h.pdiff i
  have hn (m : I) : Rated S x (q+1) k (normal (fun _ => L) F m) :=
    (Rated.fixed S x (q+1) k (L.n m)).sub (Rated.sum fun i =>
      (hd i).mul (Rated.fixed _ _ _ _ (L.U i m)))
  have ha (i m : I) : Rated S x (q+1) k (axis (fun _ => L) F i m) :=
    (Rated.fixed S x (q+1) k (L.U i m)).add ((hd i).mul (Rated.fixed _ _ _ _ (L.n m)))
  have hL (i m : I) := Rated.fixed S x (q+1) k (L.U i m)
  have hs := Rated.fixed S x (q+1) k 1
  refine ⟨fun i j => ?_,fun i => ?_,?_,fun i j => ?_,fun i j => ?_,?_⟩
  · exact Rated.sum fun m => Rated.sum fun l => ((hg m l).mul (hL i m)).mul (hL j l)
  · exact Rated.sum fun m => Rated.sum fun l => ((hg m l).mul (hL i m)).mul (hn l)
  · exact Rated.sum fun m => Rated.sum fun l => ((hg m l).mul (hn m)).mul (hn l)
  · exact Rated.sum fun m => Rated.sum fun l => Rated.sum fun a =>
      (((hs.mul (Rated.compose he hU (hD.conn a m l) hm)).mul (ha i m)).mul (ha j l)).mul (hn a)
  · exact Rated.sum fun m => Rated.sum fun l =>
      ((hs.mul (Rated.compose he hU (hD.K m l) hm)).mul (ha i m)).mul (ha j l)
  · exact (Rated.const hu).sub ((Rated.const ht).mul
      ((Rated.line hT hx L.v).add ((Rated.fixed _ _ _ _ L.a).mul hz)))

end Higher

end JSPPenrose.AMOuter.Curvature
