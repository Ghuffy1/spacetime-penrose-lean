import JSPPenrose.AMOuterPinFields
import JSPPenrose.AMOuterRatedPerturb

/-! All-order control on vanishing coefficients and the moving elliptic equation. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace JSPPenrose.AMOuter.Curvature

open Filter Set Metric Higher
open scoped Topology ContDiff
namespace Pinning

variable {S : Scale} {x y : ℕ → SpatialPoint} {q k : ℕ} {F G : Seq}
    {D : Background} {L : Plane} {u t : ℕ → ℝ} {T U : Set SpatialPoint}
    {Ξ : Family}

theorem NullField.compose {X : I → Seq}
    (hX : ∀ i, Rated S x (q+1) k (X i)) (hf : NullField U F)
    (h : ∀ᶠ n in atTop, atPoint X n (x n) ∈ U) :
    Rated S x (q+1) k (fun n z => F n (atPoint X n z)) := by
  induction k generalizing F with
  | zero =>
    refine Rated.zero ?_ (bounded _ (K:=1) ?_)
    · filter_upwards [h,eventually_all.mpr (fun i => (hX i).reg)]
        with n hn hx using atPoint_germ hx (hf.reg n _ hn)
    · filter_upwards [h,hf.bound [] 1 zero_lt_one] with n hn hb using hb _ hn
  | succ k ih =>
    have hX' := fun i => (hX i).restrict le_rfl (Nat.le_succ k)
    have hh := ih hX' hf
    refine Rated.build hh.reg hh.value ?_
    intro i
    have hm (j : I) := (ih hX' (hf.pdiff j)).restrict (Nat.le_succ q) le_rfl
    refine (Rated.sum (fun j => (hm j).mul ((hX j).pdiff i))).congr ?_
    filter_upwards [h,eventually_all.mpr (fun j => (hX j).reg)] with n hn hx
    have hc := (atPoint_smooth hx).continuousAt
    filter_upwards [eventually_all.mpr (fun j => (hx j).near),hc.eventually (hf.reg n _ hn).near]
      with z hz hfz using (pd_atPoint hz hfz i).symm

theorem rated_moving (h : Rated S x (q+2) (k+1) F)
    (hT : IsCompact T) (hx : ∀ᶠ n in atTop, x n ∈ T)
    (hy : ∀ i, Weight S 0 (fun n => y n i))
    (hU : IsCompact U) (hD : RegularBackground D U) (hΞ : Null U Ξ)
    (hm : ∀ᶠ n in atTop, localMap y (fun _ => 1) (fun _ => L) F n (x n) ∈ U)
    (hu : Weight S 0 u) (ht : Weight S 0 t) :
    RatedPerturb S x (q+1) k (moving D Ξ (fun _ => L) F y (fun _ => 1) u t) := by
  have hp := h.perturb hT hx hy hU hD hm hu ht
  let X := Curvature.position y (fun _ => 1) (fun _ => L) F
  have hz := h.restrict (Nat.le_succ (q+1)) (Nat.le_succ k)
  have he : ∀ i, Rated S x (q+1) k (X i) := hz.position hT hx hy L
  have ha (i m : I) : Rated S x (q+1) k (axis (fun _ => L) F i m) :=
    (Rated.fixed S x (q+1) k (L.U i m)).add ((h.pdiff i).mul (Rated.fixed _ _ _ _ (L.n m)))
  have hs := Rated.fixed S x (q+1) k 1
  exact ⟨hp.tang,hp.mixed,hp.normal,hp.connect,
    fun i j => Rated.sum fun m => Rated.sum fun l =>
      ((hs.mul (NullField.compose he (hΞ m l) hm)).mul (ha i m)).mul (ha j l),hp.press⟩

end Pinning

end JSPPenrose.AMOuter.Curvature
