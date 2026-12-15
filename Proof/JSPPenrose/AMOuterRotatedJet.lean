import JSPPenrose.AMOuterViscousCoercive
import JSPPenrose.AMOuterRatedEquation
import JSPPenrose.AMOuterBernsteinTest

/-! Admissibility of the rotated equation on fixed compact graph patches. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 120000
namespace JSPPenrose.AMOuter.Curvature

open Filter Set Metric
open scoped Topology ContDiff
namespace Higher

variable {S : Scale} {x y : ℕ → SpatialPoint} {q k : ℕ}
    {F G : Seq} {D : Background} {L : Plane} {P : Perturbation}
    {u t ν : ℕ → ℝ} {T U : Set SpatialPoint}

variable {f g : Field} {p z : SpatialPoint} {r : ℝ}

def site (p : SpatialPoint) (L : Plane) (g : Field) :=
  localMap (fun _ => p) (fun _ => 1) (fun _ => L) (fun _ => g) 0

structure RotatedJet (D : Background) (L : Plane) (p : SpatialPoint) (f g : Field)
    (ν t : ℝ) (z : SpatialPoint) : Prop where
  graph : OnGraph f (fun _ => p) (fun _ => 1) (fun _ => L) (fun _ => g) 0 z
  angle : 0 < num L (grad g z)
  length : 1/2 ≤ ambientLength L (grad g z) (invAt D (site p L g z))
  coercive : Higher.coercive (frameOp L (grad g z) (invAt D (site p L g z)) ν) (1/32)
  sym : Sym (invAt D (site p L g z))
  norm : 0 < Wsq (invAt D (site p L g z)) (grad f (site p L g z))
  pde : chartPDE D f ν t (site p L g z)

abbrev liftData (D : Background) (L : Plane) (y : ℕ → SpatialPoint) (F G : Seq)
    (t : ℕ → ℝ) :=
  perturb D (fun _ => L) G y (fun _ => 1) (fun n => t n * F n (y n)) t

abbrev liftAngle (G : Seq) (L : Plane) :=
  angle G (fun _ => L.v) (fun _ => L.a)

abbrev liftOp (D : Background) (L : Plane) (y : ℕ → SpatialPoint) (F G : Seq)
    (ν t : ℕ → ℝ) :=
  principal (liftData D L y F G t) G (liftAngle G L) (fun _ => L.v) ν

theorem RotatedJet.equation {n : ℕ} (h : RotatedJet D L (y n) (F n) (G n) (ν n) (t n) z) :
    Curvature.equation (liftOp D L y F G ν t) G n z =
      force (liftData D L y F G t) G (liftAngle G L) (fun _ => L.v) ν n z := by
  have hg : OnGraph (F n) y (fun _ => 1) (fun _ => L) G n z :=
    ⟨one_ne_zero,h.graph.high,h.graph.base,h.graph.eqn⟩
  have he := hg.transformed (D:=D) (ν:=ν) (b:=t n) (u:=fun i => t i * F i (y i)) (t:=t)
    h.angle h.sym h.norm h.pde (by simp) (by simp)
  simpa only [liftOp,liftData,liftAngle,vseq,aseq] using! he

theorem RotatedJet.coefficient {n : ℕ}
    (h : RotatedJet D L (y n) (F n) (G n) (ν n) (t n) z) :
    Higher.coercive (asMat (liftOp D L y F G ν t) n z) (1/32) := by
  have he := principal_eq (n:=n) (p:=z) (x:=y) (r:=fun _ => 1) (L:=fun _ => L)
    (h:=G) D (fun n => t n * F n (y n)) t ν
  have hc := h.coercive
  simpa only [liftOp,liftData,liftAngle,vseq,aseq] using!
    (Eq.mpr (congrArg (fun A => Higher.coercive A (1/32)) he) hc)

structure GraphPatch (D : Background) (L : Plane) (y : ℕ → SpatialPoint)
    (F G : Seq) (ν t : ℕ → ℝ) (r : ℝ) (U : Set SpatialPoint) : Prop where
  compact : IsCompact U
  background : RegularBackground D U
  centres : ∀ i, ∃ C, ∀ᶠ n in atTop, |y n i| ≤ C
  pressure : ∃ C, ∀ᶠ n in atTop, |t n * F n (y n)| ≤ C
  capillary : ∃ C, ∀ᶠ n in atTop, |t n| ≤ C
  image : ∀ᶠ n in atTop, ∀ z ∈ ball 0 r, site (y n) L (G n) z ∈ U
  jets : ∀ᶠ n in atTop, ∀ z ∈ ball 0 r, RotatedJet D L (y n) (F n) (G n) (ν n) (t n) z
  angular : ∀ j : ℕ, ∃ C, ∀ᶠ n in atTop, ∀ z ∈ ball 0 r,
    |ν n / num L (grad (G n) z)^j| ≤ C

end Higher

end JSPPenrose.AMOuter.Curvature
