import JSPPenrose.AMOuterBackground
import JSPPenrose.AMOuterOnGraph

/-! Identification of the rescaled coefficient fields with their pointwise matrix forms. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace JSPPenrose.AMOuter.Curvature

open Filter Set
open scoped Topology ContDiff

def invAt (D : Background) (z : SpatialPoint) : V₂ := fun i j => D.inv i j z
def tensorAt (D : Background) (z : SpatialPoint) : V₂ := fun i j => D.K i j z
def gammaAt (D : Background) (z : SpatialPoint) (p : V₁) : V₂ :=
  fun i j => ∑ m, D.conn m i j z * p m

def asMat (R : Coefficients) (n : ℕ) (p : SpatialPoint) : V₂ :=
  fun i j => R i j n p

def chartPDE (D : Background) (f : Field) (ν b₀ : ℝ) (z : SpatialPoint) : Prop :=
  solves (invAt D z) (tensorAt D z) (hess f z - gammaAt D z (grad f z))
    (grad f z) ν (b₀ * f z)

variable {h : Seq} {L : ℕ → Plane} {n : ℕ} {p : SpatialPoint}
    {x : ℕ → SpatialPoint} {r : ℕ → ℝ} {f : Field}
variable (D : Background) (u t : ℕ → ℝ)

theorem length_eq :
    lengthSq (perturb D L h x r u t) h n p =
      ambientLength (L n) (grad (h n) p) (invAt D (localMap x r L h n p)) := by
  rw [ambientLength,bil_sum]
  rfl

theorem mixed_eq (i : I) :
    mixed (perturb D L h x r u t) h i n p =
      ambientMixed (L n) (grad (h n) p) (invAt D (localMap x r L h n p)) i := by
  rw [ambientMixed,bil_sum]
  rfl

theorem inverse_eq :
    asMat (inverse (perturb D L h x r u t) h) n p =
      tangentInv (L n) (grad (h n) p) (invAt D (localMap x r L h n p)) := by
  ext i j
  unfold asMat inverse
  rw [length_eq,mixed_eq,mixed_eq,tangentInv,bil_sum]
  rfl

theorem vertProj_eq (i : I) :
    vertProj (perturb D L h x r u t) h (angle h (vseq L) (aseq L)) (vseq L) i n p =
      vertTang (L n) (grad (h n) p) (invAt D (localMap x r L h n p)) i := by
  unfold vertProj
  rw [length_eq,mixed_eq]
  rfl

theorem principal_eq (ν : ℕ → ℝ) :
    asMat (principal (perturb D L h x r u t) h (angle h (vseq L) (aseq L)) (vseq L) ν) n p =
      frameOp (L n) (grad (h n) p) (invAt D (localMap x r L h n p)) (ν n) := by
  ext i j
  have hi := congrFun (congrFun (inverse_eq (L:=L) (h:=h) (x:=x) (r:=r) (n:=n) (p:=p)
    D u t) i) j
  unfold asMat at hi ⊢
  unfold principal viscous
  rw [hi,length_eq,vertProj_eq,vertProj_eq]
  rfl

theorem tensor_eq :
    asMat (perturb D L h x r u t).tensor n p =
      r n • reframe (axes (L n) (grad (h n) p)) (tensorAt D (localMap x r L h n p)) := by
  ext i j
  simp only [asMat,perturb,Pi.smul_apply,smul_eq_mul,reframe,bil_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  simp only [tensorAt,localMap,pull,axes,axis,Pi.add_apply,Pi.smul_apply,smul_eq_mul,grad,der]
  ring

theorem OnGraph.connection (G : OnGraph f x r L h n p) :
    asMat (perturb D L h x r u t).connect n p =
      (r n * num (L n) (grad (h n) p)) • reframe (axes (L n) (grad (h n) p))
        (gammaAt D (localMap x r L h n p) (grad f (localMap x r L h n p))) := by
  ext i j
  have he (m : I) : normal L h m n p =
      num (L n) (grad (h n) p) * grad f (localMap x r L h n p) m := congrFun G.slope.normal m
  simp only [asMat,perturb,Pi.smul_apply,smul_eq_mul,reframe,bil_sum,gammaAt,
    Finset.mul_sum,Finset.sum_mul,he]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ =>
    Finset.sum_congr rfl fun m _ => ?_
  simp only [localMap,pull,axes,axis,Pi.add_apply,Pi.smul_apply,smul_eq_mul,grad,der]
  ring

end JSPPenrose.AMOuter.Curvature
