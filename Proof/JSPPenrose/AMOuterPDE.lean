import JSPPenrose.AMOuterSecondGraph
import JSPPenrose.AMOuterAmbientEq

/-! The regularised viscous Jang equation after rotating and dilating graph coordinates. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace JSPPenrose.AMOuter.Curvature

open Filter Set
open scoped Topology ContDiff

variable {h : Seq} {L : ℕ → Plane} {n : ℕ} {p : SpatialPoint}
    {x : ℕ → SpatialPoint} {r : ℕ → ℝ} {f : Field}
variable {D : Background} {ν u t : ℕ → ℝ} {b : ℝ}

theorem OnGraph.transformed (G : OnGraph f x r L h n p)
    (hd : 0 < num (L n) (grad (h n) p)) (hs : Sym (invAt D (localMap x r L h n p)))
    (hw : 0 < Wsq (invAt D (localMap x r L h n p)) (grad f (localMap x r L h n p)))
    (he : chartPDE D f (ν n) b (localMap x r L h n p))
    (hu : u n = r n * b * f (x n)) (ht : t n = r n ^ 2 * b) :
    let P := perturb D L h x r u t
    let d := angle h (vseq L) (aseq L)
    equation (principal P h d (vseq L) ν) h n p = force P h d (vseq L) ν n p := by
  let P := perturb D L h x r u t
  let d := angle h (vseq L) (aseq L)
  let R := asMat (principal P h d (vseq L) ν) n p
  have hcap : P.press n p = r n * (b * f (localMap x r L h n p)) := by
    change u n - t n * time L h n p = _
    rw [hu,ht,G.eqn.self_of_nhds]
    ring
  have hsum : hess (h n) p + asMat P.connect n p =
      (-r n * num (L n) (grad (h n) p)) • reframe (axes (L n) (grad (h n) p))
        (hess f (localMap x r L h n p) -
          gammaAt D (localMap x r L h n p) (grad f (localMap x r L h n p))) := by
    unfold P
    rw [G.connection,G.hessian,reframe_sub,smul_sub,neg_mul,neg_smul,neg_smul,sub_neg_eq_add]
  change d₂ R (hess (h n) p) = 0 - d₂ R (asMat P.connect n p) - Real.sqrt (lengthSq P h n p) *
    (d₂ (asMat (inverse P h) n p) (asMat P.tensor n p) + P.press n p)
  have heq : d₂ R (hess (h n) p + asMat P.connect n p) = 0 -
      Real.sqrt (lengthSq P h n p) * (d₂ (asMat (inverse P h) n p) (asMat P.tensor n p) +
        P.press n p) := by
    rw [hsum,hcap]
    unfold R d P
    rw [principal_eq,length_eq,inverse_eq,tensor_eq]
    exact G.slope.pde hs hw hd he (r n)
  rw [d₂_add_right] at heq
  linarith

end JSPPenrose.AMOuter.Curvature
