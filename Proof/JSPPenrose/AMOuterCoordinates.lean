import JSPPenrose.AMOuterPlane
import JSPPenrose.AMOuterSlopes

/-! Dilation and rigid-motion identities for the coordinates of a graph. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace JSPPenrose.AMOuter.Curvature

open Filter Set
open scoped Topology ContDiff

variable {h d : Seq} {L : ℕ → Plane} {n : ℕ} {p : SpatialPoint}
    {x : ℕ → SpatialPoint} {r : ℕ → ℝ}

theorem trans_position (hs : Germ (h n) p) (ha : d = angle h (vseq L) (aseq L))
    (hd : d n p ≠ 0) (k : I) :
    trans (vseq L) d (position x r L h k) n p = r n * (L n).n k := by
  apply (div_eq_iff hd).mpr
  have he (i : I) : (vseq L n) i * der (position x r L h k) i n p =
      r n * ((L n).v i * (L n).U i k) +
        r n * ((L n).v i * der h i n p) * (L n).n k := by
    rw [pd_position x r hs]
    unfold axis vseq
    ring
  simp only [he,Finset.sum_add_distrib,← Finset.sum_mul,← Finset.mul_sum,(L n).mix]
  rw [ha,angle]
  unfold vseq aseq
  ring

theorem trans_time (hs : Germ (h n) p) (ha : d = angle h (vseq L) (aseq L))
    (hd : d n p ≠ 0) :
    trans (vseq L) d (time L h) n p = (L n).a - 1 / d n p := by
  apply (div_eq_iff hd).mpr
  rw [sub_mul,div_mul_cancel₀ _ hd]
  have he (i : I) : (vseq L n) i * der (time L h) i n p =
      (L n).v i * (L n).v i + (L n).a * ((L n).v i * der h i n p) := by
    rw [pd_time hs]; unfold vseq; ring
  simp only [he,Finset.sum_add_distrib,← Finset.mul_sum]
  rw [ha,angle]
  unfold vseq aseq
  have ht := (L n).vert
  unfold d₁ at ht
  linarith

theorem line_jet {u : ℕ → V₁} {w : V₁} (hu : ∀ i, Lim (fun n => u n i) (w i)) :
    J₂ (fun n => line (u n)) 0 w 0 := by
  refine ⟨⟨Eventually.of_forall fun _ => line_germ _ _,?_,fun i => ?_⟩,fun i => ?_⟩
  · simp [Lim,line]
  · simp only [pd_line]; exact hu i
  · exact (J₁.const (hu i)).congr <| Eventually.of_forall fun n =>
      Eventually.of_forall fun z => (pd_line _ _ _).symm

structure Patch (L : ℕ → Plane) (h d : Seq) (A : V₂) (T : V₃) (y : V₁)
    (B : V₂) (w : V₁) (l : ℝ) (U : V₂) (N : V₁) : Prop
    extends Slopes h d (vseq L) (aseq L) A T y B w l where
  lu : ∀ i k, Lim (fun n => (L n).U i k) (U i k)
  ln : ∀ k, Lim (fun n => (L n).n k) (N k)
  la : Lim (aseq L) l
  chart : J₂ h 0 0 A

variable {A B U : V₂} {T : V₃} {w y N : V₁} {l : ℝ}

theorem Patch.time (S : Patch L h d A T y B w l U N) :
    J₂ (Curvature.time L h) 0 w (l • A) := by
  have he := (line_jet S.vl).add ((J₂.const S.la).mul S.chart)
  refine he.rewrite (by simp) (by simp) ?_
  ext; simp [ot]

theorem Patch.offset (S : Patch L h d A T y B w l U N) (k : I) :
    J₂ (Curvature.offset L h k) 0 (fun i => U i k) (N k • A) := by
  have he := (line_jet (u:=fun n i => (L n).U i k) (w:=fun i => U i k)
    (fun i => S.lu i k)).add ((J₂.const (S.ln k)).mul S.chart)
  refine he.rewrite (by simp) (by simp) ?_
  ext; simp [ot]

theorem Patch.axis (S : Patch L h d A T y B w l U N) (i k : I) :
    Controlled (vseq L) d (Curvature.axis L h i k) :=
  (Controlled.const (S.lu i k)).add ((S.control i).mul (Controlled.const (S.ln k)))

theorem Patch.normal (S : Patch L h d A T y B w l U N) (k : I) :
    Controlled (vseq L) d (Curvature.normal L h k) :=
  (Controlled.const (S.ln k)).sub
    (Controlled.sum fun i => (S.control i).mul (Controlled.const (S.lu i k)))

end JSPPenrose.AMOuter.Curvature
