import JSPPenrose.AMOuterSqrt
import JSPPenrose.AMOuterSlopes

/-! Graph-frame expressions for the unit normal and the inverse of the induced metric. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace JSPPenrose.AMOuter.Curvature

open Filter Set
open scoped Topology ContDiff

structure Perturbation where
  tang : Coefficients
  mixed : I → Seq
  normal : Seq
  connect : Coefficients
  tensor : Coefficients
  press : Seq

structure Small (v : ℕ → V₁) (d : Seq) (P : Perturbation) : Prop where
  tang : ∀ i j, Vanish v d (P.tang i j)
  mixed : ∀ i, Vanish v d (P.mixed i)
  normal : Vanish v d P.normal
  connect : ∀ i j, Vanish v d (P.connect i j)
  tensor : ∀ i j, Vanish v d (P.tensor i j)
  press : Vanish v d P.press

def lengthSq (P : Perturbation) (h : Seq) : Seq :=
  fun n z => stretch h n z + P.normal n z

def mixed (P : Perturbation) (h : Seq) (i : I) : Seq :=
  fun n z => P.mixed i n z - der h i n z

def inverse (P : Perturbation) (h : Seq) : Coefficients :=
  fun i j n z => eye i j + P.tang i j n z -
    (lengthSq P h n z)⁻¹ * (mixed P h i n z * mixed P h j n z)

def vertProj (P : Perturbation) (h d : Seq) (v : ℕ → V₁) (i : I) : Seq :=
  fun n z => v n i - d n z * ((lengthSq P h n z)⁻¹ * mixed P h i n z)

variable {R : Coefficients} {h d : Seq} {v : ℕ → V₁} {a : ℕ → ℝ}
    {A B : V₂} {T : V₃} {y w : V₁} {l : ℝ}
variable {P : Perturbation}

theorem Small.length_jet (p : Small v d P) (S : Slopes h d v a A T y B w l) :
    J₂ (lengthSq P h) 1 0 (sqMat A + sqMat A) :=
  (S.stretch.add p.normal.jet).rewrite (by simp) (by simp) (by simp)

theorem Small.length_move (p : Small v d P) (S : Slopes h d v a A T y B w l) :
    ∃ z, JW v d (lengthSq P h) 1 0 0 z := by
  obtain ⟨z,hz⟩ := S.move_stretch
  exact ⟨_,(hz.add p.normal.transported).rewrite (by simp) (by simp) (by simp) rfl⟩

theorem Small.length (p : Small v d P) (S : Slopes h d v a A T y B w l) :
    Controlled v d (lengthSq P h) := by
  obtain ⟨z,hz⟩ := p.length_move S
  exact controlled (p.length_jet S) hz.move

theorem Small.sqrt (p : Small v d P) (S : Slopes h d v a A T y B w l) :
    Controlled v d (fun n z => Real.sqrt (lengthSq P h n z)) := by
  obtain ⟨z,hz⟩ := p.length_move S
  exact sqrt_control (p.length_jet S) hz

theorem Small.ij (p : Small v d P) (S : Slopes h d v a A T y B w l) (i j : I) :
    J₂ (inverse P h i j) (eye i j) 0 (correction A i j) := by
  have hm (i : I) := (p.mixed i).jet.sub (S.slope i)
  have ht := ((p.length_jet S).inv one_ne_zero).mul ((hm i).mul (hm j))
  refine (((J₂.fixed (eye i j)).add (p.tang i j).jet).sub ht).rewrite (by simp) (by simp) ?_
  ext; simp [ot,correction]

theorem Small.ij_move (p : Small v d P) (S : Slopes h d v a A T y B w l) (i j : I) :
    JW v d (inverse P h i j) (eye i j) 0 0 (0 - (y i • A j + y j • A i)) := by
  obtain ⟨z,hz⟩ := p.length_move S
  have hm (i : I) := (p.mixed i).transported.sub (S.trans i)
  have ht := hz.inv_one.mul ((hm i).mul (hm j))
  refine (((JW.fixed (eye i j)).add (p.tang i j).transported).sub ht).rewrite
    (by simp) (by simp) (by simp) ?_
  ext; simp

theorem Small.inverse (p : Small v d P) (S : Slopes h d v a A T y B w l) (i j : I) :
    Controlled v d (Curvature.inverse P h i j) :=
  controlled (p.ij S i j) (p.ij_move S i j).move

theorem Small.vertical (p : Small v d P) (S : Slopes h d v a A T y B w l) (i : I) :
    Controlled v d (vertProj P h d v i) := by
  obtain ⟨z,hz⟩ := p.length_move S
  have hi := controlled ((p.length_jet S).inv one_ne_zero) hz.inv_one.move
  exact (Controlled.const (S.vl i)).sub
    (S.ctr.mul (hi.mul ((p.mixed i).ctr.sub (S.control i))))

end JSPPenrose.AMOuter.Curvature
