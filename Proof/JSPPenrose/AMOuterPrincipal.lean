import JSPPenrose.AMOuterReduced
import JSPPenrose.AMOuterViscosity

/-! The rescaled viscous graph equation in an orthonormal Euclidean frame. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace JSPPenrose.AMOuter.Curvature

open Filter Set
open scoped Topology ContDiff

def viscous (P : Perturbation) (h d : Seq) (v : ℕ → V₁) (ν : ℕ → ℝ) : Coefficients :=
  fun i j n z =>
    singular ν d 1 n z * Real.sqrt (lengthSq P h n z) * inverse P h i j n z +
    singular ν d 3 n z * Real.sqrt (lengthSq P h n z) * lengthSq P h n z *
      vertProj P h d v i n z * vertProj P h d v j n z

def principal (P : Perturbation) (h d : Seq) (v : ℕ → V₁) (ν : ℕ → ℝ) : Coefficients :=
  fun i j n z => inverse P h i j n z + viscous P h d v ν i j n z

def force (P : Perturbation) (h d : Seq) (v : ℕ → V₁) (ν : ℕ → ℝ) : Seq :=
  fun n z => 0 - (∑ i, ∑ j, principal P h d v ν i j n z * P.connect i j n z) -
    Real.sqrt (lengthSq P h n z) *
      ((∑ i, ∑ j, inverse P h i j n z * P.tensor i j n z) + P.press n z)

variable {R : Coefficients} {h d : Seq} {v : ℕ → V₁} {a : ℕ → ℝ}
    {A B : V₂} {T : V₃} {y w : V₁} {l : ℝ}
variable {P : Perturbation} {ν : ℕ → ℝ}

abbrev Fades (ν : ℕ → ℝ) (d : Seq) := Lim (fun n => ν n / (d n 0)^4) 0

theorem Slopes.fade (S : Slopes h d v a A T y B w l) (hn : Fades ν d) (k : ℕ) (hk : k ≤ 4) :
    Lim (fun n => ν n / (d n 0)^k) 0 := by
  have he := hn.mul (S.dl.pow (4-k))
  rw [zero_mul] at he
  refine he.congr' ?_
  filter_upwards [S.pos] with n hp
  have hz : d n 0 ^ 4 = d n 0 ^ k * d n 0 ^ (4-k) :=
    by rw [← pow_add,Nat.add_sub_of_le hk]
  rw [hz]
  field_simp

theorem Small.viscous (p : Small v d P) (S : Slopes h d v a A T y B w l) (hn : Fades ν d) (i j : I) :
    Vanish v d (Curvature.viscous P h d v ν i j) := by
  have he := S.vanish_power (S.fade hn 1 (by decide)) (S.fade hn 2 (by decide))
  have hf := S.vanish_power (S.fade hn 3 (by decide)) (S.fade hn 4 (by decide))
  exact ((he.mul (p.sqrt S)).mul (p.inverse S i j)).add
    ((((hf.mul (p.sqrt S)).mul (p.length S)).mul (p.vertical S i)).mul (p.vertical S j))

theorem Small.operator (p : Small v d P) (S : Slopes h d v a A T y B w l) (hn : Fades ν d) (i j : I) :
    J₂ (principal P h d v ν i j) (eye i j) 0 (correction A i j) :=
  ((p.ij S i j).add (p.viscous S hn i j).jet).rewrite (by simp) (by simp) (by simp)

theorem Small.operator_move (p : Small v d P) (S : Slopes h d v a A T y B w l) (hn : Fades ν d) (i j : I) :
    J₁ (trans v d (principal P h d v ν i j)) 0 (0 - (y i • A j + y j • A i)) :=
  ((p.ij_move S i j).add (p.viscous S hn i j).transported).move.rewrite (by simp) (by simp)

theorem Small.rhs (p : Small v d P) (S : Slopes h d v a A T y B w l) (hn : Fades ν d) :
    Vanish v d (force P h d v ν) := by
  have ho (i j : I) := controlled (p.operator S hn i j) (p.operator_move S hn i j)
  have he := Vanish.sum fun i => Vanish.sum fun j => (p.connect i j).pre (ho i j)
  have hf := Vanish.sum fun i => Vanish.sum fun j => (p.tensor i j).pre (p.inverse S i j)
  have hz : Vanish v d (fun _ _ => 0) := Vanish.const tendsto_const_nhds
  exact (hz.sub he).sub ((hf.add p.press).pre (p.sqrt S))

theorem Small.gauge (p : Small v d P) (S : Slopes h d v a A T y B w l) (hn : Fades ν d)
    (he : ∀ᶠ n in atTop, equation (principal P h d v ν) h n =ᶠ[𝓝 0] force P h d v ν n) :
    Gauge (principal P h d v ν) h d v a A T y B w l := by
  have heq := (p.rhs S hn).congr (he.mono fun _ hz => hz.symm)
  exact ⟨⟨S.smooth,S.slope,p.operator S hn,heq.jet⟩,S.ae,S.pos,S.vl,S.dl,S.unit,
    S.jet,p.operator_move S hn,heq.move⟩

end JSPPenrose.AMOuter.Curvature
