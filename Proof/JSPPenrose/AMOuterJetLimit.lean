import JSPPenrose.AMOuterCompactJet
import JSPPenrose.AMOuterCoordinates

/-! Extraction of all limiting graph and angle jets from one bounded sequence. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace JSPPenrose.AMOuter.Curvature

open Filter Set
open scoped Topology ContDiff

abbrev Arrives (L : ℕ → Plane) (h : Seq) (e : ℕ → ℝ)
    (A : V₂) (T : V₃) (y : V₁) (C U : V₂) (N w : V₁) (l b : ℝ) :=
  Tendsto (fun n => sample (L n) (h n) (e n)) atTop
    (𝓝 ((A,T),(y,C),(U,N),(w,l),b))

variable {L : ℕ → Plane} {h f : Seq} {e r : ℕ → ℝ} {x : ℕ → SpatialPoint}
    {A C U : V₂} {T : V₃} {y N w : V₁} {l b : ℝ}

theorem J₂.of_jet {a : ℝ} (hr : Reg h) (hv : Lim (fun n => h n 0) a)
    (hg : Tendsto (fun n => grad (h n) 0) atTop (𝓝 y))
    (hh : Tendsto (fun n => hess (h n) 0) atTop (𝓝 A)) : J₂ h a y A := by
  have hl := tendsto_pi_nhds.mp hg
  refine ⟨⟨hr,hv,hl⟩,fun i => ⟨hr.mono fun _ hn => hn.pdiff i,hl i,?_⟩⟩
  exact tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hh i)

theorem lim_d₁ {x : ℕ → V₁} (h : Tendsto x atTop (𝓝 y)) :
    Lim (fun n => d₁ (x n) (x n)) (d₁ y y) :=
  tendsto_finsetSum _ fun i _ => (tendsto_pi_nhds.mp h i).mul (tendsto_pi_nhds.mp h i)

theorem lim_d₂ {x : ℕ → V₂} (h : Tendsto x atTop (𝓝 A)) :
    Lim (fun n => d₂ (x n) (x n)) (d₂ A A) :=
  tendsto_finsetSum _ fun i _ => lim_d₁ (tendsto_pi_nhds.mp h i)

theorem lim_d₃ {x : ℕ → V₃} (h : Tendsto x atTop (𝓝 T)) :
    Lim (fun n => d₃ (x n) (x n)) (d₃ T T) :=
  tendsto_finsetSum _ fun i _ => lim_d₂ (tendsto_pi_nhds.mp h i)

theorem Arrives.patch (Z : Arrives L h e A T y C U N w l b)
    (H : ∀ n, Aligned (f n) (x n) (r n) (L n) (h n)) :
    Patch L h (angle h (vseq L) (aseq L)) A T y (C - sqMat A) w l U N := by
  have hr : Reg h := Eventually.of_forall fun n => (H n).reg
  have hs : J₂ h 0 0 A :=
    J₂.of_jet hr (tendsto_const_nhds.congr' (Eventually.of_forall fun n => (H n).height.symm))
      (tendsto_const_nhds.congr' (Eventually.of_forall fun n => (funext (H n).flat).symm)) Z.fst_nhds.fst_nhds
  have hu := Z.snd_nhds.snd_nhds.fst_nhds
  have hv : Tendsto (vseq L) atTop (𝓝 w) := Z.snd_nhds.snd_nhds.snd_nhds.fst_nhds.fst_nhds
  have ha : Lim (aseq L) l := Z.snd_nhds.snd_nhds.snd_nhds.fst_nhds.snd_nhds
  refine ⟨⟨hr,?_,rfl,Eventually.of_forall fun n => (H n).num_pos,
    tendsto_pi_nhds.mp hv,?_,?_,?_⟩,?_,tendsto_pi_nhds.mp hu.snd_nhds,ha,hs⟩
  · intro i
    exact ⟨hs.derivative i,fun j =>
      ⟨hr.mono fun _ hn => (hn.pdiff i).pdiff j,(hs.derivative i).pdlim j,
        tendsto_pi_nhds.mp (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp Z.fst_nhds.snd_nhds i) j)⟩⟩
  · refine ha.congr' (Eventually.of_forall fun n => ?_)
    change (L n).a = numerator (L n) (h n) 0
    simp [numerator,num,grad,d₁,(H n).flat]
  · exact tendsto_nhds_unique ((lim_d₁ hv).add (ha.pow 2))
      (tendsto_const_nhds.congr' <| Eventually.of_forall fun n => (L n).vert.symm)
  · rw [sub_add_cancel]
    exact J₂.of_jet (Eventually.of_forall fun n => (H n).log_germ)
      (tendsto_const_nhds.congr' (Eventually.of_forall fun n => (sub_self _).symm))
      Z.snd_nhds.fst_nhds.fst_nhds Z.snd_nhds.fst_nhds.snd_nhds
  · intro i
    exact tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hu.fst_nhds i)

theorem Arrives.positive (Z : Arrives L h e A T y C U N w l b)
    (H : ∀ n, intensity (L n) (h n) = 1) :
    0 < d₂ A A + d₁ y y + d₂ (C - sqMat A) (C - sqMat A) + d₃ T T := by
  have he : (d₂ A A + d₁ y y)^2 + d₃ T T + d₂ C C = 1 := by
    have hz := ((((lim_d₂ Z.fst_nhds.fst_nhds).add (lim_d₁ Z.snd_nhds.fst_nhds.fst_nhds)).pow 2).add
      (lim_d₃ Z.fst_nhds.snd_nhds)).add (lim_d₂ Z.snd_nhds.fst_nhds.snd_nhds)
    exact tendsto_nhds_unique hz (tendsto_const_nhds.congr' (Eventually.of_forall fun n => (H n).symm))
  by_contra! hle
  have ha := d₂_nonneg A
  have hq := d₁_nonneg y
  have hc := d₂_nonneg (C - sqMat A)
  have ht := d₃_nonneg T
  have hz : d₂ A A = 0 := by linarith
  have h0 : A = 0 := by
    exact funext fun i => zero_of_sq
      ((Finset.sum_eq_zero_iff_of_nonneg (fun j _ => d₁_nonneg (A j))).mp hz i (Finset.mem_univ i))
  have hs : sqMat A = 0 := by ext; simp [h0,sqMat,d₁]
  have hy : d₁ y y = 0 := by linarith
  rw [hs,sub_zero] at hle
  rw [hz,hy] at he
  linarith

end JSPPenrose.AMOuter.Curvature
