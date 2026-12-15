import JSPPenrose.BrayHalfRectangle

/-! A compactness mesh makes the discrete circulation identity applicable to local data. -/
noncomputable section
namespace JSPPenrose.BrayHalf.Rectangle

open Set Filter Metric
open scoped Topology
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false


theorem crossing {f g : Plane → ℝ}
    (h₀ : ∀ x : ℝ, f (x,0) = 1) (h₁ : ∀ x : ℝ, f (x,1) = 0)
    (h : ∀ p : Plane, ∃ U, IsOpen U ∧ p ∈ U ∧ Good f g U) : False := by
  choose V ho hv hg using h
  have hs := (isCompact_Icc (a := (0:ℝ)) (b := 1)).prod
    (isCompact_Icc (a := (0:ℝ)) (b := 1))
  obtain ⟨δ,hδ,hb⟩ := lebesgue_number_lemma_of_metric hs ho
    (fun p _ => mem_iUnion.mpr ⟨p,hv p⟩)
  obtain ⟨n,hn⟩ := exists_nat_gt (1/δ)
  have hn₀ := (by positivity : 0 < (1:ℝ)/δ).trans hn
  have hn' : 0 < n := Nat.cast_pos.mp hn₀
  have hd : 1 / (n:ℝ) < δ := (div_lt_iff₀ hn₀).mpr
    (by rw [mul_comm]; exact (div_lt_iff₀ hδ).mp hn)
  let t (i : ℕ) : ℝ := i / (n:ℝ)
  let P (i j : ℕ) := (t i,t j)
  have tz : t 0 = 0 := by simp [t]
  have tn : t n = 1 := by simp [t,hn₀.ne']
  have ht (i) (hi : i ≤ n) : t i ∈ Icc (0:ℝ) 1 :=
    ⟨by unfold t; positivity,(div_le_one hn₀).mpr (by exact_mod_cast hi)⟩
  have hd' (i : ℕ) : dist (t (i+1)) (t i) < δ := by
    rw [Real.dist_eq,show t (i+1) - t i = 1 / (n:ℝ) by unfold t; push_cast; ring,
      abs_of_pos (by positivity)]
    exact hd
  apply discrete (f := f) (g := g) P hn'
    (fun i _ => by simp only [P,tz,h₀]) (fun i _ => by simp only [P,tn,h₁])
    (fun _ _ => tz) (fun _ _ => tn)
  intro i hi j hj
  obtain ⟨p,hp⟩ := hb (P i j) ⟨ht i hi,ht j hj.le⟩
  exact ⟨V p,hg p,hp (mem_ball_self hδ),
    hp (by simp [P,mem_ball,Prod.dist_eq,hd']),
    hp (by simp [P,mem_ball,Prod.dist_eq,hd']),
    hp (by simp [P,mem_ball,Prod.dist_eq,max_lt_iff,hd'])⟩

end JSPPenrose.BrayHalf.Rectangle
