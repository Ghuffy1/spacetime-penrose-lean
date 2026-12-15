import JSPPenrose.AMOuterSteepExpansion

/-! Selection of an entire regular height strip with prescribed capillary height and uniform expansion error. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 120000
namespace JSPPenrose.AMOuter.Chart
open Bundle Filter Manifold Set
open scoped ContDiff Manifold Topology RealInnerProductSpace Matrix.Norms.Elementwise

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

variable {D : SmoothInitialData M} {u : M → ℝ} {p : M} {ν m : ℝ}
    {c : SmoothCoordinateChart M} {x : SpatialPoint}

variable {s T : Set M} {L K N a ε z : ℝ}

structure Strip (D : SmoothInitialData M) (u : M → ℝ) (ν m : ℝ) (T : Set M)
    (L a ε z : ℝ) : Prop where
  close : ∀ v : ℝ, |v - z| ≤ 4 → |m * v - a| ≤ ε
  steep : Steep D u T L z
  reg : ∀ p ∈ T, |u p - z| ≤ 4 → mvfderiv (I:=𝓡∂ 3) u p ≠ 0
  viscosity : ∀ p ∈ T, ν * D.jangWeight u p ^ 3 ≤ 1
  expansion : ∀ p ∈ T, |u p - z| ≤ 4 →
    |D.levelMeanCurvature u p - D.levelTensorTrace u p - m * u p| ≤ ε

variable [T2Space M] [SigmaCompactSpace M]

private theorem viscous_control (D : SmoothInitialData M) (N : ℝ)
    (hi : s ⊆ (𝓡∂ 3).interior M) (hT : IsCompact T) (ht : T ⊆ interior s) :
    ∃ δ > (0:ℝ), ∀ (u : M → ℝ) (ν m : ℝ),
      Viscous D s N u ν m → ν ≤ m ^ 5 → m ≤ δ → ∀ p ∈ T, ν * D.jangWeight u p ^ 3 ≤ 1 := by
  obtain ⟨R,hR,hr⟩ := Gradient.interior_gradient D hT isOpen_interior ht
    (fun x hx => hi (interior_subset hx)) N
  refine ⟨min 1 (1 / R ^ 3),by positivity,?_⟩
  intro u ν m h hv hm p hp
  have hm1 := hm.trans (min_le_left _ _)
  have hm2 := (le_div_iff₀ (show 0 < R ^ 3 by positivity)).mp (hm.trans (min_le_right _ _))
  have hmw := hr u ν m h.visc.le h.cap hm1 h.reg.contMDiffOn
    (fun x hx => h.bound x (interior_subset hx)) (fun x hx => h.eqn x (interior_subset hx)) p hp
  have hpos := h.cap
  have hw := D.jangWeight_pos u p
  calc
    _ ≤ m ^ 5 * D.jangWeight u p ^ 3 := mul_le_mul_of_nonneg_right hv (by positivity)
    _ = m ^ 2 * (m * D.jangWeight u p) ^ 3 := by ring
    _ ≤ m * R ^ 3 := mul_le_mul (by nlinarith only [hm1,hpos])
      (pow_le_pow_left₀ (by positivity) hmw 3) (by positivity) hpos.le
    _ ≤ 1 := hm2

theorem steep_strip (D : SmoothInitialData M) (N : ℝ)
    (hi : s ⊆ (𝓡∂ 3).interior M) (hT : IsCompact T) (ht : T ⊆ interior s)
    (L a : ℝ) (hε : 0 < ε) :
    ∃ δ > (0:ℝ), ∀ (u : M → ℝ) (ν m : ℝ),
      Viscous D s N u ν m → ν ≤ m ^ 5 → m ≤ δ →
        ∃ z, Strip D u ν m T L a ε z := by
  obtain ⟨r,hr,K,_,_,hK⟩ := compact_moderate D N hi hT ht zero_lt_one
  obtain ⟨C,hC,hC',hb⟩ := Gradient.compact_bounds D hT
    (χ := fun _ => 0) contMDiff_const (max N K)
  let X := max 2 (max L (18 * C / ε))
  have hX : 0 < X := lt_max_of_lt_left (by norm_num)
  obtain ⟨t,ht',_,_,ℓ,hl⟩ := compact_moderate D N hi hT ht hX
  obtain ⟨d,hd,hv'⟩ := viscous_control D N hi hT ht
  refine ⟨min r (min t (min d (ε / (4 + 10 * (ℓ:ℝ))))),by positivity,?_⟩
  intro u ν m h hv hm
  simp only [le_min_iff] at hm
  obtain ⟨hr',ht'',hd',he⟩ := hm
  have hn := hv' u ν m h hv hd'
  obtain ⟨i,hi',hsteep⟩ := (hl u ν m h hv ht'').2 (a / m)
  have hpos := h.cap
  have hbig (p : M) (hp : p ∈ T) (hx : |u p - (a / m + 10 * (i:ℝ))| ≤ 4) :
      X ≤ D.jangWeight u p := (hsteep p hp hx).le
  have h2 : 2 ≤ X := le_max_left _ _
  have h3 : L ≤ X := (le_max_left _ _).trans (le_max_right _ _)
  have h4 : 18 * C / ε ≤ X := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨a / m + 10 * i, ?_, fun p hp hx => h3.trans_lt (hsteep p hp hx),
    fun p hp hx => regular_of_weight (h2.trans (hbig p hp hx)), hn, ?_⟩
  · intro v hv'
    rw [le_div_iff₀ (by positivity)] at he
    have hi'' : (i:ℝ) ≤ ℓ := by exact_mod_cast hi'
    have hm' : m * (a / m) = a := mul_div_cancel₀ _ hpos.ne'
    apply abs_le.mpr
    have hv'' := abs_le.mp hv'
    constructor <;> linarith only [he,hm',mul_le_mul_of_nonneg_left hv''.1 hpos.le,
      mul_le_mul_of_nonneg_left hv''.2 hpos.le, mul_le_mul_of_nonneg_left hi'' hpos.le,
      show 0 ≤ m * (i:ℝ) by positivity, show 0 ≤ m * (ℓ:ℝ) by positivity]
  · intro p hp hx
    have hq := hbig p hp hx
    have h₁ := (hK u ν m h hv hr').1 p hp
    have h₂ := h.bound p (interior_subset (ht hp))
    have h₃ := steep_expansion (hb p hp) (h₁.mono ((le_max_right _ _).trans hC))
      (h2.trans hq) h.visc.le (hn p hp) (h₂.trans ((le_max_left _ _).trans hC))
      (h.eqn p (interior_subset (ht hp)))
    have h₄ := (div_le_iff₀ hε).mp (h4.trans hq)
    exact (mul_le_mul_iff_right₀ (D.jangWeight_pos u p)).mp (h₃.trans h₄)

end JSPPenrose.AMOuter.Chart
