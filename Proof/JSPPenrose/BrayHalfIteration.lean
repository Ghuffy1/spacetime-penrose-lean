import JSPPenrose.BrayHalfMotion

/-! Iterating one-step capacitary choices at the successive physical metrics. -/
noncomputable section
namespace JSPPenrose.BrayHalf
open MeasureTheory Filter Set Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold
open scoped ContDiff Manifold

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  {D : SmoothInitialData M} {Ω : Set M} {f : M → ℝ}

local instance BrayHalfIterationMeas : MeasurableSpace M := borel M
local instance BrayHalfIterationBorel : BorelSpace M := ⟨rfl⟩
open scoped Matrix.Norms.Elementwise

open Function TopologicalSpace
namespace Diffuse

variable {U V F θ w : M → ℝ}

open FixedProfileJet FixedProfileJet.ExhaustionData FixedProfileJet.Exterior OuterAtlas
variable {c b : SmoothCoordinateChart M} {p : M} {r R q : ℝ}


variable {a E δ : ℝ} {n : ℕ} {S : ClosedSurface M} {J : SheetReflection D}

theorem sequence (he : EndOfHalf Ω c) (ha : a ∈ Ioo (0:ℝ) 1) (hn : 0 < n)
    (hm : ∀ t : ℝ, ∀ ht : 0 < t, ∀ F, ∀ h : Source D Ω c q t F, ∃ f, Motion h ht E δ f)
    (pos : ∀ i ≤ n, 0 < scaleAt a n i) :
    ∃ F v : ℕ → M → ℝ, F 0 = (fun _ => 0) ∧
      (∀ i, F (i+1) = advance (F i) (mesh a n) (v i)) ∧
      ∀ i, ∀ hi : i ≤ n, ∃ h : Source D Ω c q (scaleAt a n i) (F i),
        Motion h (pos i hi) E δ (v i) := by
  classical
  have hpick (i : ℕ) (F : M → ℝ) : ∃ f, ∀ hi : i ≤ n,
      ∀ h : Source D Ω c q (scaleAt a n i) F, Motion h (pos i hi) E δ f := by
    by_cases hi : i ≤ n
    · by_cases h : Source D Ω c q (scaleAt a n i) F
      · obtain ⟨f,hf⟩ := hm _ (pos _ hi) F h
        exact ⟨f,fun _ _ => hf⟩
      exact ⟨0,fun _ ht => (h ht).elim⟩
    exact ⟨0,fun hx => (hi hx).elim⟩
  choose pick hp using hpick
  let F : ℕ → M → ℝ := Nat.rec (fun _ => 0) fun i F => advance F (mesh a n) (pick i F)
  let v := fun i => pick i (F i)
  have hs (i) : F (i+1) = advance (F i) (mesh a n) (v i) := rfl
  have hF : ∀ i ≤ n, Source D Ω c q (scaleAt a n i) (F i) := by
    intro i hi
    induction i with
    | zero =>
      rw [scaleAt_zero]
      exact Source.initial D Ω c q
    | succ i ih =>
      have hi' := Nat.le_of_succ_le hi
      rw [hs,scaleAt_succ]
      exact (ih hi').next he (hp i _ hi' (ih hi')).cut (mesh_pos ha.2 hn).le
  exact ⟨F,v,rfl,hs,fun i hi => ⟨hF i hi,hp i _ hi (hF i hi)⟩⟩

theorem iterate [SigmaCompactSpace M]
    (he : EndOfHalf Ω c) (hΩ : SmoothHalf J Ω S c)
    (hi : ∀ p : M, (𝓡∂ 3).IsInteriorPoint p) (hz : ∀ p, D.secondFundamentalForm p = 0)
    (hq : 0 < q) (hg : TensorDecay 2 q (fun z => c.metricInCoordinates D z - 1))
    (ha : a ∈ Ioo (0:ℝ) 1) (hn : 0 < n)
    (hm : ∀ t : ℝ, ∀ ht : 0 < t, ∀ F, ∀ h : Source D Ω c q t F,
      ∃ f, Motion h ht E (n:ℝ)⁻¹ f) :
    ∃ B C u v, VariationalFlow D Ω c E a n B C u v := by
  have pos (i : ℕ) (hi : i ≤ n) : 0 < scaleAt a n i := ha.1.trans_le (scaleAt_mem ha.2 hn hi).1
  obtain ⟨F,v,h0,hs,h⟩ := sequence he ha hn hm pos
  have hF (i : ℕ) (hit : i ≤ n) : Source D Ω c q (scaleAt a n i) (F i) := (h i hit).choose
  have hv (i : ℕ) (hit : i ≤ n) : Motion (hF i hit) (pos i hit) E (n:ℝ)⁻¹ (v i) :=
    (h i hit).choose_spec
  let B := fun i => coefficient D (F i)
  let C := fun i => coefficient D (v i)
  have hc : DiscreteCharges E n (scaleAt a n) B C := by
    refine ⟨scaleAt_zero a n,?_,pos,fun i _ => ?_,
      fun i hit => coefficient_nonneg (hv i hit.le).cut.subharmonic,fun i hit => ?_,
      fun i hit => (hv i hit.le).comparison⟩
    · unfold B
      rw [h0,coefficient_zero]
    · rw [scaleAt_succ]
      exact sub_lt_self _ (mesh_pos ha.2 hn)
    unfold B C
    rw [hs,scaleAt_diff,coefficient_advance (hF _ hit.le).toSubharmonic (hv _ hit.le).cut.subharmonic]
  refine ⟨B,C,fun i => factor (F i),v,?_,hc,(hv n le_rfl).comparison,
    fun i _ => (coefficient_identity D (v i)).ge,
    fun i hit => Decays.limit hq (hv i hit.le).cut.decay,
    fun i hit => Decays.gradient hq (hv i hit.le).cut.decay⟩
  refine ⟨?_,fun i hit => (hF _ hit).factor_smooth.continuous,fun i hit x => ?_,
    fun i hit => (hv _ hit).cut.toEndCutoff,fun i hit => (hv _ hit).cut.subharmonic,
    fun i hit => (hv _ hit).away he hΩ hi hz hq hg,
    fun i hit => (hv _ hit.le).increment (hv _ hit) hz (scaleAt_succ a n i) (hs i),
    fun i _ x => ?_⟩
  · ext x
    simp [factor,h0]
  · have hb := (hF i hit).factor_bounds x
    exact ⟨(scaleAt_mem ha.2 hn hit).1.trans hb.1,hb.2⟩
  rw [hs]
  unfold factor advance
  ring

end Diffuse

end JSPPenrose.BrayHalf

