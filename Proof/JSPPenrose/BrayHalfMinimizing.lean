import JSPPenrose.BrayHalfLowerWall

/-! Bounded minimizing sequences with uniform barriers, local stationarity and
global Cauchy control of the gradients. -/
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

local instance BrayHalfMinimizingMeas : MeasurableSpace M := borel M
local instance BrayHalfMinimizingBorel : BorelSpace M := ⟨rfl⟩
open scoped Matrix.Norms.Elementwise

open Function TopologicalSpace
namespace Diffuse

variable {U V F θ w : M → ℝ}

open FixedProfileJet FixedProfileJet.ExhaustionData FixedProfileJet.Exterior OuterAtlas
variable {c b : SmoothCoordinateChart M} {p : M} {r R q : ℝ}

namespace Capacity
open SmoothPositivePartApproximation

variable {W K L : Set M} {g h : M → ℝ} {a t δ : ℝ}


variable {u : ℕ → M → ℝ}

structure Minimizing (D : SmoothInitialData M) (W : Set M) (u : ℕ → M → ℝ) : Prop where
  openSet : IsOpen W
  datum : ∀ i, Datum W (u i)
  bounds : ∀ i x, u i x ∈ Icc (0:ℝ) 1
  near : ∀ i, energy D (u i) < minimum D W + slack i

theorem minimizing [SigmaCompactSpace M] (D : SmoothInitialData M)
    (hi : ∀ p : M, (𝓡∂ 3).IsInteriorPoint p)
    (hv : RegularDomain Ω W F) (he : EndOfHalf Ω c)
    (hne : ∃ f, Datum W f)
    (h₀ : 0 < q) (h₁ : q < 1)
    (hg : TensorDecay 2 q (fun z => c.metricInCoordinates D z - 1)) :
    ∃ u g h, Minimizing D W u ∧ Lower D W g ∧ Upper D W h ∧
      (∀ i, ∀ x ∈ W, g x - 2 * slack i ≤ u i x ∧ u i x ≤ -h x + 2 * slack i) ∧
      ∃ B > (0:ℝ), ∃ R : ℝ, ∀ x ∈ chartOuterTail c R, x ∈ W ∧
        1 - g x = B * radial q (c.chart x) := by
  obtain ⟨h,hU⟩ := hv.upper D
  obtain ⟨g,hL,horder,hremote⟩ := hv.lower he hU h₀ h₁ hg
  have hp (i : ℕ) : ∃ f, Datum W f ∧ (∀ x, f x ∈ Icc (0:ℝ) 1) ∧
      energy D f < minimum D W + slack i ∧
      ∀ x ∈ W, g x - 2 * slack i ≤ f x ∧ f x ≤ -h x + 2 * slack i := by
    obtain ⟨f,hf,hb,h₁⟩ := bounded_near hne hv.openSet D (slack_pos i)
    obtain ⟨v,hv',hb',hl,h₂⟩ := hL.improve hv.openSet hi hf hb (slack_pos i)
    obtain ⟨w,hw,hb'',hl',hu',h₃⟩ := hU.improve hv.openSet hi hv' hb' (slack_pos i) hl horder
    exact ⟨w,hw,hb'',h₃.trans_lt (h₂.trans_lt h₁),fun x hx => ⟨hl' x hx,hu' x hx⟩⟩
  choose u hd hb hn ht using hp
  exact ⟨u,g,h,⟨hv.openSet,hd,hb,hn⟩,hL,hU,ht,hremote⟩

theorem Minimizing.bound (hu : Minimizing D W u) (i : ℕ) :
    energy D (u i) - minimum D W ≤ slack i := by
  linarith only [hu.near i]

theorem Minimizing.limit (hu : Minimizing D W u) :
    Tendsto (fun i => energy D (u i)) atTop (𝓝 (minimum D W)) := by
  have hl : Tendsto (fun i => minimum D W + slack i) atTop (𝓝 (minimum D W)) := by
    simpa using slack_zero.const_add (minimum D W)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hl
    (fun i => minimum_le (hu.datum i) D) (fun i => (hu.near i).le)

theorem Minimizing.difference (hu : Minimizing D W u) (i j : ℕ) :
    energy D (fun x => u i x - u j x) ≤ 2 * slack i + 2 * slack j :=
  ((hu.datum i).difference (hu.datum j) hu.openSet D).trans (by
    linarith only [hu.bound i,hu.bound j])

theorem Minimizing.euler (hu : Minimizing D W u) (hw : Test W w) :
    Tendsto (fun i => ∫ x, pairing D (u i) w x ∂D.volume) atTop (𝓝 0) := by
  have he : 0 ≤ energy D w := integral_nonneg fun _ => sq_nonneg _
  have hl : Tendsto (fun i => Real.sqrt (energy D w * slack i)) atTop (𝓝 0) := by
    simpa using (slack_zero.const_mul (energy D w)).sqrt
  apply squeeze_zero_norm _ hl
  intro i
  rw [Real.norm_eq_abs,← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (((hu.datum i).euler hu.openSet hw D).trans
    (mul_le_mul_of_nonneg_left (hu.bound i) he))

theorem Minimizing.cross (hu : Minimizing D W u) (hw : Datum W w) :
    Tendsto (fun i => ∫ x, pairing D (u i) w x ∂D.volume) atTop (𝓝 (minimum D W)) := by
  let C := 2*(energy D w - minimum D W) + 2*slack 0
  have hl : Tendsto (fun i => Real.sqrt (C * slack i)) atTop (𝓝 0) := by
    simpa using (slack_zero.const_mul C).sqrt
  let e := fun i => (∫ x, pairing D (u i) w x ∂D.volume) - energy D (u i)
  have he : Tendsto e atTop (𝓝 0) := by
    apply squeeze_zero_norm _ hl
    intro i
    rw [Real.norm_eq_abs,← Real.sqrt_sq_eq_abs]
    apply Real.sqrt_le_sqrt
    let v := fun x => w x - u i x
    have hd := hu.datum i
    have hv : Test W v := hw.sub hd
    have hp : (∫ x, pairing D (u i) v x ∂D.volume) = e i := by
      have hpair := pairing_integrable hd.smooth hw.smooth (hd.finite hu.openSet D)
        (hw.finite hu.openSet D)
      have h₁ (x : M) : pairing D (u i) v x =
          pairing D (u i) w x - speed D (u i) x ^ 2 := by
        rw [← pairing_self]
        unfold pairing v
        rw [mvfderiv_fun_sub (hw.smooth.mdifferentiable (by simp) _) (hd.smooth.mdifferentiable
          (by simp) _),sub_apply]
      simp_rw [h₁]
      exact integral_sub hpair (hd.finite hu.openSet D)
    have h₂ : energy D v ≤ C := (hw.difference hd hu.openSet D).trans (by
      unfold C
      linarith only [hu.bound i,slack_anti (Nat.zero_le i)])
    rw [← hp]
    exact (hd.euler hu.openSet hv D).trans (mul_le_mul h₂ (hu.bound i)
      (sub_nonneg.mpr (minimum_le hd D)) ((show 0 ≤ energy D v from
        integral_nonneg fun _ => sq_nonneg _).trans h₂))
  simpa only [e,zero_add,sub_add_cancel] using he.add hu.limit

end Capacity
end Diffuse

end JSPPenrose.BrayHalf

