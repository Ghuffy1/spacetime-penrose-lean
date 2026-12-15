import JSPPenrose.BrayHalfDecay
import JSPPenrose.AffineScalarDifferential
import JSPPenrose.ConformalScalarCurvature

/-! Record the accumulated subharmonic source of a conformal step.
The physical factor is one minus this source. -/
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

local instance BrayHalfSourceMeas : MeasurableSpace M := borel M
local instance BrayHalfSourceBorel : BorelSpace M := ⟨rfl⟩
open scoped Matrix.Norms.Elementwise

open Function TopologicalSpace
namespace Diffuse

variable {U V F θ w : M → ℝ}

open FixedProfileJet FixedProfileJet.ExhaustionData FixedProfileJet.Exterior OuterAtlas
variable {c b : SmoothCoordinateChart M} {p : M} {r R q : ℝ}


variable {g : M → ℝ} {a d : ℝ}

structure Source (D : SmoothInitialData M) (Ω : Set M) (c : SmoothCoordinateChart M)
    (q a : ℝ) (F : M → ℝ) : Prop extends Subharmonic D F where
  supported : HasCompactSupport (D.laplacian F)
  inside : tsupport F ⊆ Ω
  range : ∀ x, F x ∈ Icc (0:ℝ) (1-a)
  decay : Decays c q (1-a) F

structure Cut (D : SmoothInitialData M) (Ω : Set M) (c : SmoothCoordinateChart M)
    (q : ℝ) (f : M → ℝ) : Prop extends EndCutoff Ω f where
  subharmonic : Subharmonic D f
  supported : HasCompactSupport (D.laplacian f)
  decay : Decays c q 1 f

def factor (F : M → ℝ) (x : M) : ℝ := 1-F x
def coefficient (D : SmoothInitialData M) (f : M → ℝ) : ℝ := charge D f / (4*Real.pi)
def advance (F : M → ℝ) (d : ℝ) (f : M → ℝ) (x : M) : ℝ := F x + d*f x

theorem coefficient_identity (D : SmoothInitialData M) (f : M → ℝ) :
    4*Real.pi*coefficient D f = charge D f :=
  mul_div_cancel₀ _ (by positivity)

theorem coefficient_nonneg (h : Subharmonic D f) : 0 ≤ coefficient D f :=
  div_nonneg (integral_nonneg h.sign) (by positivity)

omit [T2Space M] in
theorem laplacian_const (D : SmoothInitialData M) (a : ℝ) : D.laplacian (fun _ => a) = 0 := by
  funext x
  simpa only [zero_mul,add_zero,Pi.zero_apply] using D.laplacian_affine
    (fun _ => 0) contMDiff_const a 0 x

theorem coefficient_zero (D : SmoothInitialData M) : coefficient D (fun _ => 0) = 0 := by
  simp [coefficient,charge,laplacian_const]

theorem Source.initial (D : SmoothInitialData M) (Ω : Set M) (c : SmoothCoordinateChart M)
    (q : ℝ) : Source D Ω c q 1 (fun _ => 0) := by
  refine ⟨⟨contMDiff_const,fun x => ?_,?_⟩,?_,?_,fun _ => ?_,?_⟩
  · rw [laplacian_const]; exact le_rfl
  · rw [laplacian_const]; exact integrable_zero _ _ _
  · rw [laplacian_const]; exact HasCompactSupport.zero
  · exact (show tsupport (fun _ : M => (0:ℝ)) = ∅ by simp).le.trans (empty_subset _)
  · simp
  rw [sub_self]
  exact decays_constant c q 0

theorem laplacian_advance (hF : Subharmonic D F) (hf : Subharmonic D f) (d : ℝ) :
    D.laplacian (advance F d f) = fun x => D.laplacian F x + d * D.laplacian f x := by
  funext x
  unfold advance
  simpa only [sub_eq_add_neg,neg_mul,neg_neg] using
    D.laplacian_sub_smul F f hF.smooth hf.smooth (-d) x

theorem coefficient_advance (hF : Subharmonic D F) (hf : Subharmonic D f) (d : ℝ) :
    coefficient D (advance F d f) = coefficient D F + d * coefficient D f := by
  unfold coefficient charge
  rw [laplacian_advance hF hf,integral_add hF.integrable (hf.integrable.const_mul d),
    integral_const_mul]
  ring

theorem Source.next (h : Source D Ω c q a F) (he : EndOfHalf Ω c)
    (hf : Cut D Ω c q f) (hd : 0 ≤ d) :
    Source D Ω c q (a-d) (advance F d f) := by
  have hl := laplacian_advance h.toSubharmonic hf.subharmonic d
  refine ⟨⟨h.smooth.add (contMDiff_const.mul hf.smooth),fun x => ?_,?_⟩,?_,?_,fun x => ?_,
    h.decay.weighted_add hf.decay he d h.smooth hf.smooth⟩
  · rw [hl]
    exact add_nonneg (h.sign x) (mul_nonneg hd (hf.subharmonic.sign x))
  · rw [hl]
    exact h.integrable.add (hf.subharmonic.integrable.const_mul d)
  · rw [hl]
    exact h.supported.add hf.supported.mul_left
  · intro x hx
    by_contra hn
    have h₁ := notMem_tsupport_iff_eventuallyEq.mp (fun ht => hn (h.inside ht))
    have h₂ := notMem_tsupport_iff_eventuallyEq.mp (fun ht => hn (hf.inside ht))
    refine (notMem_tsupport_iff_eventuallyEq.mpr ?_) hx
    filter_upwards [h₁,h₂] with y hy hy'
    simp [advance,hy,hy']
  refine ⟨add_nonneg (h.range x).1 (mul_nonneg hd (hf.bounds x).1),?_⟩
  unfold advance
  linarith only [(h.range x).2,mul_le_of_le_one_right hd (hf.bounds x).2]

theorem Source.factor_bounds (h : Source D Ω c q a F) (x : M) : factor F x ∈ Icc a 1 := by
  unfold factor
  exact ⟨by linarith only [(h.range x).2],sub_le_self _ (h.range x).1⟩

theorem Source.factor_smooth (h : Source D Ω c q a F) :
    ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ (factor F) := contMDiff_const.sub h.smooth

theorem Source.factor_positive (h : Source D Ω c q a F) (ha : 0 < a) (x : M) : 0 < factor F x :=
  ha.trans_le (h.factor_bounds x).1

def Source.physical (h : Source D Ω c q a F) (ha : 0 < a) :=
  D.conformal (factor F) h.factor_smooth (h.factor_positive ha)

theorem Source.positive (h : Source D Ω c q a F) (ha : 0 < a)
    (hR : ∀ x, 0 < D.scalarCurvature x) (x : M) :
    0 < (h.physical ha).scalarCurvature x := by
  have hl : D.laplacian (factor F) x = -D.laplacian F x := by
    unfold factor
    simpa only [sub_eq_add_neg,neg_one_mul] using D.laplacian_affine F h.smooth 1 (-1) x
  rw [physical,D.conformal_scalarCurvature,hl,mul_neg,sub_neg_eq_add]
  have hx := h.factor_positive ha x
  exact mul_pos (by positivity) (add_pos_of_pos_of_nonneg (hR x) (mul_nonneg (by positivity) (h.sign x)))
end Diffuse

end JSPPenrose.BrayHalf

