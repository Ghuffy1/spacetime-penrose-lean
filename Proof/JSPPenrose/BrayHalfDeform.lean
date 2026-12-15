import JSPPenrose.BrayHalfVolume

/-! Normalize the conformal scale at infinity while keeping the physical area.
The compact weak barrier enclosing the residual persists at every smooth symmetric step. -/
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

local instance BrayHalfDeformMeas : MeasurableSpace M := borel M
local instance BrayHalfDeformBorel : BorelSpace M := ⟨rfl⟩
open scoped Matrix.Norms.Elementwise

open Function TopologicalSpace
namespace Diffuse

variable {U V F θ w : M → ℝ}

open FixedProfileJet FixedProfileJet.ExhaustionData FixedProfileJet.Exterior OuterAtlas
variable {c b : SmoothCoordinateChart M} {p : M} {r R q : ℝ}


variable {J : SheetReflection D} {S : ClosedSurface M} {a : ℝ}

def conformalReflection (J : SheetReflection D)
    (hu : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ U) (hp : ∀ x, 0 < U x)
    (hs : ∀ x, U (J.map x) = U x) : SheetReflection (D.conformal U hu hp) where
  map := J.map
  twice := J.twice
  smooth := J.smooth
  metric := by
    intro x v w
    rw [D.conformal_metric_inner,D.conformal_metric_inner,hs,J.metric]
  tensor := by
    intro x v w
    rw [D.conformal_secondFundamentalForm,D.conformal_secondFundamentalForm,hs,J.tensor,mul_neg]

omit [T2Space M] in
theorem conformal_zero (hz : ∀ x, D.secondFundamentalForm x = 0)
    (hu : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ U) (hp : ∀ x, 0 < U x) (x : M) :
    (D.conformal U hu hp).secondFundamentalForm x = 0 := by
  ext v w
  rw [D.conformal_secondFundamentalForm,hz]
  exact mul_zero (U x ^ 2)

theorem cost_scale (D : SmoothInitialData M) (he : ∀ x, U x = a * V x) (f : M → ℝ) :
    cost D U f = a ^ 4 * cost D V f := by
  unfold cost
  rw [← integral_const_mul]
  simp only [he,mul_pow,mul_assoc]

theorem area_scale (D : SmoothInitialData M) (hne : ∃ f, Transition Ω f)
    (ha : 0 < a) (he : ∀ x, U x = a * V x) : area D Ω U = a ^ 4 * area D Ω V := by
  have hp : 0 < a ^ 4 := pow_pos ha _
  apply le_antisymm
  · rw [← div_le_iff₀' hp]
    apply le_area hne
    intro f hf
    rw [div_le_iff₀' hp,← cost_scale D he]
    exact area_le D U hf
  apply le_area hne
  intro f hf
  rw [cost_scale D he]
  exact mul_le_mul_of_nonneg_left (area_le D V hf) hp.le

theorem Controlled.scale_metric (hw : Controlled D Ω V w) (hne : ∃ f, Transition Ω f)
    (ha : 0 < a) (he : ∀ x, U x = a * V x) : Controlled D Ω U w := by
  obtain ⟨C,hC⟩ := hw.bound
  refine ⟨hw.cont,hw.compact,C / a ^ 4,fun f hf => ?_⟩
  rw [cost_scale D he,area_scale D hne ha he,← mul_sub,← mul_assoc,
    div_mul_cancel₀ _ (pow_ne_zero _ ha.ne')]
  exact hC f hf

theorem deformed_confinement [SigmaCompactSpace M] (h : EndOfHalf Ω c)
    (hi : ∀ x : M, (𝓡∂ 3).IsInteriorPoint x) (hz : ∀ x, D.secondFundamentalForm x = 0)
    (hΩ : SmoothHalf J Ω S c)
    (hv : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ V) (hp : ∀ x, 0 < V x)
    (hs : ∀ x, V (J.map x) = V x)
    (ha : 0 < a) (he : ∀ x, U x = a * V x)
    (hq : 0 < q) (hg : TensorDecay 2 q (fun y =>
      c.metricInCoordinates (D.conformal V hv hp) y - 1)) (s : ℝ) :
    ∃ K : Set M, IsCompact K ∧ K ⊆ closure Ω ∧ S.carrier ⊆ K ∧
      ExpansionBound (D.conformal V hv hp) s 0 K ∧
      ∀ w : M → ℝ, Continuous w → HasCompactSupport w → tsupport w ⊆ Ω \ K →
        Controlled D Ω U w := by
  have hz' := conformal_zero hz hv hp
  have hΩ' := hΩ.transport (I:=conformalReflection J hv hp hs) rfl
  have hne := transition_exists (Ω:=Ω) (by rw [hΩ.boundary]; exact S.isCompact)
  exact ⟨enclosed (D.conformal V hv hp) Ω,enclosed_compact h hΩ.isOpen hi hz' hq hg,
    enclosed_subset _ _,hΩ.boundary.ge.trans subset_union_left,
    enclosed_expansion hi hΩ' hz' s,
    fun _ hw hk hsub => (controlled_conformal D hv hp hi hw hk hsub).scale_metric hne ha he⟩
end Diffuse

end JSPPenrose.BrayHalf

