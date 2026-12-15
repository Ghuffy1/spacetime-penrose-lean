import JSPPenrose.BrayHalfSearchObstruction
import JSPPenrose.WindowTraceShift
import JSPPenrose.ConstantTraceCompactDEC

/-! Scale a fixed pure-trace field down to strict DEC, retaining opposite signs at the two walls. -/
noncomputable section
namespace JSPPenrose.BrayHalf.Surf

open Bundle FiberBundle Filter Manifold Module Set
open scoped Topology ContDiff Manifold RealInnerProductSpace
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [TopologicalSpace S] [ChartedSpace SurfacePoint S]
  [IsManifold (𝓡 2) ∞ S]

open FixedProfileJet FixedProfileJet.ExhaustionData TopologicalSpace
variable {D : SmoothInitialData M} {B : ConnectedComponents (BoundaryPoint M) → HorizonSign}
    {σ : HorizonSign} {k μ : ℝ} {H : Set M} {Y : EmbeddedSurface M S}
    {N : Y.UnitNormalField (D.traceShift σ k)} {θ : M → M → ℝ} {γ : Rectangle.Plane → M}

variable {u f : M → ℝ} {p : M} {A C W K L : Set M} {t δ ε : ℝ}
open SmoothInitialData

theorem small_tensor [CompactSpace M] (D : SmoothInitialData M)
    (hp : ∀ p, 0 < D.scalarCurvature p) :
    ∃ ε > (0:ℝ), ∀ p, Real.sqrt ((D.affineSecondFundamental ε 0).intrinsicMomentumNormSq p) <
      (D.affineSecondFundamental ε 0).intrinsicEnergyDensity p := by
  let U : Set (ℝ × M) := {z |
    Real.sqrt (z.1^2 * D.intrinsicMomentumNormSq z.2) <
    (D.scalarCurvature z.2 + z.1^2 * ((D.intrinsicTrace D.secondFundamentalForm z.2)^2 -
      D.intrinsicTensorNormSq D.secondFundamentalForm z.2))/2}
  have hc : Continuous (D.intrinsicTrace D.secondFundamentalForm) :=
    (show ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ _ from fun x => D.intrinsicTrace_smoothAt
      (D.tensor_smooth x)).continuous
  have hn : Continuous (D.intrinsicTensorNormSq D.secondFundamentalForm) :=
    (show ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ _ from fun x => D.intrinsicTensorNormSq_smoothAt
      (D.tensor_smooth x)).continuous
  have hR := D.scalarCurvature_smooth.continuous
  have hj := D.intrinsicMomentumNormSq_smooth.continuous
  have ho : IsOpen U := by
    unfold U
    apply isOpen_lt <;> fun_prop
  have hsub : ({0} : Set ℝ) ×ˢ (univ : Set M) ⊆ U := by
    rintro ⟨a,x⟩ ⟨ha,_⟩
    obtain rfl : a = 0 := ha
    simpa [U] using hp x
  obtain ⟨V,W,hV,_,hv,hw,hs⟩ := generalized_tube_lemma isCompact_singleton isCompact_univ ho hsub
  obtain ⟨ε,hε,hv'⟩ := ((show ∀ᶠ ε in 𝓝[>] (0:ℝ), 0 < ε from self_mem_nhdsWithin).and
    ((hV.eventually_mem (hv (mem_singleton 0))).filter_mono nhdsWithin_le_nhds :
      ∀ᶠ ε in 𝓝[>] (0:ℝ), ε ∈ V)).exists
  refine ⟨ε,hε,fun x => ?_⟩
  rw [D.affineSecondFundamental_momentumNormSq,D.affineSecondFundamental_energy]
  simpa [U] using hs (show (ε,x) ∈ V ×ˢ W from ⟨hv',hw (mem_univ x)⟩)

def trace_data (D : SmoothInitialData M) (hu : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ u) :=
  SmoothWindow.shifted (D.affineSecondFundamental 0 0) .future hu

theorem trace_level (D : SmoothInitialData M) (hu : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ u)
    (ε : ℝ) (hv : mvfderiv (I := 𝓡∂ 3) f p ≠ 0) :
    ((trace_data D hu).affineSecondFundamental ε 0).levelTensorTrace f p = -(ε * u p) := by
  have h := SmoothWindow.shifted_trace (D.affineSecondFundamental 0 0) .future hu hv
  rw [levelTensorTrace,affineSecondFundamental_trace,affineSecondFundamental_apply]
  unfold levelTensorTrace at h
  rw [affineSecondFundamental_trace,affineSecondFundamental_apply] at h
  unfold trace_data
  simp only [zero_mul,mul_zero,add_zero,sub_zero,zero_sub] at h ⊢
  rw [← mul_sub,← mul_neg]
  exact congrArg (ε * ·) h

end JSPPenrose.BrayHalf.Surf
