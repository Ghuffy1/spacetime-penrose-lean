import JSPPenrose.CommonPatchRetained

/-! Smooth data obtained by choosing the fields pointwise when each choice agrees locally with a smooth representative. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M} {c : SmoothCoordinateChart M}
    {f : M → ℝ} {p : M}



open Exterior RestCorrection
variable {F G Z : SmoothInitialData M} {A B : Set M}

theorem sameNear_refl (F : SmoothInitialData M) (p : M) : SameNear F F p :=
  ⟨Eventually.of_forall fun _ => rfl,Eventually.of_forall fun _ => rfl⟩

theorem sameNear_symm (h : SameNear F G p) : SameNear G F p :=
  ⟨h.metric.mono fun _ he => he.symm,h.tensor.mono fun _ he => he.symm⟩

def locallySelected (Z : SmoothInitialData M) (D : M → SmoothInitialData M)
    (h : ∀ p, ∀ᶠ z in 𝓝 p, SameNear (D z) (D p) z) : SmoothInitialData M where
  metric := {
    inner := fun p => (D p).metric.inner p
    symm := fun p => (D p).metric.symm p
    pos := fun p => (D p).metric.pos p
    isVonNBounded := fun p => (D p).metric.isVonNBounded p
    contMDiff := by
      intro p
      apply ((D p).metric.contMDiff p).congr_of_eventuallyEq
      filter_upwards [h p] with z hz
      exact congrArg (fun t => TotalSpace.mk' (SpatialPoint →L[ℝ] SpatialPoint →L[ℝ] ℝ) z t)
        hz.metric.self_of_nhds }
  secondFundamentalForm := fun p => (D p).secondFundamentalForm p
  tensor_symmetric := fun p => (D p).tensor_symmetric p
  tensor_smooth := by
    intro p
    apply ((D p).tensor_smooth p).congr_of_eventuallyEq
    filter_upwards [h p] with z hz
    exact congrArg (fun t => TotalSpace.mk' (SpatialPoint →L[ℝ] SpatialPoint →L[ℝ] ℝ) z t)
      hz.tensor.self_of_nhds
  compact_boundary := Z.compact_boundary

theorem selected_agrees (Z : SmoothInitialData M) (D : M → SmoothInitialData M)
    (h : ∀ p, ∀ᶠ z in 𝓝 p, SameNear (D z) (D p) z) (p : M) :
    SameNear (locallySelected Z D h) (D p) p :=
  ⟨(h p).mono fun _ hz => hz.metric.self_of_nhds,
    (h p).mono fun _ hz => hz.tensor.self_of_nhds⟩

theorem exists_local_join (h : ∀ p, SameNear F Z p ∨ SameNear G Z p) :
    ∃ J : SmoothInitialData M, ∀ p,
      (SameNear G Z p → SameNear J F p) ∧ (SameNear F Z p → SameNear J G p) := by
  classical
  let D := fun p => if SameNear F Z p then G else F
  have hd (p : M) : (SameNear G Z p → SameNear (D p) F p) ∧
      (SameNear F Z p → SameNear (D p) G p) := by
    unfold D
    split
    · rename_i hp
      exact ⟨fun hg => sameNear_trans hg (sameNear_symm hp),fun _ => sameNear_refl _ _⟩
    rename_i hp
    exact ⟨fun _ => sameNear_refl _ _,fun hf => (hp hf).elim⟩
  have he (p : M) : ∀ᶠ z in 𝓝 p, SameNear (D z) (D p) z := by
    rcases h p with hf|hg
    · filter_upwards [hf.near,((hd p).2 hf).near] with z hz hv
      exact sameNear_trans ((hd z).2 hz) (sameNear_symm hv)
    filter_upwards [hg.near,((hd p).1 hg).near] with z hz hv
    exact sameNear_trans ((hd z).1 hz) (sameNear_symm hv)
  refine ⟨locallySelected Z D he,fun p => ?_⟩
  have ht := selected_agrees Z D he p
  exact ⟨fun hg => sameNear_trans ht ((hd p).1 hg),fun hf => sameNear_trans ht ((hd p).2 hf)⟩

end JSPPenrose.FixedProfileJet.ExhaustionData
