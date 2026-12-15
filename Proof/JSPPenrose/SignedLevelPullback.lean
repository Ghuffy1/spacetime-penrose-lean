import JSPPenrose.PatchTimeLevels
import JSPPenrose.FaceBlendGerms

/-! Transport of signed level expansion needs agreement of the two fields only in a neighborhood of the point under consideration. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal


open RestCorrection Exterior
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M} {c : SmoothCoordinateChart M}
    {f : M → ℝ} {p : M}


open SmoothCoordinateChart

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace 3) N]
    [IsManifold (𝓡∂ 3) ∞ N] {base : SmoothInitialData N} {g₀ : N → ℝ}
    {e : SmoothCoordinateChart N} {q : N}


theorem signedLevel_pullback (data : SmoothInitialData M) (base : SmoothInitialData N)
    (A : OpenPartialHomeomorph N M)
    (ha : ContMDiffOn (𝓡∂ 3) (𝓡∂ 3) ∞ A A.source)
    (hb : ContMDiffOn (𝓡∂ 3) (𝓡∂ 3) ∞ A.symm A.target)
    (s : ℝ) (hq : q ∈ A.source) (hi : q ∈ e.chart.source)
    (hf : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 f (A q))
    (h : ∀ᶠ z in 𝓝 q, ∀ v w : SpatialTangent z,
      data.metric.inner (A z) (mfderiv (𝓡∂ 3) (𝓡∂ 3) A z v) (mfderiv (𝓡∂ 3) (𝓡∂ 3) A z w) =
        base.metric.inner z v w ∧
      data.secondFundamentalForm (A z) (mfderiv (𝓡∂ 3) (𝓡∂ 3) A z v) (mfderiv (𝓡∂ 3) (𝓡∂ 3) A z w) =
        base.secondFundamentalForm z v w) :
    signedLevel data s f (A q) = signedLevel base s (f ∘ A) q ∧
      (mvfderiv (I:=𝓡∂ 3) f (A q) ≠ 0 ↔ mvfderiv (I:=𝓡∂ 3) (f ∘ A) q ≠ 0) := by
  obtain ⟨U,hU,ho,hu⟩ := mem_nhds_iff.mp h
  let P : CommonPatch data base :=
    { map := (A.restrOpen U ho).symm
      smooth := hb.mono (fun _ hx => hx.1)
      back := ha.mono (fun _ hx => hx.1)
      metric := fun _ hz v w => (hU hz.2 v w).1
      tensor := fun _ hz v w => (hU hz.2 v w).2 }
  have hm : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 (f ∘ A) q :=
    hf.comp q ((ha.contMDiffAt (A.open_source.mem_nhds hq)).of_le (by simp))
  exact P.level (f:=f) (g₀:=f ∘ A) (e:=e) (q:=q) s ⟨hq,hu⟩ hi hf hm .rfl

theorem signedLevel_local {other : SmoothInitialData M} (s : ℝ)
    (hp : p ∈ c.chart.source)
    (hf : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 f p)
    (h : SameNear data other p) : signedLevel data s f p = signedLevel other s f p := by
  have he := signedLevel_pullback data other (OpenPartialHomeomorph.refl M)
    contMDiffOn_id contMDiffOn_id s (q:=p) (e:=c) (f:=f) (mem_univ _) hp hf
  apply And.left ∘ he
  filter_upwards [h.1,h.2] with z hm ht v w
  change data.metric.inner z (mfderiv (𝓡∂ 3) (𝓡∂ 3) id z v) (mfderiv (𝓡∂ 3) (𝓡∂ 3) id z w) =
      other.metric.inner z v w ∧
    data.secondFundamentalForm z (mfderiv (𝓡∂ 3) (𝓡∂ 3) id z v) (mfderiv (𝓡∂ 3) (𝓡∂ 3) id z w) =
      other.secondFundamentalForm z v w
  rw [mfderiv_id,hm,ht]
  exact ⟨rfl,rfl⟩

end JSPPenrose.FixedProfileJet.ExhaustionData
