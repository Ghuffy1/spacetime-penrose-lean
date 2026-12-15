import JSPPenrose.TimeWarpSlack

/-! The global modification keeps the original tensor in addition to the tapered term. Its metric dominates the input and both constant germs are exact. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal


open AsymptoticEnd Bornology Exterior
open scoped RealInnerProductSpace Matrix.Norms.Elementwise

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M}
    {e : AsymptoticEnd M}

variable {f : M → ℝ} {p : M} {s k : ℝ}


open FiberBundle RestCorrection
variable {ψ : M → ℝ} (hψ : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ ψ)
set_option maxHeartbeats 450000


variable {m β a₀ : ℝ} {a : M → ℝ} {σ : HorizonSign}
    (hf : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ f)
    (ha : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ a)

def timeStretch (data : SmoothInitialData M)
    (hf : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ f)
    (ha : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ a) : SmoothInitialData M where
  metric := (warpedData data f a hf ha).metric
  secondFundamentalForm := data.secondFundamentalForm
  tensor_symmetric := data.tensor_symmetric
  tensor_smooth := data.tensor_smooth
  compact_boundary := data.compact_boundary

def taperedData (data : SmoothInitialData M) (σ : HorizonSign) (β : ℝ)
    (hf : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ f)
    (ha : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ a) :=
  traceField (timeStretch data hf ha) (timeCoeff.smooth σ β hf)

theorem taperedData.metric (v w : SpatialTangent p) :
    (taperedData data σ β hf ha).metric.inner p v w =
      data.metric.inner p v w + a p ^ 2 *
        (mvfderiv (I:=𝓡∂ 3) f p v * mvfderiv (I:=𝓡∂ 3) f p w) := rfl

theorem taperedData.le (v : SpatialTangent p) :
    data.metric.inner p v v ≤ (taperedData data σ β hf ha).metric.inner p v v :=
  warpedInner_le data f a p v

theorem taperedData.apply (v w : SpatialTangent p) :
    (taperedData data σ β hf ha).secondFundamentalForm p v w =
      data.secondFundamentalForm p v w - σ.factor * β/2 * f p *
        (taperedData data σ β hf ha).metric.inner p v w := by
  unfold taperedData
  rw [traceField.apply]
  unfold timeCoeff
  change data.secondFundamentalForm p v w + _ * (timeStretch data hf ha).metric.inner p v w =
    data.secondFundamentalForm p v w - _ * (timeStretch data hf ha).metric.inner p v w
  ring

theorem taperedData.constant_metric {c : ℝ} (h : f =ᶠ[𝓝 p] fun _ => c) :
    ∀ᶠ z in 𝓝 p, (taperedData data σ β hf ha).metric.inner z = data.metric.inner z := by
  filter_upwards [h.eventuallyEq_nhds] with z hz
  ext v w
  rw [taperedData.metric]
  have hd : mvfderiv (I:=𝓡∂ 3) f z = 0 := by
    rw [mvfderiv, hz.mfderiv_eq, mfderiv_const]
    ext u
    simp
  rw [hd,zero_apply,zero_mul,mul_zero,add_zero]

theorem taperedData.one (h : f =ᶠ[𝓝 p] fun _ => 1) :
    SameNear (taperedData data σ β hf ha) (translateData data σ β) p := by
  have he := taperedData.constant_metric (data:=data) (σ:=σ) (β:=β) hf ha h
  refine ⟨he,?_⟩
  filter_upwards [he,h] with z hg hz
  ext v w
  rw [taperedData.apply,translateData.apply,hg,hz,mul_one]

theorem taperedData.zero (h : f =ᶠ[𝓝 p] fun _ => 0) :
    SameNear (taperedData data σ β hf ha) data p := by
  refine ⟨taperedData.constant_metric hf ha h,?_⟩
  filter_upwards [h] with z hz
  ext v w
  rw [taperedData.apply,hz,mul_zero,zero_mul,sub_zero]

theorem taperedData.pure (h : ∀ᶠ z in 𝓝 p, data.secondFundamentalForm z = 0) :
    SameNear (taperedData data σ β hf ha) (timeWarp data σ β hf ha) p := by
  refine ⟨Eventually.of_forall (fun _ => rfl),?_⟩
  filter_upwards [h] with z hz
  ext v w
  unfold taperedData timeWarp
  rw [traceField.apply,traceField.apply]
  change data.secondFundamentalForm z v w + _ = (0 : SpatialTangent z →L[ℝ] SpatialTangent z →L[ℝ] ℝ) v w + _
  rw [hz]
  rfl

end JSPPenrose.FixedProfileJet.ExhaustionData
