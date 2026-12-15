import JSPPenrose.TimeExpansionContinuous
import JSPPenrose.TimeExpansionLayer

/-! Large-scale expansion control on a fixed compact patch. The limiting first derivative has an arbitrary interpolation weight at the seam. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal


open Matrix AsymptoticEnd EllipticPdes.Sobolev CompactFlatHessian
open CollarCoordinates CollarConstraint Exterior
open scoped Topology ContDiff RealInnerProductSpace Matrix.Norms.Elementwise

variable {G K : TensorField} {y : SpatialPoint} {s : ℝ}
variable {g P : CovariantTensor} {A B : SpatialIndex → CovariantTensor}

variable {K₀ : Set SpatialPoint} {l u scale : ℝ}

variable {D P₀ B₀ : TensorField}

theorem layer_expansion_continuous (s : ℝ) (hG : ContDiff ℝ ∞ G) (hD : ContDiff ℝ ∞ D)
    (hP : Continuous P₀) (hB : Continuous B₀) {x : LayerParameters}
    (hg : (layerMetric G D x).PosDef) :
    ContinuousAt (layerExpansion s G D P₀ B₀) x := by
  have hg' : Continuous (layerMetric G D) :=
    (hG.continuous.comp continuous_fst).add
      (continuous_snd.fst.smul (hD.continuous.comp continuous_fst))
  have hb : Continuous (layerMomentum P₀ B₀) :=
    (hP.comp continuous_fst).add (continuous_snd.snd.snd.smul (hB.comp continuous_fst))
  have hf : Continuous (layerFirst G D) := by
    apply continuous_pi
    intro i
    exact (((full_tensorPartial_smooth G hG i).continuous.comp continuous_fst).add
      (continuous_snd.fst.smul ((full_tensorPartial_smooth D hD i).continuous.comp
        continuous_fst))).add ((continuous_snd.snd.fst.mul continuous_const).smul
          (hD.continuous.comp continuous_fst))
  exact timeExpansion_continuous s hg'.continuousAt hf.continuousAt hb.continuousAt hg

theorem layer_compact (s : ℝ) (hG : ContDiff ℝ ∞ G) (hD : ContDiff ℝ ∞ D)
    (hP : Continuous P₀) (hB : Continuous B₀)
    (hK : IsCompact K₀) (ht : ∀ y ∈ K₀, 0 ≤ y 0) (hg : ∀ y ∈ K₀, (G y).PosDef)
    {V : Set ℝ} (hV : IsOpen V)
    (hlim : ∀ x ∈ layerBox K₀, layerSize x ≤ 0 → layerExpansion s G D P₀ B₀ x ∈ V) :
    ∃ L > (0:ℝ), ∀ l u scale : ℝ, l < u → u < 1 → L ≤ scale → ∀ y ∈ K₀,
      let F := fullSmoothedMetric G D scale
      let mom := gaussianSmoothedMomentum P₀ B₀ l u scale
      levelTest F (fullInverseTraceReversal F mom) s (fun z => z 0) y ∈ V := by
  have hbox : IsCompact (layerBox K₀) :=
    hK.prod (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))
  have hc : Continuous layerSize := by unfold layerSize; fun_prop
  have hopen : ∀ x ∈ layerBox K₀, layerSize x ≤ 0 →
      ∀ᶠ z in 𝓝 x, layerExpansion s G D P₀ B₀ z ∈ V := by
    intro x hx hz
    have hp : (layerMetric G D x).PosDef := by
      rw [layerMetric,(layer_zero hx (ht _ hx.1) hz).1,zero_smul,add_zero]
      exact hg _ hx.1
    exact (layer_expansion_continuous s hG hD hP hB hp).eventually (hV.eventually_mem (hlim x hx hz))
  obtain ⟨δ,hδ,h⟩ := positive_sublevel_of_compact hbox _ hc.continuousOn
    (fun z => layerExpansion s G D P₀ B₀ z ∈ V) hopen
  refine ⟨max 1 (4/δ),by positivity,?_⟩
  intro l u scale hl hu hs y hy
  have ⟨hs₁,hs₂⟩ := max_le_iff.mp hs
  have hs₀ := one_pos.trans_le hs₁
  obtain ⟨hbox',hsz⟩ := layer_params_bounds hy (ht _ hy) hl hu hs₁
  dsimp only
  rw [layer_expansion_actual s hG hD _ _ _ _ hs₀.ne']
  apply h _ hbox'
  apply (mul_lt_mul_iff_right₀ hs₀).mp
  exact hsz.trans_lt (lt_of_lt_of_le (by norm_num : (3:ℝ)<4) ((div_le_iff₀ hδ).mp hs₂))

end JSPPenrose.FixedProfileJet.ExhaustionData
