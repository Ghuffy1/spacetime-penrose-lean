import JSPPenrose.TimeExpansionGerm

/-! Signed expansion control on each compact part of a common interior chart. -/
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

variable {J Q : TensorField} {V : Set ℝ}

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M} {c : SmoothCoordinateChart M}
    {f : M → ℝ} {p : M}


variable (F H : SmoothInitialData M)

attribute [local irreducible] signedLevel levelTest

theorem time_expansion_chart (c : SmoothCoordinateChart M) (s : ℝ)
    (hf : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ f)
    (htime : ∀ y ∈ c.chart.target, f (c.chart.symm y) = y 0)
    (hK : IsCompact K₀) (hsub : K₀ ⊆ c.chart.target) (ht : ∀ y ∈ K₀, 0 ≤ y 0)
    (he : ∀ z, leafInclusion 0 z ∈ c.chart.target →
      c.metricInCoordinates H (leafInclusion 0 z) = c.metricInCoordinates F (leafInclusion 0 z))
    (hn : ∀ z, leafInclusion 0 z ∈ c.chart.target → ∀ i,
      c.metricInCoordinates F (leafInclusion 0 z) 0 i = if i = 0 then 1 else 0)
    (hm : ∀ y ∈ K₀, y 0 = 0 →
      c.tensorComponents F.traceReversedData.secondFundamentalForm y 0 0 =
      c.tensorComponents H.traceReversedData.secondFundamentalForm y 0 0)
    (hV : IsOpen V) (hv : Convex ℝ V)
    (hF : ∀ y ∈ K₀, signedLevel F s f (c.chart.symm y) ∈ V)
    (hH : ∀ y ∈ K₀, y 0 = 0 → signedLevel H s f (c.chart.symm y) ∈ V)
    {a b : ℝ} (ha : 0 < a) (hb : a < b) :
    ∃ L > (0:ℝ), ∀ l u scale : ℝ, l < u → u < 1 → L ≤ scale → ∀ y ∈ K₀,
      signedLevel (F.fullExactSmoothedData H f hf a b l u scale) s f (c.chart.symm y) ∈ V := by
  obtain ⟨_,G,J,P,Q,_,_,_,_,_,_,_,_,hG,hJ,hP,hQ,hpos,_,_,hmatch,_,hlocal⟩ :=
    exists_full_local_profile_extensions (c.metricInCoordinates F) (c.metricInCoordinates H)
      (c.tensorInCoordinates F.traceReversedData) (c.tensorInCoordinates H.traceReversedData)
      K₀ c.chart.target hK c.chart.open_target hsub
      (fun _ h => c.metricInCoordinates_contDiffAt F h)
      (fun _ h => c.metricInCoordinates_contDiffAt H h)
      (fun _ h => c.tensorInCoordinates_contDiffAt F.traceReversedData h)
      (fun _ h => c.tensorInCoordinates_contDiffAt H.traceReversedData h)
      (fun _ h => c.metricInCoordinates_posDef F h)
      (fun _ h => c.metricInCoordinates_posDef H h)
      (fun _ _ => c.tensorInCoordinates_symmetric F.traceReversedData _)
      (fun _ _ => c.tensorInCoordinates_symmetric H.traceReversedData _) he hn
  have hnear (y) (hy : y ∈ K₀) :
      (fun z => f (c.chart.symm z)) =ᶠ[𝓝 y] (fun z => z 0) :=
    (c.chart.open_target.eventually_mem (hsub hy)).mono fun z hz => htime z hz
  have hrow (y) (hy : y ∈ K₀) (hz : y 0 = 0) : ∀ i, G y 0 i = if i = 0 then 1 else 0 := by
    rw [(hlocal y hy).2.1.self_of_nhds]
    have h := gaussianCoordinates_inverse y
    rw [hz] at h
    have hb := hn (BoundaryModel.projection y) (by rw [h]; exact hsub hy)
    rw [h] at hb
    exact hb
  have hmom (y) (hy : y ∈ K₀) (hz : y 0 = 0) : P y 0 0 = Q y 0 0 := by
    rw [(hlocal y hy).2.2.2.1.self_of_nhds,(hlocal y hy).2.2.2.2.self_of_nhds]
    exact hm y hy hz
  have hfirst (y) (hy : y ∈ K₀) :
      levelTest G (fullInverseTraceReversal G P) s (fun z => z 0) y ∈ V := by
    rw [← signedLevel_momentum_germ (data := F) s (hsub hy) hf (hnear y hy)
      (hlocal y hy).2.1.symm (hlocal y hy).2.2.2.1.symm]
    exact hF y hy
  have hsecond (y) (hy : y ∈ K₀) (hz : y 0 = 0) :
      levelTest J (fullInverseTraceReversal J Q) s (fun z => z 0) y ∈ V := by
    rw [← signedLevel_momentum_germ (data := H) s (hsub hy) hf (hnear y hy)
      (hlocal y hy).2.2.1.symm (hlocal y hy).2.2.2.2.symm]
    exact hH y hy hz
  obtain ⟨L,hL,h⟩ := time_expansion_range s hG hJ hmatch hP.continuous hQ.continuous
    hK ht (fun y _ => (hpos y).1) hrow hmom hV hv hfirst hsecond ha hb
  refine ⟨L,hL,?_⟩
  intro l u scale hl hu hs y hy
  obtain ⟨_,hg,hj,hp,hq⟩ := hlocal y hy
  have hfg := c.fullExactSmoothedData_germs F H f hf a b l u scale (hL.trans_le hs).ne'
    G (fullMetricQuotient G J) J P Q (fullMetricQuotient_identity G J hG hJ hmatch)
    y (hsub hy) hg.symm hj.symm hp.symm hq.symm (hnear y hy)
  dsimp only at hfg
  rw [signedLevel_germ s (hsub hy) hf (hnear y hy) hfg.1 hfg.2.self_of_nhds]
  exact h l u scale hl hu hs y hy

end JSPPenrose.FixedProfileJet.ExhaustionData
