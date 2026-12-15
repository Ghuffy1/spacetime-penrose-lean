module
public import JSPPenrose.IntrinsicDirichletTransfer
public import JSPPenrose.PhysicalC1DirichletGradient
public import JSPPenrose.C1CoupledRepresentatives
public import JSPPenrose.C1IntrinsicDirichletTransfer
public import OuterSphereMixed
public import ActualOuterSpherePatch
public import TwoEndedOuterSpherePatch

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
namespace JSPPenrose.FixedAxisFreezing
open MeasureTheory Filter Set Metric Matrix Manifold SmoothCoordinateChart FixedProfileJet CompactFlatHessian
open FlatDirichlet CoupledWarp OuterAtlas
open scoped Manifold Topology ContDiff Matrix.Norms.Elementwise RealInnerProductSpace ENNReal
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] [T2Space M]

/-- A common boundary neighborhood and an intrinsic within-gradient bound for
every coupled pair with the fixed scalar budgets and homogeneous Dirichlet data. -/
def C1TensorOuterGradientNeighborhood (D : Set M) (data : SmoothInitialData M)
    (scale floor ceiling cap δ τ ε size : ℝ) (hs : 0<scale)
    (ρ P₀ P₁ : M → ℝ) (penalty : ℝ → ℝ) (p : M) : Prop :=
  ∃ N ∈ 𝓝[D] p, ∃ C ≥ (0:ℝ), ∀ (tensorParameter : ℝ) (F Z : M → ℝ) (a s : ℝ),
    C1InteriorTracePair D (ProfileHomotopy.dataAt data tensorParameter) scale floor ceiling cap δ τ ε size hs ρ P₀ P₁ penalty F Z a s →
    ContMDiffOn (𝓡∂ 3) 𝓘(ℝ,ℝ) 2 F D → ContMDiffOn (𝓡∂ 3) 𝓘(ℝ,ℝ) 1 Z D →
    (∀ x ∈ D \ interior D, F x=0 ∧ Z x=0) →
    ∀ q ∈ N, data.tangentNorm q (data.gradientWithin D Z q) ≤ C

theorem intrinsic_c1_tensor_outer_gradient_on_normalized_chart
    (D : Set M) (data : SmoothInitialData M) (scale floor ceiling cap δ τ ε size : ℝ) (hs : 0<scale)
    (ρ P₀ P₁ : M → ℝ) (penalty : ℝ → ℝ) (hρ : Continuous ρ) (h₀ : Continuous P₀)
    (h₁ : Continuous P₁) (hp : Continuous penalty) (hD : IsClosed D) (huD : UniqueMDiffOn (𝓡∂ 3) D)
    (p : M) (c : SmoothCoordinateChart M) (hpS : p∈c.chart.source) (hp0 : c.chart p=0)
    (hsrc : c.chart.source⊆(𝓡∂ 3).interior M)
    (hside : ∀ y∈c.chart.target, (c.chart.symm y∈interior D ↔ 0<y 0) ∧ (c.chart.symm y∈D ↔ 0≤y 0))
    (hmixed : ∀ y∈c.chart.target, y 0=0 → ∀ i j : SpatialIndex, ¬(i=0 ↔ j=0) → (c.metricInCoordinates data y)⁻¹ i j=0)
    (hpatch : ∀ e Rmax : ℝ, 0<e → 0<Rmax → ∃ r> (0:ℝ), r≤Rmax ∧
      closedBall (0:SpatialPoint) (2*r)⊆c.chart.target ∧
      ∀ y∈closedBall (0:SpatialPoint) (2*r), ‖Elliptic.matrixCLM (c.metricInCoordinates data y)⁻¹-1‖≤e) :
    C1TensorOuterGradientNeighborhood D data scale floor ceiling cap δ τ ε size hs ρ P₀ P₁ penalty p := by
  have h0t : (0:SpatialPoint)∈c.chart.target := hp0 ▸ c.chart.map_source hpS
  obtain ⟨t,ht,hct⟩ := Metric.mem_nhds_iff.mp (c.chart.open_target.mem_nhds h0t)
  let K := closedBall (0:SpatialPoint) (t/2)
  have hKt : K ⊆ c.chart.target := (closedBall_subset_ball (half_lt_self ht)).trans hct
  have hcK : IsCompact K := isCompact_closedBall _ _
  obtain ⟨B,hB,hcap,ν,hν,hbackground⟩ := compact_trace_background c data hcK
    ⟨0,mem_closedBall_self (half_pos ht).le⟩ hKt cap
  have hBpos := zero_lt_one.trans_le hB
  have hcomp (v : M → ℝ) (hv : Continuous v) : ContinuousOn (v ∘ c.chart.symm) K :=
    hv.comp_continuousOn (c.chart.continuousOn_symm.mono hKt)
  obtain ⟨b,hb⟩ := hcK.bddAbove_image (((hcomp ρ hρ).abs.add (hcomp P₀ h₀).abs).add (hcomp P₁ h₁).abs)
  let W := max 0 b
  have hW : 0≤W := le_max_left _ _
  have hweight (y) (hy : y∈K) : |ρ (c.chart.symm y)|≤W ∧ |P₀ (c.chart.symm y)|≤W ∧ |P₁ (c.chart.symm y)|≤W := by
    have hw : |ρ (c.chart.symm y)|+|P₀ (c.chart.symm y)|+|P₁ (c.chart.symm y)|≤W :=
      (hb ⟨y,hy,rfl⟩).trans (le_max_right _ _)
    refine ⟨?_,?_,?_⟩ <;> linarith only [hw,abs_nonneg (ρ (c.chart.symm y)),abs_nonneg (P₀ (c.chart.symm y)),abs_nonneg (P₁ (c.chart.symm y))]
  obtain ⟨e,he,Rmax,hRmax,hgrad⟩ := tensor_path_outer_second_c1_gradient (M:=M)
    scale floor ceiling B B ν B B W δ τ ε size hs hBpos.le hBpos.le hν hBpos.le hBpos hW penalty hp
  obtain ⟨s₀,hs₀,hsmax,hball,hdist⟩ := hpatch e (min Rmax (t/4)) he (lt_min hRmax (by positivity))
  let R := s₀/2
  have hR : 0<R := half_pos hs₀
  have hR' : R≤Rmax := (half_le_self hs₀.le).trans (hsmax.trans (min_le_left _ _))
  have hbig : closedBall (0:SpatialPoint) (4*R) ⊆ K := closedBall_subset_closedBall (by
    dsimp only [R]; linarith only [hsmax.trans (min_le_right _ _)])
  let U := ball (0:SpatialPoint) (3*R)
  let Ubig := ball (0:SpatialPoint) (4*R)
  have hUK : U ⊆ K := (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith only [hR]))).trans hbig
  have hUt : U ⊆ c.chart.target := hUK.trans hKt
  have hUt' : Ubig ⊆ c.chart.target := ball_subset_closedBall.trans (hbig.trans hKt)
  have hV : closedBall (0:SpatialPoint) (2*R) ⊆ K := (closedBall_subset_closedBall (by linarith only [hR])).trans hbig
  obtain ⟨r,hr,hrR,C,hC,hest⟩ := hgrad R hR hR' c data K hcK hKt
  let N₀ := c.chart.source ∩ c.chart ⁻¹' ball (0:SpatialPoint) (r/2)
  have ho : IsOpen N₀ := c.chart.continuousOn.isOpen_inter_preimage c.chart.open_source isOpen_ball
  have hpN : p∈N₀ := ⟨hpS,by simpa only [mem_preimage,hp0] using (mem_ball_self (half_pos hr) : (0:SpatialPoint)∈ball 0 (r/2))⟩
  refine ⟨N₀∩D,inter_mem (mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hpN)) self_mem_nhdsWithin,
    Real.sqrt B*C,mul_nonneg (Real.sqrt_nonneg _) hC,?_⟩
  intro tensorParameter F Z a s pair rF rZ face
  let active := ProfileHomotopy.dataAt data tensorParameter
  let O := U∩spatialPositiveSide 0
  have hdom (y) (hy : y∈O) : c.chart.symm y∈interior D ∩ (𝓡∂ 3).interior M :=
    ⟨(hside y (hUt hy.1)).1.mpr hy.2,hsrc (c.chart.map_target (hUt hy.1))⟩
  have mapD : MapsTo c.chart.symm (Ubig∩spatialPositiveSide 0) D := fun y hy =>
    (hside y (hUt' hy.1)).2.mpr (show 0<y 0 from hy.2).le
  have rf := one_sided_regularity_of_contMDiffOn c isOpen_ball hUt' hD mapD rF
  have rz := one_sided_regularity_of_contMDiffOn c isOpen_ball hUt' hD mapD rZ
  obtain ⟨D',F',Z',dom',Freg',first',second',hg,hw,ef,ez,_⟩ :=
    one_sided_c1_coupled_representatives c active D F Z scale a s δ τ ε size hs ρ P₀ P₁ penalty 0 (3*R) (4*R)
      (by positivity) (by linarith) hUt hdom (fun y hy => pair.first_regular _ (hdom y hy)) rf rz pair.first_equation pair.second_equation
  let g := F' ∘ c.chart.symm
  let w := Z' ∘ c.chart.symm
  have sub : O⊆U∩FlatSeeley.upper := fun y hy => ⟨hy.1,(show 0<y 0 from hy.2).le⟩
  have bud := representative_c1_upper_profile_budgets c active D scale floor ceiling cap δ τ ε size hs ρ P₀ P₁ penalty
    F Z a s pair U g w isOpen_ball hUt hdom hg hw (ef.mono sub) (ez.mono sub)
  have hgeo (y) (hy : y∈U) (hp' : 0≤y 0) :
      interiorTraceBoundsAt c data scale floor ceiling B B ν B B e τ hs w g y := by
    obtain ⟨hi,hg',hν',hden,hK,hΓ,hRic,_⟩ := hbackground y (hUK hy)
    obtain ⟨hfl,hce,hcp⟩ := bud y hy hp'
    have hys : y∈closedBall (0:SpatialPoint) (2*s₀) := (ball_subset_closedBall.trans
      (closedBall_subset_closedBall (by dsimp only [R]; linarith only [hs₀]))) hy
    exact ⟨hdist y hys,hi,hg',hν',hden,hfl,hce,hK,hcp.trans hcap,hΓ,hRic⟩
  have hfce (y) (hy : y∈U) (hp' : y 0=0) : g y=0 ∧ w y=0 := by
    obtain ⟨hi,hd⟩ := hside y (hUt hy)
    have hnd : c.chart.symm y ∉ interior D := fun h' => (hi.mp h').ne' hp'
    have hfc := face (c.chart.symm y) ⟨hd.mpr hp'.ge,hnd⟩
    exact ⟨(ef ⟨hy,hp'.ge⟩).trans hfc.1,(ez ⟨hy,hp'.ge⟩).trans hfc.2⟩
  have hg' := hest tensorParameter D' F' Z' a s U ρ P₀ P₁ isOpen_ball hUt (closedBall_subset_ball (by linarith)) hV
    dom' Freg' hg hw (fun x hx => hmixed x (hUt hx)) hfce pair.first_factor first' second' pair.parameter
    ((hcomp ρ hρ).mono hUK) ((hcomp P₀ h₀).mono hUK) ((hcomp P₁ h₁).mono hUK)
    (fun y hy => hweight y (hUK hy.1)) hgeo
  let S := ball (0:SpatialPoint) (r/2)
  have hSU : S ⊆ U := ball_subset_ball (by linarith only [hrR,hR])
  have hSS : S∩spatialPositiveSide 0 ⊆ U∩FlatSeeley.upper := fun y hy => ⟨hSU hy.1,(show 0<y 0 from hy.2).le⟩
  have hphys := intrinsic_c1_within_gradient_on_upper_patch c data D Z S isOpen_ball (hSU.trans hUt)
    (fun y hy hyp => (hside y (hUt (hSU hy))).2.mpr hyp) (fun y hy hyp => (hside y (hUt (hSU hy))).1.mpr hyp)
    huD rZ w (ez.mono hSS) B C hBpos.le hC (fun y hy => (hbackground y (hUK (hSU hy))).2.2.2.2.2.2.2)
    (fun y hy => hg' y ⟨ball_subset_closedBall hy.1,(show 0<y 0 from hy.2).le⟩)
  intro q hq
  have inv : c.chart.symm (c.chart q) = q := c.chart.left_inv hq.1.1
  have hqy : c.chart q∈S := hq.1.2
  have hDq : c.chart.symm (c.chart q)∈D := by rw [inv]; exact hq.2
  have hpos := (hside (c.chart q) (hUt (hSU hqy))).2.mp hDq
  calc data.tangentNorm q (data.gradientWithin D Z q) =
      data.tangentNorm (c.chart.symm (c.chart q)) (data.gradientWithin D Z (c.chart.symm (c.chart q))) :=
        congrArg (fun x => data.tangentNorm x (data.gradientWithin D Z x)) inv.symm
       _ ≤ _ := hphys (c.chart q) hqy hpos

end JSPPenrose.FixedAxisFreezing
