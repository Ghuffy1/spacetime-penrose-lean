module

public import CompactTraceBackground
public import PreRadiusNormalizedPatch

/-! A common intrinsic derivative bound on compact subsets of the actual manifold interior. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace JSPPenrose.FixedAxisFreezing

open Set Filter Metric Matrix Manifold SmoothCoordinateChart FixedProfileJet CoupledWarp
open scoped Topology ContDiff Manifold Matrix.Norms.Elementwise RealInnerProductSpace
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] [T2Space M]

/-- Classical hypotheses on the physical interior, using intrinsic fields and
their original two equations. The height floor involves the first field only
through its intrinsic slope. -/
structure InteriorTracePair (D : Set M) (data : SmoothInitialData M)
    (scale floor ceiling cap δ τ ε size : ℝ) (hs : 0 < scale)
    (ρ P₀ P₁ : M → ℝ) (penalty : ℝ → ℝ) (F Z : M → ℝ) (a s : ℝ) : Prop where
  first_regular : ∀ p ∈ interior D ∩ (𝓡∂ 3).interior M, ContMDiffAt (𝓡∂ 3) 𝓘(ℝ,ℝ) 2 F p
  second_regular : ∀ p ∈ interior D ∩ (𝓡∂ 3).interior M, ContMDiffAt (𝓡∂ 3) 𝓘(ℝ,ℝ) 2 Z p
  first_factor : |a| ≤ 1
  parameter : s ∈ Icc 0 4
  first_equation : SolvesFirstTrace D data F Z a scale τ hs
  second_equation : InteriorScalarBalance D data F Z scale s δ τ ε size hs ρ P₀ P₁ penalty
  height : ∀ p ∈ interior D ∩ (𝓡∂ 3).interior M,
    floor ≤ profileHeight (V := ℝ) scale hs (Z p, data.tangentNorm p (data.gradient F p))
  value : ∀ p ∈ interior D ∩ (𝓡∂ 3).interior M, Z p ≤ ceiling
  capillarity : ∀ p ∈ interior D ∩ (𝓡∂ 3).interior M, |τ*F p| ≤ cap

omit [T2Space M] in
private theorem intrinsic_gradient_from_chart (c : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (Z : M → ℝ) {y : SpatialPoint} (hy : y ∈ c.chart.target)
    (hz : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ,ℝ) Z (c.chart.symm y))
    {B C : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hpr : ‖coordinatePrincipal (c.metricInCoordinates data) y‖ ≤ B)
    (hgrad : ‖_root_.gradient (Z ∘ c.chart.symm) y‖ ≤ C) :
    data.tangentNorm (c.chart.symm y) (data.gradient Z (c.chart.symm y)) ≤ Real.sqrt B*C := by
  let v := _root_.gradient (Z ∘ c.chart.symm) y
  let A := coordinatePrincipal (c.metricInCoordinates data) y
  apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) hC)
  rw [c.gradientNorm_sq_eq_coordinate_inner_at data Z hy hz,mul_pow,Real.sq_sqrt hB]
  calc ⟪A v,v⟫ ≤ ‖A v‖*‖v‖ := real_inner_le_norm _ _
       _ ≤ (B*‖v‖)*‖v‖ := mul_le_mul_of_nonneg_right
         ((A.le_opNorm v).trans (mul_le_mul_of_nonneg_right hpr (norm_nonneg _))) (norm_nonneg _)
       _ = B*‖v‖^2 := by ring
       _ ≤ B * C ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hgrad 2) hB

/-- The same genuine manifold neighborhood and intrinsic bound work at every tensor scale. -/
theorem manifold_tensor_path_gradient_neighborhood (D : Set M) (data : SmoothInitialData M)
    (scale floor ceiling cap δ τ ε size : ℝ) (hs : 0 < scale)
    (ρ P₀ P₁ : M → ℝ) (penalty : ℝ → ℝ) (hρ : Continuous ρ)
    (h₀ : Continuous P₀) (h₁ : Continuous P₁) (hp : Continuous penalty)
    (p : M) (hpD : p ∈ interior D ∩ (𝓡∂ 3).interior M) :
    ∃ N ∈ 𝓝 p, ∃ C ≥ (0:ℝ), ∀ (tensorParameter : ℝ) (F Z : M → ℝ) (a s : ℝ),
      InteriorTracePair D (ProfileHomotopy.dataAt data tensorParameter) scale floor ceiling cap δ τ ε size hs ρ P₀ P₁ penalty F Z a s →
      ∀ q ∈ N, data.tangentNorm q (data.gradient Z q) ≤ C := by
  obtain ⟨c,hsrc,h0,hback,hpS,hp0,hg,-,-⟩ :=
    exists_slope_aligned_normal_chart data (fun _ : M => (0:ℝ)) p hpD.2 mdifferentiableAt_const
  let T := c.chart.target ∩ c.chart.symm ⁻¹' interior D
  have ho : IsOpen T := c.chart.continuousOn_symm.isOpen_inter_preimage c.chart.open_target isOpen_interior
  have h0T : (0:SpatialPoint) ∈ T := ⟨h0,by simpa only [mem_preimage,hback] using hpD.1⟩
  obtain ⟨t,ht,htT⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds h0T)
  let K := closedBall (0:SpatialPoint) (t/2)
  let O := ball (0:SpatialPoint) (t/2)
  have hOK : O ⊆ K := ball_subset_closedBall
  have hKT : K ⊆ T := (closedBall_subset_ball (by linarith only [ht] : t/2<t)).trans htT
  have htarget : K ⊆ c.chart.target := hKT.trans inter_subset_left
  have hreg (y : SpatialPoint) (hy : y ∈ K) :
      c.chart.symm y ∈ interior D ∩ (𝓡∂ 3).interior M :=
    ⟨(hKT hy).2,hsrc (c.chart.map_target (htarget hy))⟩
  have hcK : IsCompact K := isCompact_closedBall _ _
  obtain ⟨B,hB,hcap,ν,hν,hbackground⟩ := compact_trace_background c data hcK
    ⟨0,mem_closedBall_self (half_pos ht).le⟩ htarget cap
  have hBpos : 0 < B := zero_lt_one.trans_le hB
  have hcomp (w : M → ℝ) (hw : Continuous w) : ContinuousOn (w ∘ c.chart.symm) K :=
    hw.comp_continuousOn (c.chart.continuousOn_symm.mono htarget)
  obtain ⟨w,hw⟩ := hcK.bddAbove_image (((hcomp ρ hρ).abs.add (hcomp P₀ h₀).abs).add (hcomp P₁ h₁).abs)
  let W := max 0 w
  have hW : 0 ≤ W := le_max_left _ _
  have hwgt (y : SpatialPoint) (hy : y ∈ O) :
      |ρ (c.chart.symm y)| ≤ W ∧ |P₀ (c.chart.symm y)| ≤ W ∧ |P₁ (c.chart.symm y)| ≤ W := by
    have h : |ρ (c.chart.symm y)| + |P₀ (c.chart.symm y)| + |P₁ (c.chart.symm y)| ≤ W :=
      (hw ⟨y,hOK hy,rfl⟩).trans (le_max_right _ _)
    refine ⟨?_,?_,?_⟩ <;> linarith only [h,abs_nonneg (ρ (c.chart.symm y)),
      abs_nonneg (P₀ (c.chart.symm y)),abs_nonneg (P₁ (c.chart.symm y))]
  have hn : Elliptic.matrixCLM (c.metricInCoordinates data 0)⁻¹ = 1 := by simp [hg,Elliptic.matrixCLM]
  obtain ⟨r,hr,hrO,G,hG,hgrad⟩ := normalized_tensor_path_gradient_patch scale floor ceiling B B ν B B W δ τ ε size
    hs hBpos.le hBpos.le hν hBpos.le hBpos hW penalty hp c data O 0 isOpen_ball (hOK.trans htarget)
    (mem_ball_self (half_pos ht)) hn
  let N := c.chart.source ∩ c.chart ⁻¹' ball (0:SpatialPoint) r
  have hopen : IsOpen N := c.chart.continuousOn.isOpen_inter_preimage c.chart.open_source isOpen_ball
  have hpN : p ∈ N := ⟨hpS,by simpa only [mem_preimage,hp0] using (mem_ball_self hr : (0:SpatialPoint) ∈ ball 0 r)⟩
  refine ⟨N,hopen.mem_nhds hpN,Real.sqrt B*G,mul_nonneg (Real.sqrt_nonneg _) hG,?_⟩
  intro tensorParameter F Z a s hpair
  have hf (y : SpatialPoint) (hy : y ∈ O) := hpair.first_regular _ (hreg _ (hOK hy))
  have hz (y : SpatialPoint) (hy : y ∈ O) := hpair.second_regular _ (hreg _ (hOK hy))
  have hz' : ContDiffOn ℝ 2 (Z ∘ c.chart.symm) O := fun y hy =>
    (c.scalar_contDiffAt_of_contMDiffAt_two Z (htarget (hOK hy)) (hz y hy)).contDiffWithinAt
  have hphysics (y : SpatialPoint) (hy : y ∈ O) : ∃ e,
      interiorTraceBoundsAt c data scale floor ceiling B B ν B B e τ hs (Z ∘ c.chart.symm) (F ∘ c.chart.symm) y := by
    rcases hbackground y (hOK hy) with ⟨hg₁,hg₂,hvol,hupper,hK,hΓ,hR,_⟩
    have hi := hreg y (hOK hy)
    have heq := c.profileHeightInChart_eq_intrinsic_height data scale hs Z F
      (htarget (hOK hy)) ((hf y hy).mdifferentiableAt (by norm_num))
    exact ⟨_,le_rfl,hg₁,hg₂,hvol,hupper,heq.symm ▸ hpair.height _ hi,hpair.value _ hi,
      hK,(hpair.capillarity _ hi).trans hcap,hΓ,hR⟩
  let factor := ProfileHomotopy.tensorFactor tensorParameter
  have hfBound : |a*factor| ≤ 1 := by
    rw [abs_mul,abs_of_nonneg (ProfileHomotopy.tensorFactor_nonneg _)]
    exact (mul_le_mul hpair.first_factor (ProfileHomotopy.tensorFactor_le_one _)
      (ProfileHomotopy.tensorFactor_nonneg _) zero_le_one).trans_eq (one_mul 1)
  have hfirst := first_trace_on_tensor_path D data F Z tensorParameter a scale τ hs hpair.first_equation
  have he := hgrad tensorParameter D F Z (a*factor) s ρ P₀ P₁ (fun _ hx => hsrc hx) (fun y hy => hreg y (hOK hy))
    hf hz' hfBound hfirst hpair.second_equation hpair.parameter
    ((hcomp ρ hρ).mono hOK) ((hcomp P₀ h₀).mono hOK) ((hcomp P₁ h₁).mono hOK) hwgt hphysics
  intro q hq
  have hqy : c.chart q ∈ closedBall (0:SpatialPoint) r := ball_subset_closedBall hq.2
  have hqK := hOK (hrO hqy)
  have htq := htarget hqK
  have hval := intrinsic_gradient_from_chart c data Z htq ((hz _ (hrO hqy)).mdifferentiableAt (by norm_num))
    hBpos.le hG (hbackground _ hqK).2.2.2.2.2.2.2 (he _ hqy)
  have hinv : c.chart.symm (c.chart q) = q := c.chart.left_inv hq.1
  calc data.tangentNorm q (data.gradient Z q) =
        data.tangentNorm (c.chart.symm (c.chart q)) (data.gradient Z (c.chart.symm (c.chart q))) :=
          congrArg (fun x => data.tangentNorm x (data.gradient Z x)) hinv.symm
       _ ≤ _ := hval

/-- The metric normalization, patch radius, background constants, and neighborhood
all come from the fixed data at the point, before the profiles are chosen. -/
theorem manifold_second_gradient_neighborhood (D : Set M) (data : SmoothInitialData M)
    (scale floor ceiling cap δ τ ε size : ℝ) (hs : 0 < scale)
    (ρ P₀ P₁ : M → ℝ) (penalty : ℝ → ℝ) (hρ : Continuous ρ)
    (h₀ : Continuous P₀) (h₁ : Continuous P₁) (hp : Continuous penalty)
    (p : M) (hpD : p ∈ interior D ∩ (𝓡∂ 3).interior M) :
    ∃ N ∈ 𝓝 p, ∃ C ≥ (0:ℝ), ∀ (F Z : M → ℝ) (a s : ℝ),
      InteriorTracePair D data scale floor ceiling cap δ τ ε size hs ρ P₀ P₁ penalty F Z a s →
      ∀ q ∈ N, data.tangentNorm q (data.gradient Z q) ≤ C := by
  obtain ⟨N,hn,C,hC,heval⟩ := manifold_tensor_path_gradient_neighborhood D data scale floor ceiling cap δ τ ε size
    hs ρ P₀ P₁ penalty hρ h₀ h₁ hp p hpD
  refine ⟨N,hn,C,hC,?_⟩
  simpa only [tensor_path_zero] using heval 0

/-- One intrinsic gradient bound works on the given compact set throughout the actual tensor homotopy. -/
theorem compact_tensor_path_second_gradient (D : Set M) (data : SmoothInitialData M)
    (scale floor ceiling cap δ τ ε size : ℝ) (hs : 0 < scale)
    (ρ P₀ P₁ : M → ℝ) (penalty : ℝ → ℝ) (hρ : Continuous ρ)
    (h₀ : Continuous P₀) (h₁ : Continuous P₁) (hp : Continuous penalty)
    {K : Set M} (hc : IsCompact K) (hi : K ⊆ interior D ∩ (𝓡∂ 3).interior M) :
    ∃ C ≥ (0:ℝ), ∀ (tensorParameter : ℝ) (F Z : M → ℝ) (a s : ℝ),
      InteriorTracePair D (ProfileHomotopy.dataAt data tensorParameter) scale floor ceiling cap δ τ ε size hs ρ P₀ P₁ penalty F Z a s →
      ∀ q ∈ K, data.tangentNorm q (data.gradient Z q) ≤ C := by
  classical
  choose N hn B hB hlocal using fun x : K => manifold_tensor_path_gradient_neighborhood D data
    scale floor ceiling cap δ τ ε size hs ρ P₀ P₁ penalty hρ h₀ h₁ hp x.val (hi x.property)
  obtain ⟨cover,hcover⟩ := hc.elim_nhds_subcover' (fun x hx => N ⟨x,hx⟩) (fun x hx => hn ⟨x,hx⟩)
  refine ⟨∑ x ∈ cover, B x, Finset.sum_nonneg (fun x _ => hB x),?_⟩
  intro tensorParameter F Z a s hpair q hq
  rcases mem_iUnion₂.mp (hcover hq) with ⟨x,hx,hy⟩
  exact (hlocal x tensorParameter F Z a s hpair q hy).trans (Finset.single_le_sum (fun y _ => hB y) hx)

/-- One bound applies to every classical physical pair on an arbitrary compact
subset of the interior. The compact set and background data need no prescribed
charts or derivative and curvature budgets. -/
theorem compact_interior_second_gradient (D : Set M) (data : SmoothInitialData M)
    (scale floor ceiling cap δ τ ε size : ℝ) (hs : 0 < scale)
    (ρ P₀ P₁ : M → ℝ) (penalty : ℝ → ℝ) (hρ : Continuous ρ)
    (h₀ : Continuous P₀) (h₁ : Continuous P₁) (hp : Continuous penalty)
    {K : Set M} (hc : IsCompact K) (hi : K ⊆ interior D ∩ (𝓡∂ 3).interior M) :
    ∃ C ≥ (0:ℝ), ∀ (F Z : M → ℝ) (a s : ℝ),
      InteriorTracePair D data scale floor ceiling cap δ τ ε size hs ρ P₀ P₁ penalty F Z a s →
      ∀ q ∈ K, data.tangentNorm q (data.gradient Z q) ≤ C := by
  obtain ⟨C,hC,heval⟩ := compact_tensor_path_second_gradient D data scale floor ceiling cap δ τ ε size
    hs ρ P₀ P₁ penalty hρ h₀ h₁ hp hc hi
  refine ⟨C,hC,?_⟩
  simpa only [tensor_path_zero] using heval 0

end JSPPenrose.FixedAxisFreezing
#print axioms JSPPenrose.FixedAxisFreezing.manifold_tensor_path_gradient_neighborhood
#print axioms JSPPenrose.FixedAxisFreezing.compact_tensor_path_second_gradient
#print axioms JSPPenrose.FixedAxisFreezing.manifold_second_gradient_neighborhood
#print axioms JSPPenrose.FixedAxisFreezing.compact_interior_second_gradient

