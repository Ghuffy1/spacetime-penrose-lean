module
public import JSPPenrose.RadialBoundaryDerivative
import all ProfileEstimates.PowerEndBarrier
public import ProfileEstimates.TruncationHeightBoundary
public import TwoEndTruncationExhaustion
@[expose] public section
noncomputable section
namespace JSPPenrose.FixedProfileJet
open Bundle Elliptic CoupledWarp Matrix Filter Set Metric Manifold SmoothCoordinateChart OuterAtlas
open scoped Topology Manifold ContDiff RealInnerProductSpace Matrix.Norms.Elementwise
set_option backward.isDefEq.respectTransparency false
variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M]

private theorem end_cut_isImage (c d : SmoothCoordinateChart M) (hdis:Disjoint c.chart.source d.chart.source)
    (R T:ℝ) : c.chart.IsImage (twoEndTruncation c d R T) (closedBall (0:SpatialPoint) R) := by
  intro y hy
  have hn := Set.disjoint_left.mp hdis hy
  change c.chart y∈closedBall 0 R ↔ ¬((y∈c.chart.source ∧ R<‖c.chart y‖) ∨ (y∈d.chart.source ∧ T<‖d.chart y‖))
  simp [hy,hn]

/-- An AF end of the two-ended truncation admits a uniform capillary inverse-power
barrier on the complete annulus. The second cutoff radius is arbitrary. -/
theorem two_end_capillary_power_annulus (c d : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (hdis:Disjoint c.chart.source d.chart.source) (base rate β B : ℝ) (hrate:0<rate) (hβ:0<β) (hβ₁:β<1) (hB:0≤B)
    (ht:∀ x:SpatialPoint, base<‖x‖ → x∈c.chart.target) (hsr:c.chart.source⊆(𝓡∂ 3).interior M)
    (hdec:TensorDecay 1 rate (fun x => c.metricInCoordinates data x-1))
    (hK:∀ x:SpatialPoint, base<‖x‖ → c.tensorInCoordinates data x=0) :
    ∃ r > (0:ℝ), base<r ∧ ∃ C > (0:ℝ), ∀ (R T : ℝ), 2*r≤R →
      let D := twoEndTruncation c d R T
      ∀ (F Z:M→ℝ) (a scale τ:ℝ) (hs:0<scale), 0<τ → ContinuousOn F D →
      (∀ p∈D,p∉interior D → F p=0) → (∀ p∈D, |τ*F p|≤B) →
      SolvesFirstTrace D data F Z a scale τ hs → ∀ x:SpatialPoint, r≤‖x‖ → ‖x‖≤R →
        |τ*F (c.chart.symm x)|≤C*(‖x‖^(-β)-R^(-β)) := by
  obtain ⟨q,hq,hsign⟩ := local_AF_radial_power_sign c data base rate β hrate hβ hβ₁ ht hdec
  let r := max q base+1
  have hqr : q<r := by dsimp [r];linarith only [le_max_left q base]
  have hbr : base<r := by dsimp [r];linarith only [le_max_right q base]
  have hr := hq.trans hqr
  let gap := r^(-β)-(2*r)^(-β)
  have hgap : 0<gap := sub_pos.mpr (Real.rpow_lt_rpow_of_neg hr (by linarith : r<2*r) (neg_lt_zero.mpr hβ))
  let C := (B+1)/gap
  have hC : 0<C := div_pos (by linarith) hgap
  refine ⟨r,hr,hbr,C,hC,?_⟩
  intro R T hR D F Z a scale τ hs hτ hcont hzero hcap hfirst
  have hRp : 0<R := by linarith
  let f := F ∘ c.chart.symm
  let j := chartFirstJet c data F Z
  have him := end_cut_isImage c d hdis R T
  have htarget (x) (hx:r≤‖x‖) := ht x (hbr.trans_le hx)
  have hem (x) (hx:r≤‖x‖) (hxR:‖x‖≤R) : c.chart.symm x∈D := by
    apply (him (c.chart.map_target (htarget x hx))).mp
    simpa [c.chart.right_inv (htarget x hx)] using hxR
  have hiff (x) (hx:r≤‖x‖) : c.chart.symm x∈interior D ↔ ‖x‖<R := by
    simpa only [interior_closedBall _ hRp.ne',mem_ball,dist_zero_right,c.chart.right_inv (htarget x hx)] using
      (him.interior (c.chart.map_target (htarget x hx))).symm
  apply power_annulus_comparison (c.metricInCoordinates data) r R β C τ scale hr hC hτ hβ hs f j
  · exact hcont.comp (c.chart.continuousOn_symm.mono (fun x hx => htarget x hx.1)) (fun x hx => hem x hx.1 hx.2)
  · intro x hx
    have hg' : gap≤r^(-β)-R^(-β) := sub_le_sub_left (Real.rpow_le_rpow_of_nonpos (by linarith : 0<2*r) hR (neg_nonpos.mpr hβ.le)) _
    apply (hcap _ (hem x hx.ge (by linarith))).trans
    exact (show B≤C*gap by dsimp only [C]; rw [div_mul_cancel₀ _ hgap.ne'];linarith).trans (mul_le_mul_of_nonneg_left hg' hC.le)
  · intro x hx
    have hx' : r≤‖x‖ := by linarith
    exact hzero _ (hem x hx' hx.le) (fun h => (hiff x hx').mp h |>.ne hx)
  · intro x hx hxR
    have hg := (c.metricInCoordinates_posDef data (htarget x hx.le)).inv
    obtain ⟨hfx,heq⟩ := hfirst c x (htarget x hx.le) ⟨(hiff x hx.le).mpr hxR,hsr (c.chart.map_target (htarget x hx.le))⟩
    rw [hK x (hbr.trans hx),smul_zero] at heq
    exact ⟨hg,hfx,fun _ => rfl,rfl,heq⟩
  · intro x hx α hrad
    exact hsign x (hqr.trans hx) scale hs (j x) α hrad

/-- At either outer sphere the intrinsic gradient decays like R^(-1-β)/τ.
For fixed positive ε, the actual intrinsic height is strictly above -ε/2.
The constant is fixed before both radii and every field. -/
theorem strict_two_end_outer_height (c d : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (hdis:Disjoint c.chart.source d.chart.source) (base rate β B : ℝ) (hrate:0<rate) (hβ:0<β) (hβ₁:β<1) (hB:0≤B)
    (ht:∀ x:SpatialPoint, base<‖x‖ → x∈c.chart.target) (hsr:c.chart.source⊆(𝓡∂ 3).interior M)
    (hdec:TensorDecay 1 rate (fun x => c.metricInCoordinates data x-1))
    (hK:∀ x:SpatialPoint, base<‖x‖ → c.tensorInCoordinates data x=0) :
    ∃ A ≥ (0:ℝ), ∀ (scale ε τ:ℝ) (hs:0<scale), 0<ε → 0<τ →
    ∀ᶠ R:ℝ in atTop, ∀ T:ℝ,
      let D := twoEndTruncation c d R T
      ∀ (F Z:M→ℝ) (a:ℝ), ContMDiffOn (𝓡∂ 3) 𝓘(ℝ,ℝ) 1 F D →
        (∀ p∈D,p∉interior D → F p=0 ∧ Z p=0) → (∀ p∈D,|τ*F p|≤B) →
        SolvesFirstTrace D data F Z a scale τ hs →
        ∀ x : SpatialPoint, ‖x‖=R →
          let p := c.chart.symm x
          data.tangentNorm p (truncationGradient data D F p) ≤ A*R^(-(1+β))/τ ∧
          -ε/2<truncationHeight data D F Z scale hs p ∧ truncationHeight data D F Z scale hs p≤0 := by
  obtain ⟨r,hr,hbr,C,hC,est⟩ := two_end_capillary_power_annulus c d data hdis base rate β B hrate hβ hβ₁ hB ht hsr hdec hK
  have hI := (local_AF_radial_limits c data base rate hrate ht hdec).1.norm.eventually_lt_const
    (show ‖(1:CovariantTensor)‖<2 by norm_num)
  obtain ⟨S,hS,hout⟩ := mem_cocompact.mp hI
  obtain ⟨rI,hrI,rIbound⟩ := hS.isBounded.exists_pos_norm_le
  let A := 5*C*β
  refine ⟨A,by dsimp [A];positivity,?_⟩
  intro scale ε τ hs hε hτ
  filter_upwards [eventually_outer_height_margin scale ε A β τ hs hε (by linarith) hτ,
    eventually_gt_atTop (2*r),eventually_gt_atTop rI] with R hm hR hi
  intro T D F Z a hF hface hcap heq x hx p
  have hRp : 0<R := by linarith
  have hxt : x∈c.chart.target := ht _ (by linarith)
  have him := end_cut_isImage c d hdis R T
  have hxD : p∈D := by
    apply (him (c.chart.map_target hxt)).mp
    simpa [c.chart.right_inv hxt] using hx.le
  have hnD : p∉interior D := by
    intro h
    have hc := (him.interior (c.chart.map_target hxt)).mpr h
    rw [interior_closedBall _ hRp.ne',mem_ball,dist_zero_right,c.chart.right_inv hxt,hx] at hc
    exact (lt_irrefl _ hc)
  have shell_in (y) (hy:y∈outerShell R) : c.chart.symm y∈D := by
    have hy' := ht y (by linarith only [hy.1,hR,hbr])
    apply (him (c.chart.map_target hy')).mp
    simpa [c.chart.right_inv hy'] using hy.2
  let L := (mvfderivWithin (I:=𝓡∂ 3) F D p).comp (c.inverseDifferential x)
  have hder : HasFDerivWithinAt (F∘c.chart.symm) L (outerShell R) x := by
    have hp := (hF _ hxD).mdifferentiableWithinAt (by norm_num)
    have hc := c.chart_differentiable.mdifferentiableAt_symm hxt
    exact (hp.hasMFDerivWithinAt.comp x hc.hasMFDerivAt.hasMFDerivWithinAt shell_in).hasFDerivWithinAt
  have decay := est R T hR.le F Z a scale τ hs hτ hF.continuousOn (fun p hp hn => (hface p hp hn).1) hcap heq
  have hd := square_shell_power_derivative R C β hRp hC.le hβ (fun y => τ*F (c.chart.symm y)) x hx (τ • L)
    (hder.const_mul τ) (fun y hy => decay y (by linarith only [hy.1,hR]) hy.2)
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos hτ] at hd
  let j:Input := (Z p,0,fun i => L (spatialDirection i),0)
  let G := (c.metricInCoordinates data x)⁻¹
  have hinv := (hout (show x∉S from fun h => by linarith only [rIbound x h,hx,hi])).le
  have hg (i k:SpatialIndex) : |G i k|≤2 := by
    exact (Matrix.norm_le_iff (by norm_num : (0:ℝ)≤2)).mp hinv i k
  have hj := sqrt_slopeNormSq_le_five_norm G j L hg (fun _ => rfl)
  have hq : Real.sqrt (slopeNormSq G j) ≤ A*R^(-(1+β))/τ := by
    apply (le_div_iff₀ hτ).mpr
    calc _ ≤ (5*‖L‖)*τ := mul_le_mul_of_nonneg_right hj hτ.le
         _ = 5*(τ*‖L‖) := by ring
         _ ≤ 5*(C*β*R^(-(1+β))) := mul_le_mul_of_nonneg_left hd (by norm_num)
         _ = _ := by dsimp [A]; ring
  have heights := hm G j (hface p hxD hnD).2 hq
  have norm_id := truncationGradient_norm_in_coordinates c data D F x hxt
  change data.tangentNorm p (truncationGradient data D F p) = Real.sqrt (slopeNormSq G j) at norm_id
  unfold truncationHeight
  rw [norm_id]
  exact ⟨hq,heights⟩

end JSPPenrose.FixedProfileJet
