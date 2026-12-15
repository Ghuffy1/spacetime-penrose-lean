module

public import TensorPathTrace
public import ProfileEstimates.UniformInteriorPenalty
public import ProfileEstimates.TruncationHeightComparison

/-! Strict height separation on a compact Dirichlet truncation of the prepared manifold. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace JSPPenrose.FixedProfileJet

open Set Manifold SmoothCoordinateChart CoupledWarp
open scoped ContDiff Topology Manifold Matrix.Norms.Elementwise
variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M]

/-- On a fixed compact truncation, choose the penalty coefficient before the
fields, homotopy, capillarity and scale. The classical first equation supplies
its own capillary budget. The only height information on the outer faces needed
here is their separate radial estimate. -/
theorem fixed_truncation_strict_height (D : Set M) (data : SmoothInitialData M)
    (hD : IsCompact D) (huniq : UniqueMDiffOn (𝓡∂ 3) D) (hint : D ⊆ (𝓡∂ 3).interior M)
    (S : Set M) (hS : IsCompact S) (hsupp : ∀ p ∉ S, data.secondFundamentalForm p = 0)
    (ρ P₀ P₁ : M → ℝ) (hρ : Continuous ρ) (h₀ : Continuous P₀) (h₁ : Continuous P₁)
    (p₀ : ∀ p, 0<P₀ p) (p₁ : ∀ p, 0<P₁ p) :
    ∃ k> (0:ℝ), ∀ scale ε : ℝ, ∀ hs : 0<scale, 0<ε →
    ∀ penalty : ℝ→ℝ, Continuous penalty → penalty 0=1 →
    ∃ lower∈Ioo (-ε) 0, ∀ (s δ τ : ℝ), 0≤s → s<4 → δ≤1/8 → 0<τ →
      ∀ F Z : M → ℝ, ContMDiffOn (𝓡∂ 3) 𝓘(ℝ,ℝ) 2 F D → ContMDiffOn (𝓡∂ 3) 𝓘(ℝ,ℝ) 1 Z D →
      (∀ p ∈ D \ interior D, F p=0) →
      let d := ProfileHomotopy.dataAt data s
      EqOn (intrinsicFirstTrace d F Z 1 scale hs) (fun p => τ*F p) (interior D) →
      InteriorScalarBalance D d F Z scale s δ τ ε (2*(k*(1+scale))) hs ρ P₀ P₁ penalty →
      let H := truncationHeight data D F Z scale hs
      (∀ p∈D, -ε ≤ H p) → (∀ p∈D \ interior D, -ε/2 ≤ H p) →
      ∀ p∈D, lower≤H p := by
  obtain ⟨B,hB,N,hN,hK⟩ := exists_weighted_compact_tensor_bounds data S hS hsupp P₀ h₀ p₀
  obtain ⟨_,_,_,_,R,hR,hgeom⟩ := exists_compact_normal_background_bounds data D hD
  obtain ⟨A,hA⟩ := hD.exists_bound_of_continuousOn ((hρ.div h₀ (fun p => (p₀ p).ne')).continuousOn)
  have hTr : Continuous (data.intrinsicTrace data.secondFundamentalForm) := continuous_iff_continuousAt.mpr
    (fun _ => (data.intrinsicTrace_smoothAt data.tensor_smooth.contMDiffAt).continuousAt)
  obtain ⟨cap,hcap⟩ := hD.exists_bound_of_continuousOn hTr.continuousOn
  let C := max 0 cap
  have hC : 0≤C := le_max_left _ _
  obtain ⟨J,hJ⟩ := hD.exists_bound_of_continuousOn (h₁.inv₀ (fun p => (p₁ p).ne')).continuousOn
  let n := max 1 J
  have hn : 0<n := zero_lt_one.trans_le (le_max_left _ _)
  have hpweight (p : M) (hp : p∈D) : 1 ≤ n*P₁ p := by
    have hn' : (P₁ p)⁻¹ ≤ n := by
      have he := hJ p hp
      simpa only [Pi.inv_apply,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (p₁ p))] using
        he.trans (le_max_right 1 J)
    simpa only [inv_mul_cancel₀ (p₁ p).ne'] using mul_le_mul_of_nonneg_right hn' (p₁ p).le
  let k := 1 + max (max (max 0 A + 27*B + 6*N) (2*B)) ((C ^ 2/8+R)*n)
  have hk₀ : max 0 A + 27*B + 6*N < k :=
    lt_of_le_of_lt ((le_max_left _ _).trans (le_max_left _ _)) (by dsimp [k]; linarith)
  have hkB : 2*B ≤ k := (le_max_right _ _).trans ((le_max_left _ _).trans (by dsimp [k]; linarith))
  have hkR : (C ^ 2/8+R)*n ≤ k := (le_max_right _ _).trans (by dsimp [k]; linarith)
  have hk : 0<k := by linarith only [hk₀,le_max_left (0:ℝ) A,hB,hN]
  refine ⟨k,hk,?_⟩
  intro scale ε hs hε penalty hp hp0
  obtain ⟨low,hlow,hband⟩ := uniform_height_band_from_boundary (M:=M) scale ε hs hε penalty hp hp0
  refine ⟨low,hlow,?_⟩
  intro s δ τ hs₀ hs₄ hδ hτ F Z hF hZ hDir d htrace hweak H hfloor houter
  have hd (p : M) (hm : p∈D) (hnI : p∉interior D ∩ (𝓡∂ 3).interior M) : F p=0 :=
    hDir p ⟨hm,fun hi => hnI ⟨hi,hint hm⟩⟩
  have hF₁ := hF.of_le (show (1:ℕ∞ω)≤2 by norm_num)
  have hfirst := solves_first_trace_of_prepared_intrinsic_equation D data F Z (ProfileHomotopy.tensorFactor s) scale τ hs hF htrace
  have ha : |ProfileHomotopy.tensorFactor s|≤1 := by
    rw [abs_of_nonneg (ProfileHomotopy.tensorFactor_nonneg s)]
    exact ProfileHomotopy.tensorFactor_le_one s
  have hcapF (p : M) (hm : p∈D) : |τ*F p| ≤ C := by
    have h := classical_capillary_bound D data F Z _ scale τ C hs hτ hC
      (fun q hq => (hcap q hq).trans (le_max_right _ _)) hD hF.continuousOn hd hfirst p hm
    exact h.trans ((mul_le_mul_of_nonneg_right ha hC).trans_eq (one_mul _))
  apply hband D data F Z H s δ τ (k*(1+scale)) hs₀ hs₄ hδ hτ (by positivity)
    hD hF hZ hd ρ P₀ P₁ hρ h₀ h₁ (fun p _ => ⟨(p₀ p).le,(p₁ p).le⟩) htrace hweak
    (truncationHeight_continuousOn data D F Z scale hs huniq hF₁ hZ.continuousOn)
    (fun q hq => truncationHeight_eq_interior data D F Z scale hs hq.1) hfloor
    (fun q hq hnI => houter q ⟨hq,fun hi => hnI ⟨hi,hint hq⟩⟩)
  intro c x hx hq hg hnormal
  let q := c.chart.symm x
  obtain ⟨htensor,hpartial⟩ := hK c x hx hg hnormal (ProfileHomotopy.tensorFactor s) ha
  obtain ⟨_,_,hRic⟩ := hgeom c x hx hq hg hnormal
  have hratio : ρ q ≤ max 0 A * P₀ q := (div_le_iff₀ (p₀ q)).mp
    ((le_abs_self _).trans ((hA q hq).trans (le_max_right _ _)))
  refine ⟨N*P₀ q,?_,?_,?_⟩
  · rw [coordinate_tensor_of_homotopy]
    exact hpartial
  · rw [coordinate_tensor_of_homotopy]
    calc
      _ ≤ (max 0 A + (27+2*scale)*B + 6*N)*P₀ q := by
        calc
          _ ≤ max 0 A*P₀ q + (27+2*scale)*(B*P₀ q)+6*(N*P₀ q) :=
            add_le_add (add_le_add hratio (mul_le_mul_of_nonneg_left htensor
              (show (0:ℝ)≤27+2*scale by positivity))) le_rfl
          _ = _ := by ring
      _ < (k*(1+scale))*P₀ q := mul_lt_mul_of_pos_right (by
        nlinarith only [hk₀,mul_le_mul_of_nonneg_right hkB hs.le]) (p₀ q)
  · have hsquare : (τ*F q)^2 ≤ C ^ 2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hcapF q hq) 2
    have habs := (neg_le_abs (coordinateRicci (c.metricInCoordinates data) x 0 0)).trans (hRic 0)
    have hw := hpweight q hq
    have hcommon : (C ^ 2/8+R)≤k*P₁ q := by
      calc _ ≤ (C ^ 2/8+R)*(n*P₁ q) := le_mul_of_one_le_right (by positivity) hw
           _ ≤ k*P₁ q := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hkR (p₁ q).le
    have hpart : scale*(τ*F q)^2/8-coordinateRicci (c.metricInCoordinates data) x 0 0
        ≤ (1+scale)*(C ^ 2/8+R) := by
      nlinarith only [habs,mul_le_mul_of_nonneg_left hsquare hs.le,sq_nonneg C,mul_nonneg hs.le hR.le]
    exact hpart.trans ((mul_le_mul_of_nonneg_left hcommon (by positivity)).trans_eq (by ring))

end JSPPenrose.FixedProfileJet
#print axioms JSPPenrose.FixedProfileJet.fixed_truncation_strict_height

