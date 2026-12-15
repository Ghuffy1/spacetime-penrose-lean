import JSPPenrose.LinearInteriorSmooth

/-! A compact smooth extension for the zeroth order term of a spatial operator. -/
noncomputable section
namespace JSPPenrose.BrayHalf.Spectrum
open Filter MeasureTheory Metric Set
open scoped Topology ContDiff NNReal ENNReal RealInnerProductSpace Matrix.Norms.Elementwise
open EllipticPdes.Sobolev EllipticPdes.Regularity EllipticPdes.Embedding
open InteriorSobolevAlgebra
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

theorem potential_extension (function : SpatialPoint → ℝ)
    (compact domain : Set SpatialPoint) (hcompact : IsCompact compact)
    (hopen : IsOpen domain) (hsubset : compact ⊆ domain)
    (hsmooth : ∀ point ∈ domain, ContDiffAt ℝ ∞ function point) :
    ∃ (extension : SpatialPoint → ℝ) (bounds : ℕ → ℝ),
      ContDiff ℝ ∞ extension ∧ HasCompactSupport extension ∧
      EqOn extension function compact ∧ (∀ order, 0 ≤ bounds order) ∧
      ∀ order point, ‖iteratedFDeriv ℝ order extension point‖ ≤ bounds order := by
  obtain ⟨cutoff, hcutoff, hsupport, hsupportDomain, hone, _⟩ :=
    Elliptic.exists_smooth_cutoff_one_on_compact hcompact hopen hsubset
  let extension := fun point => cutoff point * function point
  have hextension : ContDiff ℝ ∞ extension := by
    rw [contDiff_iff_contDiffAt]
    intro point
    by_cases hpoint : point ∈ tsupport cutoff
    · exact hcutoff.contDiffAt.mul (hsmooth point (hsupportDomain hpoint))
    · have hzero := notMem_tsupport_iff_eventuallyEq.mp hpoint
      apply (contDiffAt_const : ContDiffAt ℝ ∞ (fun _ : SpatialPoint => (0 : ℝ)) point).congr_of_eventuallyEq
      filter_upwards [hzero] with other hother
      change cutoff other * function other = 0
      rw [hother, Pi.zero_apply, zero_mul]
  have hextensionSupport : HasCompactSupport extension := hsupport.mul_right
  have hbounds : ∀ order : ℕ, ∃ bound : ℝ, 0 ≤ bound ∧
      ∀ point, ‖iteratedFDeriv ℝ order extension point‖ ≤ bound := by
    intro order
    obtain ⟨bound, hnonnegative, hbound⟩ := hextensionSupport.exists_bound_iteratedFDeriv hextension order
    exact ⟨bound, hnonnegative, fun point => hbound order le_rfl point⟩
  choose bounds hnonnegative hbound using hbounds
  refine ⟨extension, bounds, hextension, hextensionSupport, ?_, hnonnegative, hbound⟩
  intro point hpoint
  change cutoff point * function point = function point
  rw [hone point hpoint, one_mul]

def operatorWithPotential (principal : FullEllipticOp 3) (q : SpatialPoint → ℝ)
    (hq : ContDiff ℝ ∞ q) (b : ℕ → ℝ) (hb : ∀ i, 0 ≤ b i)
    (hl : ∀ i x, ‖iteratedFDeriv ℝ i q x‖ ≤ b i) : FullEllipticOp 3 where
  toEllipticCoeff := principal.toEllipticCoeff
  b _ _ := 0
  c := q
  Bsup := 0
  Csup := b 0
  Bsup_nonneg := le_rfl
  Csup_nonneg := hb _
  b_meas _ := measurable_const
  c_meas := hq.continuous.measurable
  b_bdd _ := Eventually.of_forall fun x => by simp
  c_bdd := Eventually.of_forall fun x => by
    simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hl 0 x

def smooth_potential (principal : FullEllipticOp 3) (q : SpatialPoint → ℝ)
    (hq : ContDiff ℝ ∞ q) (b : ℕ → ℝ) (hb : ∀ i, 0 ≤ b i)
    (hl : ∀ i x, ‖iteratedFDeriv ℝ i q x‖ ≤ b i) (order : ℕ) :
    IsWkInftyLower (operatorWithPotential principal q hq b hb hl) order :=
  IsWkInftyLower.ofBundles (fun _ => IsWkInfty.const 0 order)
    (IsWkInfty.ofContDiff (hq.of_le (by simp)) hb (fun i _ x => hl i x))

end JSPPenrose.BrayHalf.Spectrum
