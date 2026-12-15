module
public import JSPPenrose.GlobalInitialData
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import JSPPenrose.MassArea
public import Mathlib.Analysis.Calculus.Gradient.Basic

@[expose] public section
noncomputable section
namespace JSPPenrose.SchwarzschildGraph
open Set Topology
open scoped Topology InnerProductSpace Gradient

abbrev SpaceTime := SpatialPoint × ℝ

/-- Schwarzschild static isotropic coordinates on the strict exterior. -/
def exterior (m : ℝ) : Set SpatialPoint := {x | m/2 < ‖x‖}
def phi (m : ℝ) (x : SpatialPoint) := 1 + m / (2*‖x‖)
def spatialFactor (m : ℝ) (x : SpatialPoint) := (phi m x)^4
def lapseSq (m : ℝ) (x : SpatialPoint) := ((1 - m/(2*‖x‖)) / phi m x)^2
def arealRadius (m : ℝ) (x : SpatialPoint) := ‖x‖*(phi m x)^2

theorem exterior_parameters {m : ℝ} (hm : 0 < m) {x : SpatialPoint} (hx : x ∈ exterior m) :
    0 < spatialFactor m x ∧ 0 < lapseSq m x ∧
    2*m < arealRadius m x ∧ lapseSq m x = 1 - 2*m / arealRadius m x := by
  change m/2 < ‖x‖ at hx
  have hr : 0 < ‖x‖ := by linarith
  have ht : 0 < m/(2*‖x‖) := by positivity
  have ht' : m/(2*‖x‖) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have hφ : 0 < phi m x := by dsimp [phi]; linarith
  have hx' : 0 < 1-m/(2*‖x‖) := by linarith
  have hid : arealRadius m x - 2*m = ‖x‖*(1-m/(2*‖x‖))^2 := by
    dsimp [arealRadius,phi]; field_simp; ring
  refine ⟨pow_pos hφ _,sq_pos_of_pos (div_pos hx' hφ),?_,?_⟩
  · have hp := mul_pos hr (sq_pos_of_pos hx')
    linarith
  · dsimp [lapseSq,arealRadius,phi]
    field_simp
    ring

def metric (m : ℝ) (x : SpatialPoint) (V W : SpaceTime) : ℝ :=
  spatialFactor m x * ⟪V.1,W.1⟫_ℝ - lapseSq m x * V.2 * W.2

def graph (H : SpatialPoint → ℝ) (x : SpatialPoint) : SpaceTime := (x,H x)
def tangent (H : SpatialPoint → ℝ) (x v : SpatialPoint) : SpaceTime := (v, fderiv ℝ H x v)

theorem graph_derivative {H : SpatialPoint → ℝ} {x : SpatialPoint}
    (hH : DifferentiableAt ℝ H x) (v : SpatialPoint) :
    fderiv ℝ (graph H) x v = tangent H x v := by
  exact congrArg (fun L : SpatialPoint →L[ℝ] SpaceTime => L v)
    ((hasFDerivAt_id x).prodMk hH.hasFDerivAt).fderiv

theorem graph_embeds_on_exterior {m : ℝ} {H : SpatialPoint → ℝ}
    (hH : ContinuousOn H (exterior m)) :
    IsEmbedding (fun x : exterior m => graph H x.val) := by
  have h := isEmbedding_graph (continuousOn_iff_continuous_domRestrict.mp hH)
  exact (IsEmbedding.subtypeVal.prodMap (IsEmbedding.id (X := ℝ))).comp h

/-- W is the numerator of the graph cone in isotropic coordinates.
The inverse-metric norm is |dH|²_h=|∇H|²/spatialFactor. -/
def cone (m : ℝ) (H : SpatialPoint → ℝ) (x : SpatialPoint) :=
  spatialFactor m x - lapseSq m x * ‖gradient H x‖^2

theorem graph_metric {H : SpatialPoint → ℝ} {x : SpatialPoint} (hH : DifferentiableAt ℝ H x)
    (m : ℝ) (v w : SpatialPoint) :
    metric m x (fderiv ℝ (graph H) x v) (fderiv ℝ (graph H) x w) =
      spatialFactor m x * ⟪v,w⟫_ℝ - lapseSq m x * fderiv ℝ H x v * fderiv ℝ H x w := by
  rw [graph_derivative hH,graph_derivative hH]; rfl

theorem spacelike_iff_cone {m : ℝ} (hm : 0 < m) {x : SpatialPoint} (hx : x ∈ exterior m)
    (H : SpatialPoint → ℝ) :
    (∀ v : SpatialPoint, v ≠ 0 → 0 < metric m x (tangent H x v) (tangent H x v)) ↔
      0 < cone m H x := by
  let p := gradient H x
  obtain ⟨hB,hN,_,_⟩ := exterior_parameters hm hx
  have he (v : SpatialPoint) : metric m x (tangent H x v) (tangent H x v) =
      spatialFactor m x*‖v‖^2 - lapseSq m x*⟪p,v⟫_ℝ^2 := by
    simp [metric,tangent,p,inner_gradient_left,pow_two,mul_assoc]
  constructor
  · intro h
    by_cases hp : p = 0
    · change 0 < spatialFactor m x - lapseSq m x * ‖p‖^2
      simpa [hp] using hB
    · have hv := h p hp
      rw [he,real_inner_self_eq_norm_sq] at hv
      have hh : 0 < (spatialFactor m x - lapseSq m x*‖p‖^2)*‖p‖^2 := by nlinarith only [hv]
      exact (mul_pos_iff_of_pos_right (sq_pos_of_pos (norm_pos_iff.mpr hp))).mp hh
  · intro h v hv
    rw [he]
    have hab := abs_real_inner_le_norm p v
    have hs : ⟪p,v⟫_ℝ^2 ≤ (‖p‖*‖v‖)^2 := (sq_le_sq).mpr (by rwa [abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))])
    have hle := mul_le_mul_of_nonneg_left hs hN.le
    have hpos := mul_pos h (sq_pos_of_pos (norm_pos_iff.mpr hv))
    change 0 < (spatialFactor m x - lapseSq m x * ‖p‖^2)*‖v‖^2 at hpos
    nlinarith only [hle,hpos]

def rawNormal (m : ℝ) (H : SpatialPoint → ℝ) (x : SpatialPoint) : SpaceTime :=
  ((lapseSq m x / spatialFactor m x) • gradient H x, 1)
def normalScale (m : ℝ) (H : SpatialPoint → ℝ) (x : SpatialPoint) :=
  (Real.sqrt (lapseSq m x * cone m H x / spatialFactor m x))⁻¹
def unitNormal (m : ℝ) (H : SpatialPoint → ℝ) (x : SpatialPoint) :=
  normalScale m H x • rawNormal m H x

theorem future_unit_normal {m : ℝ} (hm : 0 < m) {H : SpatialPoint → ℝ} {x : SpatialPoint}
    (hx : x ∈ exterior m) (hc : 0 < cone m H x) :
    0 < (unitNormal m H x).2 ∧ metric m x (unitNormal m H x) (unitNormal m H x) = -1 ∧
    ∀ v, metric m x (unitNormal m H x) (tangent H x v) = 0 := by
  obtain ⟨hB,hN,_,_⟩ := exterior_parameters hm hx
  let q := lapseSq m x * cone m H x / spatialFactor m x
  have hq : 0 < q := div_pos (mul_pos hN hc) hB
  have hsq := Real.sq_sqrt hq.le
  have hnorm : (normalScale m H x)^2 * q = 1 := by
    change (Real.sqrt q)⁻¹ ^2 * q = 1
    rw [inv_pow,hsq,inv_mul_cancel₀ hq.ne']
  refine ⟨?_,?_,?_⟩
  · change 0 < normalScale m H x * 1
    exact mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr hq)) zero_lt_one
  · change spatialFactor m x * ⟪normalScale m H x • ((lapseSq m x / spatialFactor m x) • gradient H x),
        normalScale m H x • ((lapseSq m x / spatialFactor m x) • gradient H x)⟫_ℝ -
        lapseSq m x * (normalScale m H x * 1) * (normalScale m H x * 1) = -1
    simp only [real_inner_smul_left,real_inner_smul_right,mul_one]
    rw [real_inner_self_eq_norm_sq]
    calc _ = -((normalScale m H x)^2*q) := by dsimp [q,cone]; field_simp; ring
         _ = -1 := by rw [hnorm]
  · intro v
    change spatialFactor m x * ⟪normalScale m H x • ((lapseSq m x / spatialFactor m x) • gradient H x),v⟫_ℝ -
        lapseSq m x * (normalScale m H x * 1) * fderiv ℝ H x v = 0
    simp only [real_inner_smul_left,inner_gradient_left,mul_one]; field_simp; ring

end JSPPenrose.SchwarzschildGraph
