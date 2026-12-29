import CriticalFK.P282Dilate
import CriticalFK.P285State
import CriticalFK.P287Mass
import MoT.S34J1B
import MoT.S13VK

/-! P290, 3: an exactly invariant Borel set of good beads; functions of the state as Borel functions of the surface. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical

namespace CriticalFK.P290
open CriticalFK.S41

/-- The field in the dilated chart. -/
abbrev dil (γ a : ℝ) (h : HField) : HField := chg γ hWin (mulChart (a : ℂ)) h

theorem dil_dil (γ : ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (h : HField) : dil γ b (dil γ a h) = dil γ (a * b) h := by
  unfold dil
  rw [S05M4.chg_mul_mul γ (conf_mul_half ha) (conf_mul_half hb), ← Complex.ofReal_mul]

theorem dil_one (γ : ℝ) (h : HField) : dil γ 1 h = h := by
  have := S05M4.chg_mul_mul γ (conf_mul_half one_pos) (conf_mul_half one_pos) h
  unfold dil
  have e : mulChart ((1 : ℝ) : ℂ) = id := by funext z; simp [mulChart]
  rw [e]; exact chg_id γ h

theorem dil_inv (γ : ℝ) {a : ℝ} (ha : 0 < a) (h : HField) : dil γ a⁻¹ (dil γ a h) = h := by
  rw [dil_dil γ ha (inv_pos.2 ha), mul_inv_cancel₀ ha.ne', dil_one]

/-- A set of surfaces. -/
def Inv (γ : ℝ) (A : Set HField) : Prop := ∀ a : ℝ, 0 < a → ∀ h, dil γ a h ∈ A ↔ h ∈ A

/-- An invariant property which holds almost everywhere holds on an invariant Borel set of full measure. -/
theorem exists_inv (γ : ℝ) {p : HField → Prop} (h1 : ∀ a : ℝ, 0 < a → ∀ h, p (dil γ a h) ↔ p h)
    {μ : Measure HField} [SFinite μ] (H : ∀ᵐ h ∂μ, p h) :
    ∃ N : Set HField, MeasurableSet N ∧ (∀ h ∈ N, p h) ∧ (∀ᵐ h ∂μ, h ∈ N) ∧ Inv γ N := by
  obtain ⟨A, a1, a2, a3, a4⟩ := S34J1.exists_inv (ν := (volume : Measure ℝ)) (S13K.measurable_dil γ) H
    fun h g => h1 _ (Real.exp_pos _) h
  have b1 : ∀ a : ℝ, 0 < a → ∀ h ∈ A, dil γ a h ∈ A := fun a ha =>
    a4 _ (fun g => g + Real.log a) (measurePreserving_add_right volume (Real.log a)).quasiMeasurePreserving fun h g => by
      show dil γ (Real.exp g) (dil γ a h) = dil γ (Real.exp (g + Real.log a)) h
      rw [dil_dil γ ha (Real.exp_pos _), Real.exp_add, Real.exp_log ha, mul_comm]
  refine ⟨A, a1, a2, a3, fun a ha h => ⟨fun k => ?_, b1 a ha h⟩⟩
  have := b1 a⁻¹ (inv_pos.2 ha) _ k
  rwa [dil_inv γ ha] at this

theorem dilRule_inv {γ : ℝ} {h : HField} (H : P282.Dil γ h) {a : ℝ} (ha : 0 < a) : P282.Dil γ (dil γ a h) := fun b hb => by
  show lenM γ (dil γ b (dil γ a h)) = _
  rw [dil_dil γ ha hb, H _ (mul_pos ha hb), H a ha, Measure.map_map (measurable_const_mul _) (measurable_const_mul _)]
  congr 1; funext x; show (a * b)⁻¹ * x = b⁻¹ * (a⁻¹ * x); rw [mul_inv]; ring

theorem len_dil {γ : ℝ} {h : HField} (H : P282.Dil γ h) {a : ℝ} (ha : 0 < a) (s : Side) : len γ s (dil γ a h) = len γ s h := by
  have hs : MeasurableSet s.ray := (Lib.N6_4.isOpen_ray s).measurableSet
  unfold len
  rw [H a ha, Measure.map_apply (measurable_const_mul _) hs]
  congr 1; ext x
  have := inv_pos.2 ha
  show 0 < s.sign * (a⁻¹ * x) ↔ 0 < s.sign * x
  rw [show s.sign * (a⁻¹ * x) = a⁻¹ * (s.sign * x) by ring]
  exact mul_pos_iff_of_pos_left this

/-- What is required of one bead. -/
def Reg (γ : ℝ) (h : HField) : Prop := P282.Dil γ h ∧ P285.Good γ h

theorem reg_dil {γ : ℝ} {a : ℝ} (ha : 0 < a) (h : HField) : Reg γ (dil γ a h) ↔ Reg γ h := by
  have key : ∀ (a : ℝ), 0 < a → ∀ h, Reg γ h → Reg γ (dil γ a h) := fun a ha h H =>
    ⟨dilRule_inv H.1 ha, fun s => by rw [len_dil H.1 ha]; exact H.2 s⟩
  refine ⟨fun H => ?_, key a ha h⟩
  have := key a⁻¹ (inv_pos.2 ha) _ H
  rwa [dil_inv γ ha] at this

theorem Reg.mass {γ : ℝ} {h : HField} (H : Reg γ h) : P282.Mass γ h := by
  constructor <;> rw [P285.lenM_univ]
  · exact lt_of_lt_of_le (H.2 .left).1 (self_le_add_right _ _)
  · exact ENNReal.add_lt_top.2 ⟨(H.2 .left).2, (H.2 .right).2⟩

theorem Reg.state_dil {γ : ℝ} (hγ : γ ≤ 2) {h : HField} (H : Reg γ h) {a : ℝ} (ha : 0 < a) : state γ (dil γ a h) = state γ h := by
  unfold state; rw [show canon γ (dil γ a h) = canon γ h from P282.canon_dil hγ H.1 H.mass ha]

/-- **The set of good beads.** `p` is any further invariant property. -/
theorem exists_reg (h1 : Q3_lengths) {W : ℝ → ℝ} (hW : BeadW W) {γ : ℝ} (hγ : Near γ) {p : HField → Prop}
    (hp : ∀ a : ℝ, 0 < a → ∀ h, p (dil γ a h) ↔ p h) (hp' : ∀ᵐ h ∂beadLaw γ (W γ), p h) :
    ∃ N : Set HField, MeasurableSet N ∧ (∀ h ∈ N, Reg γ h ∧ p h) ∧ (∀ᵐ h ∂beadLaw γ (W γ), h ∈ N) ∧ Inv γ N := by
  have hg : ∀ᵐ h ∂beadLaw γ (W γ), P285.Good γ h := by
    have hb : ∀ s, MeasurableSet {h : HField | 0 < len γ s h ∧ len γ s h < ⊤} := fun s =>
      (measurableSet_lt measurable_const (P287.measurable_len γ s)).inter (measurableSet_lt (P287.measurable_len γ s) measurable_const)
    refine (ae_all_iff.2 fun s => ?_ : ∀ᵐ h ∂beadLaw γ (W γ), ∀ s : Side, 0 < len γ s h ∧ len γ s h < ⊤)
    refine (ae_map_iff (aemeasurable_beadOf γ (W γ)) (hb s)).2 ?_
    filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := noise) (ν := S41.heightLaw (wedgeDrift γ (W γ)))).ae
      ((h1 W hW γ hγ s).1.and (P287.ae_shift γ (W γ)))] with q hq
    rw [show q = (q.1, q.2) from rfl, hq.2 q.2, P287.len_shift]
    exact ⟨ENNReal.mul_pos (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne' hq.1.1.ne', ENNReal.mul_lt_top ENNReal.ofReal_lt_top hq.1.2⟩
  have hm : ∀ᵐ h ∂beadLaw γ (W γ), P282.Mass γ h := hg.mono fun h H => by
    constructor <;> rw [P285.lenM_univ]
    · exact lt_of_lt_of_le (H .left).1 (self_le_add_right _ _)
    · exact ENNReal.add_lt_top.2 ⟨(H .left).2, (H .right).2⟩
  have hd := P282.ae_dil (W γ) ⟨(Real.sqrt_nonneg 3).trans_lt hγ.1, hγ.2⟩ hm
  refine exists_inv γ (p := fun h => Reg γ h ∧ p h) (fun a ha h => and_congr (reg_dil ha h) (hp a ha h)) ?_
  filter_upwards [hd, hg, hp'] with h a b c using ⟨⟨a, b⟩, c⟩

/-! ## Functions of the surface -/

/-- An invariant function of the field as a function of the surface. -/
def bfun (γ : ℝ) (G : HField → ℝ≥0∞) (H : ∀ a : ℝ, 0 < a → ∀ h, G (dil γ a h) = G h) : Bead γ → ℝ≥0∞ :=
  Quot.lift (fun p => G p.1) (by rintro p _ ⟨a, ha, rfl⟩; exact (H a ha p.1).symm)

theorem bfun_of {γ : ℝ} {G : HField → ℝ≥0∞} (H : ∀ a : ℝ, 0 < a → ∀ h, G (dil γ a h) = G h) (h : HField) :
    bfun γ G H (Bead.of γ h) = G h := rfl

theorem measurable_bfun {γ : ℝ} {G : HField → ℝ≥0∞} (H : ∀ a : ℝ, 0 < a → ∀ h, G (dil γ a h) = G h) (hG : Measurable G) :
    Measurable (bfun γ G H) := fun _ hs => (hG.comp measurable_fst) hs

/-- `g` on the good set `N`, the value `e` elsewhere. -/
def onN (N : Set HField) (g : HField → ℝ≥0∞) (e : ℝ≥0∞) (h : HField) : ℝ≥0∞ := if h ∈ N then g h else e

theorem onN_inv {γ : ℝ} {N : Set HField} (hN : Inv γ N) {g : HField → ℝ≥0∞} (hg : ∀ h ∈ N, ∀ a : ℝ, 0 < a → g (dil γ a h) = g h) (e : ℝ≥0∞)
    (a : ℝ) (ha : 0 < a) (h : HField) : onN N g e (dil γ a h) = onN N g e h := by
  unfold onN
  by_cases h0 : h ∈ N
  · rw [ite_eq_left h0, ite_eq_left ((hN a ha h).2 h0), hg h h0 a ha]
  · rw [ite_eq_right h0, ite_eq_right fun k => h0 ((hN a ha h).1 k)]

theorem measurable_onN {N : Set HField} (hN : MeasurableSet N) {g : HField → ℝ≥0∞} (hg : Measurable g) (e : ℝ≥0∞) : Measurable (onN N g e) :=
  Measurable.ite hN hg measurable_const

/-- Functions of the state on `N`. -/
theorem measurable_state_on {γ : ℝ} {N : Set HField} (hN : MeasurableSet N) (hr : ∀ h ∈ N, Reg γ h) {g : S04.DiskState → ℝ≥0∞} (hg : Measurable g)
    (e : ℝ≥0∞) : Measurable (onN N (fun h => g (state γ h)) e) := by
  have : onN N (fun h => g (state γ h)) e = onN N (fun h => g (P285.st γ h)) e := by
    funext h; unfold onN
    split_ifs with h0
    · show g (state γ h) = g (P285.st γ h)
      rw [P285.state_eq_st (hr h h0).2]
    · rfl
  rw [this]
  exact measurable_onN hN (hg.comp (P285.measurable_st γ)) e

/-- Two functions on `N` as one property of the surface: the exceptional value `⊤`. -/
theorem onN_top {N : Set HField} {g : HField → ℝ≥0∞} {h : HField} (H : onN N g ⊤ h ≠ ⊤) : h ∈ N := by
  by_contra k; exact H (by unfold onN; rw [ite_eq_right k])

end CriticalFK.P290
