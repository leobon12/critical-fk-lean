import CriticalFK.P432Point

/-! P432, part 27: the good surfaces, and `moveEnd` in the chart where the new closing mark is `-1`. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint IGBlueprint.Lib MoT
open IGBlueprint.Lib.N5_3Fin (Good)
open CriticalFK.P431 (mv mv_pt)
open CriticalFK.S41 (len bank chainLen pointAt moveStart moveEnd turnField trunkLaw D2 D3 sideLens)
open CriticalFK.P291 (Nice bank_atom)
open CriticalFK.P430 (nu nu_fine nu_turn nu_atom)
open MoT.S16RB (mul)
open scoped ENNReal NNReal Classical

namespace CriticalFK.P432

variable {G : Set HField}

theorem even_dil (hG : Ok3 G) {a : ℝ} (ha : 0 < a) {h : HField} {c : Curve} (H : P291.Even G (h, c.map (mul (a : ℂ)))) :
    P291.Even G (chg 2 hWin (mulChart (a : ℂ)) h, c) := fun d hd => by
  obtain ⟨-, d', hd', e, -⟩ := dil_cut ha h c hd
  have := H d' hd'
  simp only [(e _).1] at this
  exact this

theorem full_ae (h1 : S41.Q6_law) (hG : Ok3 G) (h2 : ∀ᵐ h ∂D2, h ∈ G) : ∀ᵐ h ∂D2, ∀ᵐ c ∂trunkLaw 2, Full G h c := by
  have k1 := P291.sides_ok hG.inv h1 (P291.trunk_one P434.q3_chain hG.inv hG.three .right) (P291.trunk_one P434.q3_chain hG.inv hG.three .left)
  filter_upwards [fit_ae h1 hG h2, Measure.ae_ae_of_ae_prod k1] with h q1 q2
  filter_upwards [q1, q2] with c r1 r2 using ⟨r1, P291.even_of hG.inv r1.good r2⟩

theorem full_dil (hG : Ok3 G) {a : ℝ} (ha : 0 < a) {h : HField} (H : ∀ᵐ c ∂trunkLaw 2, Full G h c) :
    ∀ᵐ c ∂trunkLaw 2, Full G (chg 2 hWin (mulChart (a : ℂ)) h) c := by
  filter_upwards [trunk_dil ha H, trunk_good] with c k1 k2 using ⟨k1.toFit.dil hG.inv ha k2, even_dil hG ha k1.ev⟩

/-- **The good surfaces.** -/
theorem exists_full (h1 : S41.Q6_law) (hG : Ok3 G) (h2 : ∀ᵐ h ∂D2, h ∈ G) : ∃ A : Set HField, MeasurableSet A ∧ (∀ᵐ h ∂D2, h ∈ A) ∧
    (∀ a : ℝ, 0 < a → ∀ h, chg 2 hWin (mulChart (a : ℂ)) h ∈ A ↔ h ∈ A) ∧ ∀ h ∈ A, h ∈ G ∧ ∀ᵐ c ∂trunkLaw 2, Full G h c :=
  exists_inv_set (p := fun h => h ∈ G ∧ ∀ᵐ c ∂trunkLaw 2, Full G h c) (fun a ha h k => ⟨(hG.inv.dil a ha h).2 k.1, full_dil hG ha k.2⟩)
    (h2.and (full_ae h1 hG h2))

/-! ## The new closing mark -/

theorem bank_nu {h : HField} (H : h ∈ P430.Fine) (s : Side) {B : Set ℝ} (hB : B ⊆ Ioi 0) (mB : MeasurableSet B) :
    bank 2 h s B = nu h ((fun y => s.sign * y) ⁻¹' B) := by
  unfold S41.bank S41.lenM
  have ms : Measurable fun y : ℝ => s.sign * y := measurable_const.mul measurable_id
  rw [Measure.restrict_eq_self _ hB, ← nu_fine H]
  exact Measure.map_apply ms mB

/-- The point of the turned surface. -/
theorem turn_point {k : HField} (H : k ∈ P430.Fine) (H' : turnField 2 k ∈ P430.Fine) (N : Nice k) (N' : Nice (turnField 2 k)) (hf : len 2 .left k < ⊤)
    (hf' : len 2 .right (turnField 2 k) < ⊤) {x : ℝ} (hx : 0 < x) :
    pointAt 2 .right ((len 2 .left k).toReal - (bank 2 k .left (Ioc 0 x)).toReal) (turnField 2 k) = x⁻¹ := by
  have mi : Measurable fun y : ℝ => -y⁻¹ := measurable_inv.neg
  have hx' := inv_pos.2 hx
  have e1 : bank 2 (turnField 2 k) .right (Ioc 0 x⁻¹) = bank 2 k .left (Ici x) := by
    have ms : Measurable fun y : ℝ => Side.right.sign * y := measurable_const.mul measurable_id
    rw [bank_nu H' .right Ioc_subset_Ioi_self measurableSet_Ioc,
      bank_nu H .left (B := Ici x) (fun y (hy : x ≤ y) => show 0 < y from hx.trans_le hy) measurableSet_Ici, nu_turn,
      Measure.map_apply mi (ms measurableSet_Ioc)]
    congr 1
    ext y
    show (0 < (1 : ℝ) * -y⁻¹ ∧ (1 : ℝ) * -y⁻¹ ≤ x⁻¹) ↔ x ≤ (-1 : ℝ) * y
    rw [one_mul, neg_one_mul, ← inv_neg, inv_pos]
    constructor
    · rintro ⟨h1, h2⟩; exact (inv_le_inv₀ h1 hx).1 h2
    · intro h1; exact ⟨hx.trans_le h1, (inv_le_inv₀ (hx.trans_le h1) hx).2 h1⟩
  have e2 : bank 2 k .left (Ici x) = bank 2 k .left (Ioi x) := by
    rw [← Ioi_union_left]
    exact le_antisymm ((measure_union_le _ _).trans (by rw [bank_atom N, add_zero])) (measure_mono subset_union_left)
  have e3 := bank_split k .left hx
  have b1 := (bank_lt N .left hf hx).trans hf
  have b2 : bank 2 k .left (Ioi x) < ⊤ := lt_of_le_of_lt (le_add_self.trans e3.le) hf
  have e4 : (len 2 .left k).toReal - (bank 2 k .left (Ioc 0 x)).toReal = (bank 2 (turnField 2 k) .right (Ioc 0 x⁻¹)).toReal := by
    rw [e1, e2, ← e3, ENNReal.toReal_add b1.ne b2.ne]; ring
  rw [e4, point_of N' .right hf' hx']
  show (1 : ℝ) * x⁻¹ = x⁻¹
  rw [one_mul]

theorem conf_shift (c : ℝ) : Conf (fun z : ℂ => z + (c : ℂ)) hWin hWin :=
  ⟨by fun_prop, fun a _ b _ h => add_right_cancel h, fun z hz => by
    show 0 < (z + (c : ℂ)).im
    rw [Complex.add_im, Complex.ofReal_im, add_zero]; exact hz⟩

/-- **The surface with the new closing mark.** -/
theorem end_eq {k : HField} (H : k ∈ P430.Fine) (H' : turnField 2 k ∈ P430.Fine) (N : Nice k) (N' : Nice (turnField 2 k)) (hf : len 2 .left k < ⊤)
    (hf' : len 2 .right (turnField 2 k) < ⊤) {x : ℝ} (hx : 0 < x) :
    chg 2 hWin (localCoord mv) (chg 2 hWin (mulChart (x : ℂ)) k) = chg 2 hWin (mulChart (x : ℂ)) (moveEnd 2 .left (bank 2 k .left (Ioc 0 x)).toReal k) := by
  have cd : Conf (mulChart (x : ℂ)) hWin hWin := conf_mul_half hx
  have cm : Conf (localCoord mv) hWin hWin := conf_of P431.mv_chart subset_rfl
  have ct := P281.turn_conf
  have e : moveEnd 2 .left (bank 2 k .left (Ioc 0 x)).toReal k =
      chg 2 hWin (fun z : ℂ => -z⁻¹) (chg 2 hWin (fun z : ℂ => z + ((x⁻¹ : ℝ) : ℂ)) (chg 2 hWin (fun z : ℂ => -z⁻¹) k)) := by
    show turnField 2 (moveStart 2 .right ((len 2 .left k).toReal - (bank 2 k .left (Ioc 0 x)).toReal) (turnField 2 k)) = _
    unfold moveStart
    rw [turn_point H H' N N' hf hf' hx]; rfl
  have c1 := conf_shift x⁻¹
  have c2 : Conf ((fun z : ℂ => -z⁻¹) ∘ fun z : ℂ => z + ((x⁻¹ : ℝ) : ℂ)) hWin hWin := ct.comp c1
  have c3 : Conf (((fun z : ℂ => -z⁻¹) ∘ fun z : ℂ => z + ((x⁻¹ : ℝ) : ℂ)) ∘ fun z : ℂ => -z⁻¹) hWin hWin := c2.comp ct
  rw [e, chg_comp 2 cd cm, chg_comp 2 ct c1, chg_comp 2 c2 ct, chg_comp 2 c3 cd]
  refine S03S2.chg_congr' 2 (V := hWin) (fun z hz => ?_) k
  have hz : 0 < z.im := hz
  have h0 : z ≠ 0 := fun e => by rw [e] at hz; simp at hz
  have h1 : z ≠ 1 := fun e => by rw [e] at hz; simp at hz
  have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  have h2 : (1 : ℂ) - z ≠ 0 := sub_ne_zero.2 (Ne.symm h1)
  show (x : ℂ) * value (mv (pt z)) = -(-((x : ℂ) * z)⁻¹ + ((x⁻¹ : ℝ) : ℂ))⁻¹
  rw [mv_pt h1]
  show (x : ℂ) * (z / (1 - z)) = _
  push_cast
  have h3 : -((x : ℂ) * z)⁻¹ + (x : ℂ)⁻¹ = -((1 - z) / (x * z)) := by field_simp; ring
  rw [h3, inv_neg, neg_neg, inv_div]
  field_simp

theorem turn_ae {A : Set HField} (mA : MeasurableSet A) (h : ∀ᵐ h ∂D2, h ∈ A) : ∀ᵐ h ∂D2, turnField 2 h ∈ A := by
  have e := P430.D2_turn
  rw [← e] at h
  exact ae_of_ae_map (P281.meas_turn 2).aemeasurable h

end CriticalFK.P432
