import CriticalFK.P1262LeCam
import CriticalFK.P1262Word
import CriticalFK.P511Plan
import CriticalFK.P162
import CriticalFK.P73Proofs
import CriticalFK.P149CornerLaw
import CriticalFK.P163RawStopping

/-! P1262: uniform tightness of the stopped raw annuli, `P511.Gap2`. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1262
open S08 F14

lemma raw_input : S08.L5_10e := P162.L5_10e_of P73.E3_3_of

/-- The law of a stopped scaled raw word, in the unit `Q`. -/
def wordLaw (U : ℝ≥0) (Q : ℝ) : Measure VectorPath :=
  (rawWordLaw S03.cStar S03.f S03.gTilde ⌊F05.peelingTime Q * (U : ℝ)⌋₊).map
    (scaledWordPath Q (0, 0))

/-- One compact set for all units in finite sets which go to infinity. -/
theorem raw_uniform {B : ℕ → Set ℝ} (hfin : ∀ n, (B n).Finite) (hB1 : ∀ n, ∀ Q ∈ B n, 1 < Q)
    (hBM : ∀ M : ℝ, ∀ᶠ n in atTop, ∀ Q ∈ B n, M ≤ Q) (U : ℝ≥0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ K : Set VectorPath, IsCompact K ∧
      ∀ᶠ n in atTop, ∀ Q ∈ B n, wordLaw U Q Kᶜ ≤ ENNReal.ofReal δ := by
  have h2 := P149.L5_1_of
  have := P163.rawLimit_probability h2 (0, 0)
  have hw : ∀ (φ : ℕ → ℕ), StrictMono φ → ∀ ν : ℕ → Measure VectorPath,
      (∀ k, ν k ∈ wordLaw U '' B (φ k)) →
        S03.WeakLimit ν ((rawLimitLaw (0, 0)).map (stopVector U)) := by
    intro φ hφ ν hν
    choose Q hQ he using hν
    have hT : Tendsto Q atTop atTop := tendsto_atTop.2 fun M =>
      (hφ.tendsto_atTop.eventually (hBM M)).mono fun k hk => hk _ (hQ k)
    have h := P163.raw_stopped_weak raw_input h2 (fun k => hB1 _ _ (hQ k)) hT
      (tendsto_const_nhds (x := ((0, 0) : ℝ × ℝ))) U
    rwa [show ν = fun k => wordLaw U (Q k) from funext fun k => (he k).symm]
  have hp := P162.rawMove_probability (P161.E5_1_of P73.E3_3_of)
  obtain ⟨K, hK, h⟩ := lecam (A := fun n => wordLaw U '' B n) (fun n => (hfin n).image _)
    (by rintro n _ ⟨Q, -, rfl⟩; unfold wordLaw rawWordLaw; infer_instance) hw
    (ENNReal.ofReal_pos.2 (half_pos hδ)) ENNReal.ofReal_ne_top
  refine ⟨K, hK, h.mono fun n hn Q hQ => (hn _ (mem_image_of_mem _ hQ)).trans ?_⟩
  rw [← ENNReal.ofReal_add (half_pos hδ).le (half_pos hδ).le, add_halves]

def unit (r : ℝ) : ℝ := if h : 20 ≤ r then (exists_unit h).choose else 3

lemma unit_spec {r : ℝ} (h : 20 ≤ r) :
    Real.exp 1 ≤ unit r ∧ F05.peelingTime (unit r) = r := by
  rw [unit, dite_eq_left h]; exact (exists_unit h).choose_spec

/-- The probability of a stopped window at one interior base. -/
lemma window_bound {p : ℕ} {r : ℝ} (hr : 20 ≤ r) (t : ℤ) (j : ℕ) (b : Bool) (U : ℝ≥0)
    (h1 : (1 + (U : ℝ)) * r ≤ t) (h2 : (t : ℝ) + (1 + (U : ℝ)) * r ≤ segmentBudget p)
    (K : Set VectorPath) (hK : IsCompact K) :
    P511.prefixReference p {v | stopVector U ((S20.observeTangent (P511.prefixPath v) t r
        ((2 / Real.pi ^ 2) * r * Real.log r)).windows j b) ∉
          (fun q : ℝ × VectorPath => scale q.1 q.2) '' (Icc (-2) 2 ×ˢ K)} ≤
      wordLaw U (unit r) Kᶜ := by
  obtain ⟨hQe, hQr⟩ := unit_spec hr
  set Q := unit r
  have hQ : 1 < Q := lt_of_lt_of_le (by linarith [Real.exp_one_gt_d9]) hQe
  have hr0 : 0 < r := by linarith
  set P := (2 / Real.pi ^ 2) * r * Real.log r
  have hQP : Q ≤ 2 * P := (unit_bounds hQe hQr).1
  have hP : 0 < P := by linarith
  set s := ⌊S20.windowInner j * r⌋ with hs
  have hin : 0 < S20.windowInner j ∧ S20.windowInner j ≤ 1 := by
    unfold S20.windowInner
    exact ⟨by positivity, (div_le_one (by positivity)).2 (by linarith [(j.cast_nonneg : (0:ℝ) ≤ j)])⟩
  have hs0 : (0 : ℝ) ≤ s := by exact_mod_cast Int.floor_nonneg.2 (mul_nonneg hin.1.le hr0.le)
  have hsr : (s : ℝ) ≤ r := (Int.floor_le _).trans (by nlinarith [hin.2])
  set k := ⌊F05.peelingTime Q * (U : ℝ)⌋₊ with hk
  have hkr : (k : ℝ) ≤ r * U := by
    rw [hk, hQr]; exact Nat.floor_le (mul_nonneg hr0.le U.coe_nonneg)
  have hk0 : (0 : ℝ) ≤ k := k.cast_nonneg
  have hT : (k : ℤ) ≤ t + S20.directionSign b * s ∧
      t + S20.directionSign b * s + k ≤ segmentBudget p := by
    constructor <;> rw [← Int.cast_le (R := ℝ)] <;> cases b <;>
      simp only [S20.directionSign, Bool.false_eq_true, ite_true, ite_false] <;> push_cast <;>
      nlinarith
  obtain ⟨σ, hσi, hσ⟩ := exists_letters p b (t + S20.directionSign b * s) k hT.1 hT.2
  have hp := P162.rawMove_probability (P161.E5_1_of P73.E3_3_of)
  have hm : Measurable fun (w : Fin (segmentBudget p) → RawMove) (i : Fin (segmentBudget p)) =>
      moveVec (w i) :=
    measurable_pi_iff.2 fun i => (measurable_of_countable moveVec).comp (measurable_pi_apply i)
  have hc : |(S20.directionSign b : ℝ) * (Q / P)| ≤ 2 := by
    rw [abs_mul, show |(S20.directionSign b : ℝ)| = 1 by cases b <;> simp [S20.directionSign],
      one_mul, abs_of_pos (by positivity), div_le_iff₀ hP]
    exact hQP
  change ((rawWordLaw S03.cStar S03.f S03.gTilde (segmentBudget p)).map
    fun w i => moveVec (w i)) _ ≤ _
  rw [Measure.map_apply hm (Set.to_countable _).measurableSet, wordLaw, ← word_reindex hσi,
    Measure.map_map (P163.measurable_scaledWordPath _ _ _)
      (measurable_pi_iff.2 fun i => measurable_pi_apply _),
    Measure.map_apply ((P163.measurable_scaledWordPath _ _ _).comp
      (measurable_pi_iff.2 fun i => measurable_pi_apply _)) hK.measurableSet.compl]
  refine measure_mono fun w hw hwK => hw ?_
  refine ⟨((S20.directionSign b : ℝ) * (Q / P), scaledWordPath Q (0, 0) fun j => w (σ j)),
    ⟨abs_le.1 hc, hwK⟩, ?_⟩
  have he := window_eq (P := P) hQ U t b s hσ w
  refine he.symm.trans ?_
  have e : 1 / F05.peelingTime Q = 1 / r := by rw [hQr]
  rw [e]
  rfl

/-- `P511.Gap2`: uniform raw tightness on each stopped annulus. -/
theorem Gap2_of : P511.Gap2 := by
  intro c E hE h j b U δ hδ
  obtain ⟨hs, -, ⟨C, hC, hcand⟩, -⟩ := hE
  obtain ⟨-, hb1, -, -, -, ha1, hbm, hR⟩ := P398.valid_facts hs.1
  have haa : c.exponents.a < c.aPlus := hs.1.2.1
  set R := Real.log c.shellRatio with hRdef
  have hR0 : 0 < R := Real.log_pos (by exact_mod_cast hR)
  let H := R * |(h : ℝ)|
  have hH : 0 ≤ H := by positivity
  let r : ℕ → ℤ → ℝ := fun n l => S20.tangentTime (E.parameters n) (R * ((l + h : ℤ) : ℝ))
  have hN : Tendsto (fun n => ((E.parameters n).N : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hs.2.2.2.1
  have hy : ∀ n, ∀ l ∈ S20.logLevels c (E.parameters n),
      c.aPlus * (E.parameters n).N - H ≤ R * ((l + h : ℤ) : ℝ) ∧
        R * ((l + h : ℤ) : ℝ) ≤ c.bMinus * (E.parameters n).N + H := by
    intro n l hl
    obtain ⟨hl1, hl2⟩ := Finset.mem_Icc.1 hl
    have h1 := (div_le_iff₀ hR0).1 (Int.ceil_le.1 hl1)
    have h2 := (le_div_iff₀ hR0).1 (Int.le_floor.1 hl2)
    have h3 := mul_le_mul_of_nonneg_left (neg_abs_le (h : ℝ)) hR0.le
    have h4 := mul_le_mul_of_nonneg_left (le_abs_self (h : ℝ)) hR0.le
    push_cast
    constructor <;> simp only [H] <;> nlinarith
  have hbig : ∀ M : ℝ, ∀ᶠ n in atTop, ∀ l ∈ S20.logLevels c (E.parameters n), M ≤ r n l := by
    intro M
    filter_upwards [P398.logs_large hs H M, hN.eventually_ge_atTop H] with n hn hNH l hl
    obtain ⟨hy1, hy2⟩ := hy n l hl
    have hN0 : (0 : ℝ) ≤ (E.parameters n).N := Nat.cast_nonneg _
    obtain ⟨hr, hM⟩ := hn (R * ((l + h : ℤ) : ℝ)) ⟨by nlinarith, by nlinarith⟩
    linarith [Real.log_le_sub_one_of_pos hr]
  have hint : ∀ᶠ n in atTop, ∀ l ∈ S20.logLevels c (E.parameters n),
      (1 + (U : ℝ)) * r n l ≤ (E.parameters n).T *
        Real.exp (-c.exponents.a * (E.parameters n).N) := by
    have hlim : Tendsto (fun n => Real.exp ((c.aPlus - c.exponents.a) * (E.parameters n).N))
        atTop atTop :=
      Real.tendsto_exp_atTop.comp (hN.const_mul_atTop (sub_pos.2 haa))
    filter_upwards [hlim.eventually_ge_atTop ((1 + (U : ℝ)) * Real.exp H)] with n hn l hl
    have hT : 0 ≤ (E.parameters n).T := Nat.cast_nonneg _
    have hyl := (hy n l hl).1
    calc (1 + (U : ℝ)) * r n l
        ≤ (1 + (U : ℝ)) * ((E.parameters n).T *
            Real.exp (-(c.aPlus * (E.parameters n).N - H))) := by
          simp only [r, S20.tangentTime]
          gcongr
      _ = (E.parameters n).T * (((1 + (U : ℝ)) * Real.exp H) *
            Real.exp (-(c.aPlus * (E.parameters n).N))) := by
          rw [show -(c.aPlus * (E.parameters n).N - H) =
            H + -(c.aPlus * (E.parameters n).N) by ring, Real.exp_add]; ring
      _ ≤ (E.parameters n).T * (Real.exp ((c.aPlus - c.exponents.a) * (E.parameters n).N) *
            Real.exp (-(c.aPlus * (E.parameters n).N))) := by gcongr
      _ = _ := by rw [← Real.exp_add]; ring_nf
  let B : ℕ → Set ℝ := fun n =>
    {Q | 1 < Q ∧ ∃ l ∈ S20.logLevels c (E.parameters n), unit (r n l) = Q}
  have hfin : ∀ n, (B n).Finite := fun n =>
    ((S20.logLevels c (E.parameters n)).finite_toSet.image fun l => unit (r n l)).subset
      fun Q hQ => hQ.2
  have hBM : ∀ M : ℝ, ∀ᶠ n in atTop, ∀ Q ∈ B n, M ≤ Q := by
    intro M
    filter_upwards [hbig 20, hbig (5 * M)] with n h20 hM
    rintro _ ⟨-, l, hl, rfl⟩
    obtain ⟨hu1, hu2⟩ := unit_spec (h20 l hl)
    linarith [(unit_bounds hu1 hu2).2, hM l hl]
  obtain ⟨K, hK, hKn⟩ := raw_uniform hfin (fun n Q hQ => hQ.1) hBM U hδ
  refine ⟨(fun q : ℝ × VectorPath => scale q.1 q.2) '' (Icc (-2) 2 ×ˢ K),
    (isCompact_Icc.prod hK).image continuous_scale, ?_⟩
  filter_upwards [hKn, hbig 20, hint] with n hn h20 hin t ht l hl
  obtain ⟨ht1, ht2⟩ := (hcand n).2.2.2 t ht
  have hu := unit_spec (h20 l hl)
  have hil := hin l hl
  refine (window_bound (h20 l hl) t j b U ?_ ?_ K hK).trans
    (hn _ ⟨lt_of_lt_of_le (by linarith [Real.exp_one_gt_d9]) hu.1, l, hl, rfl⟩)
  · linarith
  · change _ ≤ (E.parameters n).T
    linarith

#print axioms Gap2_of
end CriticalFK.P1262
