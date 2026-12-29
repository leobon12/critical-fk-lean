import CriticalFK.P400Packing
import CriticalFK.P400Schedule
import CriticalFK.P410
import CriticalFK.S21StatementsAuxiliary

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Classical
namespace CriticalFK.P400
open S21

lemma raw_origin (s : Scales) (q : PathRequests) (C c : ℝ) (n : ℕ)
    (hf : ∀ j ∈ q.origins, (q.originBit j).forward = true) :
    rawIntegral n (fun z => if q.Tests s C c z then 1 else 0) ≤
      forwardOriginMass s q.origins q.originBit q.originSingular C c n := by
  apply P419.rawIntegral_mono
  intro z
  by_cases ht : q.Tests s C c z
  · rw [ite_eq_left ht, ite_eq_left]
    intro j hj
    have h := ht.2 j hj
    split_ifs at h ⊢ with hs
    · exact h
    · exact ⟨hf j hj, h⟩
  · rw [ite_eq_right ht]
    exact zero_le

theorem AuxiliaryFiberBound_of : CriticalFK.S21.AuxiliaryFiberBound := by
  intro lambda theta C c Mlog hl hl' htheta htheta' hC hc hlog
  obtain ⟨D, hD, p₀, hp₀, HD⟩ := augmented_domination
  obtain ⟨Co, Cs, hCo, hCs, R₀, hR₀, HO⟩ :=
    P410.U11_3_OriginShell_of lambda theta C c Mlog hl hl' (by linarith) htheta' hC hc hlog
  refine ⟨Cs / 2, by positivity, R₀, hR₀, ?_⟩
  intro d R hd hR
  have hR2 : 2 ≤ R := hR₀.trans hR
  obtain ⟨B, W, M, A, hB, hW, hM, hA, HB⟩ := packed_records hl hl' d R hR2
  obtain ⟨tOrigin, hto, Horigin⟩ := HO R hR
  obtain ⟨tw, htw, Hwidth⟩ := probe_threshold C W hC
  let t₀ := max tOrigin (max tw (R : ℝ))
  let b := 1 + Real.log D + B + Real.log Co / 2
  have hDpos : 0 < D := by linarith
  have hCopos : 0 < Co := by linarith
  have hld : 0 ≤ Real.log D := Real.log_nonneg hD
  have hlco : 0 ≤ Real.log Co := Real.log_nonneg hCo
  have hb : 0 < b := by dsimp [b]; linarith
  refine ⟨b * (2 * d + 1), t₀, M, A, p₀, by positivity,
    hto.trans_le (le_max_left _ _), hM, hA, hp₀, ?_⟩
  intro H _ _ _ n steps n₀ e s Ko Ki L hmark hsR ht hslog hn hL hsteps h
  have hsr : 2 ≤ s.R := by omega
  have hro : tOrigin ≤ s.r (s.J + 1) := (le_max_left _ _).trans ht
  have hrw : tw ≤ s.r (s.J + 1) := (le_max_left _ _).trans ((le_max_right _ _).trans ht)
  have hrR : (R : ℝ) ≤ s.r (s.J + 1) := (le_max_right _ _).trans ((le_max_right _ _).trans ht)
  have hstep (k : ℕ) (h : H)
      (hp : (e.request k h).Placed s d p₀ (Ko k) (Ki k) C c L M A) :
      augmentedIntegral (e.request k h).perimeter n
        (fun w => if (e.request k h).Tests s C c w then 1 else 0) ≤
          ENNReal.ofReal (Real.exp (b - (lambda * s.g / 2 - Cs / 2) * (Ko k + Ki k))) := by
    let q := e.request k h
    by_cases hz : Ko k + Ki k = 0
    · have hk : (Ko k : ℝ) + Ki k = 0 := by exact_mod_cast hz
      rw [hk, mul_zero, sub_zero]
      calc
        _ ≤ augmentedIntegral q.perimeter n (fun _ => 1) := augmented_mono fun w => by split_ifs <;> simp
        _ = 1 := augmented_one _ _
        _ ≤ _ := by
          rw [← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal (Real.one_le_exp hb.le)
    · have hpdom : p₀ ≤ q.perimeter := hp.2.2.1 (by omega)
      have hrecords := raw_obstructions B W M A hB hW HB s q n p₀ (Ko k) (Ki k) hsR hrR hp
        (fun a i => Hwidth s hsr hrw _ ((hp.2.2.2.2.2.1 a).2.2 i).1)
      have horigin : rawIntegral n (fun z => if q.Tests s C c z then 1 else 0) ≤
          ENNReal.ofReal (Real.exp (Real.log Co + (-lambda * s.g + Cs) * Ki k)) := by
        refine (raw_origin s q C c n (fun j hj => (hp.2.2.2.2.2.2.2 j hj).2.1)).trans ?_
        have he := Horigin s n hsR hro (by simpa [Scales.r] using hslog) hn
          q.origins q.originBit q.originSingular (fun j hj => (hp.2.2.2.2.2.2.2 j hj).1)
        rw [hp.2.2.2.2.1] at he
        simpa only [Real.exp_add, Real.exp_log hCopos] using he
      have hraw := combine_exp hrecords horigin
      refine (HD q.perimeter hpdom n _).trans ?_
      refine (mul_le_mul_of_nonneg_left hraw zero_le).trans ?_
      rw [show ENNReal.ofReal D = ENNReal.ofReal (Real.exp (Real.log D)) by rw [Real.exp_log hDpos],
        exp_product]
      apply ENNReal.ofReal_le_ofReal
      apply Real.exp_le_exp.mpr
      have hk : 0 ≤ Cs * (Ko k : ℝ) := mul_nonneg hCs (Nat.cast_nonneg _)
      dsimp only [b]
      nlinarith
  have hs := schedule_bound e s d p₀ Ko Ki C c L M A b
    (lambda * s.g / 2 - Cs / 2) hmark hstep 0 steps h
  refine hs.trans ?_
  unfold auxiliaryBound
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  have hcsteps : (steps : ℝ) ≤ (2 * d + 1) * n₀ := by exact_mod_cast hsteps
  have hbsteps := mul_le_mul_of_nonneg_left hcsteps hb.le
  simp only [Nat.zero_add, Nat.cast_sum, Nat.cast_add] at *
  nlinarith

#print axioms AuxiliaryFiberBound_of
end CriticalFK.P400
