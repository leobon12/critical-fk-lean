import CriticalFK.P421PrefixPath
import CriticalFK.P421Oscillation

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal NNReal Classical
namespace CriticalFK.P421

def directionBits (bits : Finset (Fin 2 × Fin 2)) (d : Fin 2) : Finset (Fin 2) :=
  Finset.univ.filter (fun a => (d,a) ∈ bits)

lemma mem_directionBits (bits : Finset (Fin 2 × Fin 2)) (d a : Fin 2) :
    a ∈ directionBits bits d ↔ (d,a) ∈ bits := by simp [directionBits]

lemma directionBits_card (bits : Finset (Fin 2 × Fin 2)) :
    (directionBits bits 0).card + (directionBits bits 1).card = bits.card := by
  have he : bits = ({0} ×ˢ directionBits bits 0) ∪ ({1} ×ˢ directionBits bits 1) := by
    ext p
    rcases p with ⟨d,a⟩
    fin_cases d <;> simp [directionBits]
  have hd : Disjoint ({(0 : Fin 2)} ×ˢ directionBits bits 0) ({(1 : Fin 2)} ×ˢ directionBits bits 1) := by
    apply Finset.disjoint_left.mpr
    intro p hp hq
    simp only [Finset.mem_product, Finset.mem_singleton] at hp hq
    have : (0 : Fin 2) = 1 := hp.1.symm.trans hq.1
    norm_num at this
  conv_rhs => rw [he, Finset.card_union_of_disjoint hd]
  simp

lemma shellCoordinate_signed {n : ℕ} (v : Fin n → S08.RawMove)
    (a : Fin 2) (σ : ℤ) (t : ℕ) :
    (F10.partialSum (S22.shellCoordinate (wordCode n v) a σ) t : ℝ) =
      (σ:ℝ) * pairCoordinate (S08.wordVector v t) a := by
  have he : S22.shellCoordinate (wordCode n v) a σ =
      fun i => σ * S22.shellCoordinate (wordCode n v) a 1 i := by
    funext i
    simp [S22.shellCoordinate]
  rw [he]
  have hf : F10.partialSum (fun i => σ * S22.shellCoordinate (wordCode n v) a 1 i) t =
      σ * F10.partialSum (S22.shellCoordinate (wordCode n v) a 1) t := by
    simp only [F10.partialSum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    split_ifs <;> simp
  rw [hf, Int.cast_mul, shellCoordinate_sum]
  rfl

lemma shellSurvives_word (n : Fin 2 → ℕ) (v : (d : Fin 2) → Fin (n d) → S08.RawMove)
    (bits : Finset (Fin 2 × Fin 2)) (sign : Fin 2 → ℤ) {allowance u P : ℝ}
    (ha : allowance ≤ u*P)
    (hs : ∀ b ∈ bits, S22.slotSurvives (shellCode n v b.1) b.2 (sign b.1) allowance) :
    ∀ d, wordSurvives (v d) (directionBits bits d) (sign d) (u*P) := by
  intro d a ha' j hj
  have hb := hs (d,a) ((mem_directionBits bits d a).mp ha') j hj
  change -allowance ≤ (F10.partialSum (S22.shellCoordinate (wordCode (n d) (v d)) a (sign d)) j : ℝ) at hb
  rw [shellCoordinate_signed] at hb
  exact (neg_le_neg ha).trans hb

lemma shell_weight_product (n : Fin 2 → ℕ) (v : (d : Fin 2) → Fin (n d) → S08.RawMove)
    {θ D P : ℝ} (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1) (hD : 0 ≤ D) (hDP : D ≤ P) (hP : 0 < P) :
    S22.momentWeight θ (D+S22.shellOscillation n (shellCode n v)) P ≤
      10 * ENNReal.ofReal (1+(wordMaximum (v 0)/P)^θ) *
        ENNReal.ofReal (1+(wordMaximum (v 1)/P)^θ) := by
  apply (shell_weight_le n v hθ hθ1 hD hP).trans
  have hd : (D/P)^θ ≤ 1 := Real.rpow_le_one (div_nonneg hD hP.le)
    ((div_le_one hP).mpr hDP) hθ
  have h4 : (4:ℝ)^θ ≤ 4 := by simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤4) hθ1
  have h0 : 0 ≤ (wordMaximum (v 0)/P)^θ := Real.rpow_nonneg (div_nonneg (wordMaximum_nonneg _) hP.le) _
  have h1 : 0 ≤ (wordMaximum (v 1)/P)^θ := Real.rpow_nonneg (div_nonneg (wordMaximum_nonneg _) hP.le) _
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  have he : (10 : ℝ≥0∞) = ENNReal.ofReal 10 := by norm_num
  rw [he, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  nlinarith [mul_nonneg h0 h1]

lemma pairedLaw_lintegral_mul (n : Fin 2 → ℕ)
    (f : (Fin (n 0) → S08.RawMove) → ℝ≥0∞)
    (g : (Fin (n 1) → S08.RawMove) → ℝ≥0∞) :
    (∫⁻ v, f (v 0) * g (v 1) ∂pairedLaw n) =
      (∫⁻ w, f w ∂P33.wordLaw sideWeight (n 0)) *
      (∫⁻ w, g w ∂P33.wordLaw sideWeight (n 1)) := by
  have hi := iIndepFun_pi (μ := fun d => P33.wordLaw sideWeight (n d))
    (X := fun _ => id) (fun _ => aemeasurable_id)
  have hij := hi.indepFun (show (0:Fin 2) ≠ 1 by decide)
  have hfg := hij.comp (measurable_of_countable f) (measurable_of_countable g)
  have he := lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun
    (measurable_of_countable _) (measurable_of_countable _) hfg
  change (∫⁻ v, f (v 0) * g (v 1) ∂pairedLaw n) =
    (∫⁻ v, f (v 0) ∂pairedLaw n) * (∫⁻ v, g (v 1) ∂pairedLaw n) at he
  rw [he, pairedLaw_lintegral_eval, pairedLaw_lintegral_eval]

end CriticalFK.P421
