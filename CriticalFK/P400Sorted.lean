import CriticalFK.P409
import CriticalFK.P408
import Mathlib.Data.Finset.Sort

noncomputable section
open scoped BigOperators ENNReal Classical
namespace CriticalFK.P400
open S21 F10

lemma sort_depths {m : ℕ} (x : Fin m → ℝ) (S : Finset (Fin m))
    (hx : Function.Injective x) :
    ∃ e : Fin S.card → Fin m, Function.Injective e ∧
      (∀ i, e i ∈ S) ∧ (∀ j ∈ S, ∃ i, e i = j) ∧ StrictMono (x ∘ e) := by
  have hc : (S.image x).card = S.card := Finset.card_image_of_injective _ hx
  let f := (S.image x).orderEmbOfFin hc
  have hm (i : Fin S.card) : ∃ j, j ∈ S ∧ x j = f i :=
    Finset.mem_image.mp ((S.image x).orderEmbOfFin_mem hc i)
  choose e heS hex using hm
  have he : x ∘ e = f := funext hex
  refine ⟨e, fun i j hij => f.injective (by rw [← hex i, ← hex j, hij]), heS, ?_, ?_⟩
  · intro j hj
    have hmem : x j ∈ Set.range f := by
      rw [Finset.range_orderEmbOfFin]
      exact Finset.mem_image.mpr ⟨j, hj, rfl⟩
    obtain ⟨i, hi⟩ := hmem
    exact ⟨i, hx ((hex i).trans hi)⟩
  · rw [he]
    exact f.strictMono

lemma sorted_gap {m k : ℕ} (x : Fin m → ℝ) (S : Finset (Fin m)) (e : Fin k → Fin m)
    (heS : ∀ i, e i ∈ S) (hes : ∀ j ∈ S, ∃ i, e i = j) (he : StrictMono (x ∘ e))
    (i : Fin k) : depthGap (x ∘ e) i = precedingGap x S (e i) := by
  unfold depthGap precedingGap
  dsimp only [Function.comp_apply]
  congr 1
  by_cases hi : 0 < i.val
  · let j : Fin k := ⟨i.val - 1, by omega⟩
    have hji : j < i := by simp only [Fin.lt_def, j]; omega
    have hj : e j ∈ S.filter fun l => x l < x (e i) :=
      Finset.mem_filter.mpr ⟨heS j, he hji⟩
    rw [dif_pos hi, dif_pos ⟨_, hj⟩]
    apply le_antisymm
    · exact Finset.le_sup' _ hj
    · refine Finset.sup'_le _ _ fun l hl => ?_
      obtain ⟨hlS, hlt⟩ := Finset.mem_filter.mp hl
      obtain ⟨a, rfl⟩ := hes l hlS
      have hai : a < i := he.lt_iff_lt.mp hlt
      exact he.monotone (show a ≤ j by simp only [Fin.le_def, j]; have := hai; simp only [Fin.lt_def] at this; omega)
  · have hn : ¬(S.filter fun l => x l < x (e i)).Nonempty := by
      rintro ⟨j, hj⟩
      obtain ⟨hjS, hjx⟩ := Finset.mem_filter.mp hj
      obtain ⟨a, rfl⟩ := hes j hjS
      have ha := he.lt_iff_lt.mp hjx
      simp only [Fin.lt_def] at ha
      omega
    rw [dif_neg hi, dif_neg hn]

lemma sum_sorted {m k : ℕ} {e : Fin k → Fin m} {S : Finset (Fin m)}
    (he : Function.Injective e) (heS : ∀ i, e i ∈ S) (hes : ∀ j ∈ S, ∃ i, e i = j)
    (f : Fin m → ℝ) : (∑ i, f (e i)) = ∑ j ∈ S, f j := by
  refine Finset.sum_bij (fun i _ => e i) (fun i _ => heS i)
    (fun i _ j _ hij => he hij) (fun j hj => ?_) (fun _ _ => rfl)
  obtain ⟨i, hi⟩ := hes j hj
  exact ⟨i, Finset.mem_univ _, hi⟩

lemma record_product_exp {k : ℕ} (x w : Fin k → ℝ) (lambda D : ℝ)
    (hD : 0 < D) (hw : ∀ i, 0 < w i) (hg : ∀ i, 0 < depthGap x i) :
    (∏ i, ENNReal.ofReal (D * (w i / depthGap x i) ^ lambda)) =
      ENNReal.ofReal (Real.exp ((k : ℝ) * Real.log D -
        lambda * ∑ i, Real.log (depthGap x i / w i))) := by
  have hterm (i : Fin k) : D * (w i / depthGap x i) ^ lambda =
      Real.exp (Real.log D - lambda * Real.log (depthGap x i / w i)) := by
    rw [Real.rpow_def_of_pos (div_pos (hw i) (hg i)), Real.log_div (hw i).ne' (hg i).ne',
      Real.log_div (hg i).ne' (hw i).ne', Real.exp_sub, Real.exp_log hD]
    rw [div_eq_mul_inv, ← Real.exp_neg]
    congr 1
    congr 1
    ring
  simp_rw [hterm]
  rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => (Real.exp_pos _).le), ← Real.exp_sum]
  congr 2
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, Finset.mul_sum]

lemma records_budget {lambda : ℝ} (hlambda : 0 < lambda) (hlambda' : lambda < 1 / 2) :
    ∃ B W : ℝ, 0 < B ∧ 1 ≤ W ∧ ∀ (m : ℕ) (x w : Fin m → ℝ) (S : Finset (Fin m)),
      Function.Injective x → (∀ i, W ≤ w i) →
      (∀ i ∈ S, 4 * w i ≤ precedingGap x S i) →
      (∀ i ∈ S, ∀ j ∈ S, x j < x i → 4 * w j ≤ x i - x j) →
      recordsMass x w ≤ ENNReal.ofReal (Real.exp
        (B * m - lambda * ∑ i ∈ S, Real.log (precedingGap x S i / w i))) := by
  obtain ⟨D, W, hD, hW, H⟩ := P408.U11_3_MultipleRecords_of lambda hlambda hlambda'
  refine ⟨|Real.log D| + 1, W, by positivity, hW, ?_⟩
  intro m x w S hx hw hgap hsep
  obtain ⟨e, hei, heS, hes, hem⟩ := sort_depths x S hx
  have hg (i : Fin S.card) : depthGap (x ∘ e) i = precedingGap x S (e i) :=
    sorted_gap x S e heS hes hem i
  have hwpos (i : Fin m) : 0 < w i := lt_of_lt_of_le (by linarith : (0 : ℝ) < W) (hw i)
  have hgpos (i : Fin S.card) : 0 < depthGap (x ∘ e) i := by
    rw [hg]
    linarith [hgap (e i) (heS i), hwpos (e i)]
  calc
    recordsMass x w ≤ recordsMass (x ∘ e) (w ∘ e) := by
      apply iSup_mono
      intro n
      exact wordMass_mono _ _ _ _ fun v hv i => hv (e i)
    _ ≤ ∏ i, ENNReal.ofReal (D * ((w ∘ e) i / depthGap (x ∘ e) i) ^ lambda) :=
      H _ _ _ (fun i => hw (e i)) ⟨fun i => by rw [hg]; exact hgap _ (heS i), by
        intro i hi
        let j : Fin S.card := ⟨i.val - 1, by omega⟩
        have hji : j < i := by simp only [Fin.lt_def, j]; omega
        simpa only [depthGap, dif_pos hi, Function.comp_apply] using
          hsep (e i) (heS i) (e j) (heS j) (hem hji)⟩
    _ = ENNReal.ofReal (Real.exp ((S.card : ℝ) * Real.log D -
        lambda * ∑ i ∈ S, Real.log (precedingGap x S i / w i))) := by
      rw [record_product_exp (x ∘ e) (w ∘ e) lambda D hD (fun i => hwpos (e i)) hgpos]
      simp only [hg, Function.comp_apply]
      rw [sum_sorted hei heS hes (fun i => Real.log (precedingGap x S i / w i))]
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      apply Real.exp_le_exp.mpr
      have hc : (S.card : ℝ) ≤ m := by
        exact_mod_cast (show S.card ≤ m by simpa using Finset.card_le_univ S)
      have h0 : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
      nlinarith [le_abs_self (Real.log D), abs_nonneg (Real.log D)]

end CriticalFK.P400
