import CriticalFK.P163Ratios
import CriticalFK.P163WordLengths
import CriticalFK.S09StatementsSwitches

/-! The likelihood of (5.1) on a compact survival test. The last step may lie beyond the
time of the test, but it changes one side only, so that the perimeter stays large. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology Classical
namespace CriticalFK.P264
open S08 F14 P163

/-- The disk weights decrease up to the factor three. -/
lemma f_quasi_mono (h : S08.L5_10e) : ∃ N : ℕ, ∀ q ≥ N, 0 < S03.f q ∧
    ∀ p ≥ q, S03.f p ≤ 3 * S03.f q := by
  have hc : 0 < S03.cStar⁻¹ ^ 2 := by
    have : 0 < S03.cStar := by change 0 < Real.sqrt 8; positivity
    positivity
  have h1 := (tailRatio_limit h).eventually (Ioo_mem_nhds (show (1 / 2 : ℝ) < 1 by norm_num)
    (show (1 : ℝ) < 3 / 2 by norm_num))
  obtain ⟨N, hN⟩ := eventually_atTop.1 h1
  let e : ℕ → ℝ := fun p => Real.log ((p : ℝ) + 2) / (Real.pi ^ 2 * ((p : ℝ) + 2) ^ 2)
  have he (p : ℕ) : 0 < e p := by
    have : 0 < Real.log ((p : ℝ) + 2) := Real.log_pos (by
      have : (0 : ℝ) ≤ p := by positivity
      linarith)
    simp only [e]; positivity
  have hf (p : ℕ) (hp : p ≥ N) : 1 / 2 * e p < S03.cStar⁻¹ ^ 2 * S03.f p ∧
      S03.cStar⁻¹ ^ 2 * S03.f p < 3 / 2 * e p := by
    obtain ⟨h1, h2⟩ := hN p hp
    unfold tailRatio at h1 h2
    exact ⟨(lt_div_iff₀ (he p)).1 h1, (div_lt_iff₀ (he p)).1 h2⟩
  refine ⟨N, fun q hq => ⟨?_, fun p hp => ?_⟩⟩
  · have := (hf q hq).1
    have h2 := he q
    exact pos_of_mul_pos_right (by linarith) hc.le
  · have hanti : e p ≤ e q := by
      have h3 := Real.log_div_self_rpow_antitoneOn (a := 2) (by norm_num)
      have hx (p : ℕ) : ((p : ℝ) + 2) ∈ Ici (Real.exp (2 : ℝ)⁻¹) := by
        have h4 : Real.exp (2 : ℝ)⁻¹ ≤ 2 := by
          have h5 := Real.exp_bound_div_one_sub_of_interval (x := (2 : ℝ)⁻¹) (by norm_num) (by norm_num)
          norm_num at h5 ⊢; linarith
        have : (0 : ℝ) ≤ p := by positivity
        exact h4.trans (by linarith)
      have hqp : (q : ℝ) + 2 ≤ (p : ℝ) + 2 := by
        have : (q : ℝ) ≤ p := by exact_mod_cast hp
        linarith
      have h4 : Real.log ((p : ℝ) + 2) / ((p : ℝ) + 2) ^ (2 : ℝ) ≤
        Real.log ((q : ℝ) + 2) / ((q : ℝ) + 2) ^ (2 : ℝ) := h3 (hx q) (hx p) hqp
      simp only [Real.rpow_two] at h4
      have e1 (p : ℕ) : e p = Real.log ((p : ℝ) + 2) / ((p : ℝ) + 2) ^ 2 / Real.pi ^ 2 := by
        simp only [e]; rw [div_div, mul_comm]
      rw [e1, e1]
      gcongr
    have h1 := (hf p (hq.trans hp)).2
    have h2 := (hf q hq).1
    refine le_of_mul_le_mul_left ?_ hc
    linarith

lemma likelihood_bound (h : S08.L5_10e) {P : ℕ → ℝ} {b : ℕ → SideLengths} {z : ℝ × ℝ}
    (hs : ConvergingStarts P b z) {a : ℝ} (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, ∀ p : ℕ, a * P n ≤ p →
      S03.f p / S03.f (b n).perimeter ≤ C := by
  obtain ⟨N, hN⟩ := f_quasi_mono h
  have hP0 : ∀ n, 0 < P n := fun n => zero_lt_one.trans (hs.1 n)
  have hq : Tendsto (fun n => ((⌈a * P n⌉₊ : ℕ) : ℝ) / P n) atTop (𝓝 a) :=
    (tendsto_nat_ceil_mul_div_atTop ha.le).comp hs.2.1
  have hb := perimeter_limit hs.2.1 (hs.2.2.2.2.1.add hs.2.2.2.2.2)
  have hy := add_pos hs.2.2.1 hs.2.2.2.1
  have hlim := likelihood_limit h hs.2.1 hP0 hq ha hb hy
  refine ⟨3 * (((z.1 + z.2) / a) ^ 2 + 1), by positivity, ?_⟩
  filter_upwards [hlim.eventually (gt_mem_nhds (lt_add_one _)),
    (scaled_nat_atTop hs.2.1 hP0 hq ha).eventually_ge_atTop N,
    (scaled_nat_atTop hs.2.1 hP0 hb hy).eventually_ge_atTop N] with n h1 h2 h3 p hp
  have hf := (hN _ h3).1
  have h4 := (hN _ h2).2 p (Nat.ceil_le.2 hp)
  calc _ ≤ 3 * S03.f ⌈a * P n⌉₊ / S03.f (b n).perimeter := by gcongr
    _ = 3 * (S03.f ⌈a * P n⌉₊ / S03.f (b n).perimeter) := by ring
    _ ≤ _ := by gcongr

/-- The perimeter after the last step. -/
lemma endpoint_large {P : ℝ} (hP : 1 < P) {b : SideLengths} {H : ℝ≥0} (hH : 0 < H) {a M : ℝ}
    {n : ℕ} (hn : n = ⌈(H : ℝ) * F05.peelingTime P⌉₊) {w : Fin n → RawMove}
    (hw : CompactSurvival H a M (scaledWordPath P (b.left / P, b.right / P) w)) {e : SideLengths}
    (he : wordEndpoint b w = some e) : a * P ≤ e.perimeter := by
  have hP0 : 0 < P := by linarith
  have hc := clock_pos hP
  have hH' : (0 : ℝ) < H := hH
  have hn0 : 0 < n := by rw [hn]; exact Nat.ceil_pos.2 (by positivity)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn0.ne'
  have hm : (m : ℝ) < H * F05.peelingTime P := Nat.lt_ceil.1 (by omega)
  have hmesh := clockMesh_pos hP
  let t : ℝ≥0 := m * clockMesh P
  have ht : t ≤ H := by
    rw [← NNReal.coe_le_coe]
    simp only [t, NNReal.coe_mul, NNReal.coe_natCast, clockMesh]
    rw [Real.coe_toNNReal _ (one_div_pos.2 hc).le, mul_one_div, div_le_iff₀ hc]
    exact hm.le
  have hfl : ⌊t / clockMesh P⌋₊ = m := by
    simp only [t]; rw [mul_div_cancel_right₀ _ hmesh.ne', Nat.floor_natCast]
  have hval : scaledWordPath P (b.left / P, b.right / P) w t =
      WithLp.toLp 2 ![(b.left : ℝ) / P + (wordVector w m).1 / P,
        (b.right : ℝ) / P + (wordVector w m).2 / P] := by
    have hm' : 0 < Real.toNNReal (1 / F05.peelingTime P) := hmesh
    simp only [scaledWordPath, GMCTilings.stepPath, dite_eq_left hm']
    change GMCTilings.stepFun (clockMesh P) _ t = _
    simp only [GMCTilings.stepFun, hfl]
  have h0 := (hw t ht 0).1
  have h1 := (hw t ht 1).1
  rw [hval] at h0 h1
  change a ≤ (b.left : ℝ) / P + (wordVector w m).1 / P at h0
  change a ≤ (b.right : ℝ) / P + (wordVector w m).2 / P at h1
  rw [← add_div, le_div_iff₀ hP0] at h0 h1
  have h2 := wordEndpoint_eval b w he
  rw [wordVector_succ_last, ← wordVector_castSucc w le_rfl] at h2
  have e1 := congrArg Prod.fst h2
  have e2 := congrArg Prod.snd h2
  simp only [lengthPair, Prod.fst_add, Prod.snd_add] at e1 e2
  have p1 : (0 : ℝ) ≤ e.left := by positivity
  have p2 : (0 : ℝ) ≤ e.right := by positivity
  simp only [SideLengths.perimeter, Nat.cast_add, Nat.cast_ofNat]
  rcases hx : w (Fin.last m) with ⟨_ | _, d⟩ <;> rw [hx] at e1 e2 <;>
    simp only [rawVector] at e1 e2 <;> linarith

/-- On a compact survival test the law of the word is at most a constant times the raw law. -/
theorem compact_le (h : S08.L5_10e) {P : ℕ → ℝ} {b : ℕ → SideLengths} {z : ℝ × ℝ}
    (hs : ConvergingStarts P b z) {H : ℝ≥0} (hH : 0 < H) {a : ℝ} (ha : 0 < a) (M : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, ∀ E : Set (Fin ⌈(H : ℝ) * F05.peelingTime (P n)⌉₊ → RawMove),
      S09.compactWordLaw (P n) (b n) ⌈(H : ℝ) * F05.peelingTime (P n)⌉₊
        {w | CompactSurvival H a M
          (scaledWordPath (P n) ((b n).left / P n, (b n).right / P n) w) ∧ w ∈ E} ≤
      ENNReal.ofReal C * S09.rawCriticalWordLaw ⌈(H : ℝ) * F05.peelingTime (P n)⌉₊ E := by
  obtain ⟨C, hC, hev⟩ := likelihood_bound h hs ha
  refine ⟨C, hC, hev.mono fun n hn E => ?_⟩
  have hall (s : Set (Fin ⌈(H : ℝ) * F05.peelingTime (P n)⌉₊ → RawMove)) : MeasurableSet s :=
    (Set.to_countable _).measurableSet
  unfold S09.compactWordLaw weightedWordLaw
  rw [withDensity_apply _ (hall _)]
  refine (setLIntegral_mono' (hall _) (g := fun _ => ENNReal.ofReal C) fun w hw => ?_).trans ?_
  · unfold wordLikelihood
    split
    · exact zero_le
    · rename_i e he
      exact ENNReal.ofReal_le_ofReal (hn _ (endpoint_large (hs.1 n) hH rfl hw.1 he))
  · rw [setLIntegral_const]
    exact mul_le_mul' le_rfl (measure_mono fun w hw => hw.2)

end CriticalFK.P264
