import CriticalFK.S03StatementsRings
import CriticalFK.S03StatementsAnalytic
import CriticalFK.P70Units

/-! Uniform statements over a perimeter window, written as limits along one filter
on pairs `(n,k)`; the units of p. 33 in that filter. -/
noncomputable section
open Real MeasureTheory Set Filter
open scoped Topology
namespace CriticalFK.P82
open S03

/-- `n → ∞`, with `k` anywhere in the window `[a B n, b B n]`. -/
def W (a b : ℝ) : Filter (ℕ × ℕ) := comap Prod.fst atTop ⊓ 𝓟 {p | scaleWindow a b p.1 p.2}

lemma eventually_W {a b : ℝ} {P : ℕ × ℕ → Prop} :
    (∀ᶠ p in W a b, P p) ↔ ∃ N : ℕ, ∀ n k : ℕ, N ≤ n → scaleWindow a b n k → P (n,k) := by
  unfold W
  rw [eventually_inf_principal, eventually_comap, eventually_atTop]
  constructor
  · rintro ⟨N, h⟩
    exact ⟨N, fun n k hn hk => h n hn (n,k) rfl hk⟩
  · rintro ⟨N, h⟩
    exact ⟨N, fun n hn p hp hk => by subst hp; exact h p.1 p.2 hn hk⟩

lemma fst_W (a b : ℝ) : Tendsto (fun p : ℕ × ℕ => p.1) (W a b) atTop :=
  tendsto_comap.mono_left inf_le_left

lemma mem_W (a b : ℝ) : ∀ᶠ p : ℕ × ℕ in W a b, scaleWindow a b p.1 p.2 :=
  mem_inf_of_right (mem_principal_self _)

lemma pos_W {a b : ℝ} (ha : 0 < a) : ∀ᶠ p : ℕ × ℕ in W a b,
    2 ≤ p.1 ∧ 0 < B p.1 ∧ a*B p.1 ≤ p.2 ∧ (p.2:ℝ) ≤ b*B p.1 ∧ (0:ℝ) < p.2 := by
  filter_upwards [(fst_W a b).eventually (eventually_ge_atTop 2), mem_W a b] with p hp hw
  have hB := (P70.units_positive _ hp).1
  have h1 := (le_div_iff₀ hB).1 hw.1
  exact ⟨hp, hB, h1, (div_le_iff₀ hB).1 hw.2, (mul_pos ha hB).trans_le h1⟩

lemma snd_W {a b : ℝ} (ha : 0 < a) : Tendsto (fun p : ℕ × ℕ => p.2) (W a b) atTop := by
  apply (tendsto_natCast_atTop_iff (R := ℝ)).1
  apply tendsto_atTop_mono' _ _ ((P70.B_tendsto.const_mul_atTop ha).comp (fst_W a b))
  filter_upwards [pos_W ha] with p hp
  exact hp.2.2.1

lemma log_nat : Tendsto (fun n : ℕ => log (n:ℝ)) atTop atTop :=
  tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

lemma log_scale {s : ℝ} (hs : 0 < s) :
    Tendsto (fun n : ℕ => log (s*B n)/log n) atTop (𝓝 (1/2)) := by
  have h1 : Tendsto (fun n : ℕ => log (s*(2/π))/log n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop log_nat
  have h2 : Tendsto (fun n : ℕ => log (log n)/log n) atTop (𝓝 0) :=
    isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp log_nat
  have h3 := (h1.add h2).add (tendsto_const_nhds (x := (1/2:ℝ)))
  simp only [add_zero, zero_add] at h3
  apply h3.congr'
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hn1 : (1:ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hl := log_pos hn1
  have hq : 0 < sqrt (n:ℝ) := sqrt_pos.2 (by linarith)
  have he : log (s*B n) = log (s*(2/π)) + log (log n) + 1/2*log n := by
    unfold B
    rw [show s*(2/π*sqrt n*log n) = (s*(2/π))*(sqrt n*log n) by ring,
      log_mul (by positivity) (by positivity), log_mul hq.ne' hl.ne', log_sqrt (by linarith)]
    ring
  rw [he]
  field_simp

/-- Uniformly in the window, `log k` is asymptotic to `(log n)/2`. -/
lemma log_ratio {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    Tendsto (fun p : ℕ × ℕ => log p.2/log p.1) (W a b) (𝓝 (1/2)) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    ((log_scale ha).comp (fst_W a b)) ((log_scale (ha.trans hab)).comp (fst_W a b))
  · filter_upwards [pos_W ha] with p ⟨h2, hB, h3, h4, h5⟩
    have : 0 ≤ log (p.1:ℝ) := log_natCast_nonneg _
    simp only [Function.comp_apply]
    gcongr
  · filter_upwards [pos_W ha] with p ⟨h2, hB, h3, h4, h5⟩
    have : 0 ≤ log (p.1:ℝ) := log_natCast_nonneg _
    simp only [Function.comp_apply]
    gcongr

/-- Relative volume unit. -/
def rv (p : ℕ × ℕ) : ℝ := v p.2*(16*(p.2/B p.1)^2*p.1)/π^2
/-- Relative disk weight. -/
def rf (p : ℕ × ℕ) : ℝ := f p.2*(p.2/B p.1)^2*p.1*log p.1

lemma B_sq (n : ℕ) : B n^2 = 4/π^2*n*log n^2 := by
  unfold B
  rw [mul_pow, mul_pow, sq_sqrt n.cast_nonneg]
  ring

lemma rv_tendsto {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    Tendsto rv (W a b) (𝓝 1) := by
  have h := ((log_ratio ha hab).pow 2).const_mul 4
  norm_num at h
  apply h.congr'
  filter_upwards [pos_W ha] with p ⟨h2, hB, h3, h4, h5⟩
  have hn1 : (1:ℝ) < p.1 := by exact_mod_cast (show 1 < p.1 by omega)
  have hl := log_pos hn1
  unfold rv v
  rw [div_pow, div_pow, B_sq]
  field_simp
  ring

lemma rf_tendsto (h : CriticalFK.S03.U3_criticalDisk) {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    Tendsto rf (W a b) (𝓝 1) := by
  have h1 := (h.2.1.comp (snd_W (b := b) ha)).mul ((log_ratio ha hab).const_mul 2)
  norm_num at h1
  apply h1.congr'
  filter_upwards [pos_W ha, (snd_W (b := b) ha).eventually (eventually_ge_atTop 2)]
    with p ⟨h2, hB, h3, h4, h5⟩ hk
  have hn1 : (1:ℝ) < p.1 := by exact_mod_cast (show 1 < p.1 by omega)
  have hk1 : (1:ℝ) < p.2 := by exact_mod_cast (show 1 < p.2 by omega)
  have hl := log_pos hn1
  have hl' := log_pos hk1
  unfold rf
  rw [div_pow, B_sq]
  field_simp
  ring

/-- A sequence with `k n/B n → s` lies in a window around `s`. -/
lemma seq_W {k : ℕ → ℕ} {s : ℝ} (hs : 0 < s)
    (h : Tendsto (fun n => k n/B n) atTop (𝓝 s)) :
    Tendsto (fun n => (n,k n)) atTop (W (s/2) (2*s)) := by
  refine tendsto_inf.2 ⟨tendsto_comap_iff.2 tendsto_id, tendsto_principal.2 ?_⟩
  filter_upwards [h.eventually (Icc_mem_nhds (a := s/2) (b := 2*s) (by linarith) (by linarith))]
    with n hn
  exact hn

end CriticalFK.P82
