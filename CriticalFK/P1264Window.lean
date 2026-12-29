import CriticalFK.P511Normalization
import CriticalFK.P162Adapters

/-! The stopped windows of the actual path are those of its finite prefix, for
all candidate bases and all logarithmic levels, once the scale is large. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
namespace CriticalFK.P1264
open S08 P511

lemma windowInner_nonneg (j : ℕ) : 0 ≤ S20.windowInner j := by
  unfold S20.windowInner; positivity

/-- Stopped windows read only increments in a bounded interval about the base. -/
lemma window_congr {X Y : S20.IntegerPath} {t : ℤ} {r P : ℝ} (hr : 0 < r) (j : ℕ) (b : Bool)
    (U : ℝ≥0) (v : Fin 2 → ℤ)
    (h : ∀ u : ℤ, |((u - t : ℤ) : ℝ)| ≤ (S20.windowInner j + U) * r → ∀ a, X u a - Y u a = v a) :
    stopVector U ((S20.observeTangent X t r P).windows j b) =
      stopVector U ((S20.observeTangent Y t r P).windows j b) := by
  apply GMCTilings.CadlagPath.ext
  funext s
  have ht0 : 0 < Real.toNNReal (1 / r) := Real.toNNReal_pos.2 (by positivity)
  rw [P162.stopVector_eval, P162.stopVector_eval]
  simp only [S20.observeTangent, GMCTilings.stepPath, dite_eq_left ht0, GMCTilings.stepFun]
  set k := ⌊min s U / Real.toNNReal (1 / r)⌋₊ with hk
  set q := ⌊S20.windowInner j * r⌋ with hq
  have hk1 : (k : ℝ) ≤ U * r := by
    have h1 : (k : ℝ≥0) ≤ min s U / Real.toNNReal (1 / r) := Nat.floor_le (by positivity)
    have h2 : (k : ℝ≥0) ≤ U / Real.toNNReal (1 / r) :=
      h1.trans (by gcongr; exact min_le_right _ _)
    have h3 : ((k : ℝ≥0) : ℝ) ≤ ((U / Real.toNNReal (1 / r) : ℝ≥0) : ℝ) := by exact_mod_cast h2
    rw [NNReal.coe_div, Real.coe_toNNReal _ (by positivity)] at h3
    simpa using h3
  have hq0 : 0 ≤ q := Int.floor_nonneg.2 (mul_nonneg (windowInner_nonneg j) hr.le)
  have hq1 : (q : ℝ) ≤ S20.windowInner j * r := Int.floor_le _
  have hq0' : (0 : ℝ) ≤ q := by exact_mod_cast hq0
  have hdir : ∀ z : ℤ, 0 ≤ z → |((t + S20.directionSign b * z - t : ℤ) : ℝ)| = z := by
    intro z hz
    have hz' : (0 : ℝ) ≤ z := by exact_mod_cast hz
    cases b <;> simp [S20.directionSign, abs_of_nonneg hz']
  have hU : (0 : ℝ) ≤ U * r := by positivity
  congr 1
  funext a
  have e1 := h (t + S20.directionSign b * (q + k)) (by
    rw [hdir _ (by positivity)]; push_cast; linarith) a
  have e2 := h (t + S20.directionSign b * q) (by
    rw [hdir _ hq0]; linarith) a
  congr 2
  omega

/-- The prefix path is the actual path minus its starting value on the finite word. -/
lemma prefixPath_reading (E : Experiment) (n : ℕ) (x : I01.FiniteBalancedSample) {u : ℤ}
    (h0 : 0 ≤ u) (hu : u ≤ F14.segmentBudget (E.parameters n).p) (a : Fin 2) :
    E.path n x u a - prefixPath (prefixReading E n x) u a = E.path n x 0 a := by
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le h0
  have hm : m ≤ F14.segmentBudget (E.parameters n).p := by exact_mod_cast hu
  simp only [prefixPath, prefixReading, Int.toNat_natCast]
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => if i < m then
    E.path n x ((i : ℤ) + 1) a - E.path n x i a else 0), ← Finset.sum_filter]
  have hf : (Finset.range (F14.segmentBudget (E.parameters n).p)).filter (· < m) =
      Finset.range m := by
    ext i; simp only [Finset.mem_filter, Finset.mem_range]; omega
  have hs := Finset.sum_range_sub (fun i : ℕ => E.path n x (i : ℤ) a) m
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero] at hs
  rw [hf, hs]; ring

lemma T_pos (s : S20.LargeParameters) : 0 < s.T := by
  have : 1 ≤ F14.segmentBudget s.p := le_max_left _ _
  exact Nat.cast_pos.2 this

/-- Every fixed annulus is inside the interior margin of the candidates. -/
lemma radius_le {c : S20.ScaleParameters} {s : ℕ → S20.LargeParameters}
    (hs : S20.AdmissibleSequence c s) (h : ℤ) {A : ℝ} (hA : 0 ≤ A) :
    ∀ᶠ n in atTop, ∀ l ∈ S20.logLevels c (s n),
      A * S20.tangentTime (s n) (Real.log c.shellRatio * ((l + h : ℤ) : ℝ)) ≤
        (s n).T * Real.exp (-c.exponents.a * (s n).N) := by
  have hR : (1 : ℝ) < c.shellRatio := by
    exact_mod_cast (show 1 < c.shellRatio from lt_of_lt_of_le (by decide) hs.1.2.2.2.2.2.2.2)
  have hlog := Real.log_pos hR
  have hN : Tendsto (fun n => ((s n).N : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hs.2.2.2.1
  have hlim : Tendsto (fun n => A * Real.exp (-(Real.log c.shellRatio * h)) *
      Real.exp (-((c.aPlus - c.exponents.a) * (s n).N))) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (hN.const_mul_atTop (sub_pos.2 hs.1.2.1))).const_mul
      (A * Real.exp (-(Real.log c.shellRatio * h)))
  filter_upwards [hlim.eventually (gt_mem_nhds one_pos)] with n hn l hl
  have hl1 : c.aPlus * (s n).N / Real.log c.shellRatio ≤ l :=
    Int.ceil_le.1 (Finset.mem_Icc.1 hl).1
  rw [div_le_iff₀ hlog] at hl1
  have hT := T_pos (s n)
  have he : Real.exp (-(Real.log c.shellRatio * ((l + h : ℤ) : ℝ))) ≤
      Real.exp (-(Real.log c.shellRatio * h)) *
        Real.exp (-((c.aPlus - c.exponents.a) * (s n).N)) *
          Real.exp (-c.exponents.a * (s n).N) := by
    rw [← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.2
    push_cast
    nlinarith
  calc A * S20.tangentTime (s n) (Real.log c.shellRatio * ((l + h : ℤ) : ℝ))
      ≤ A * ((s n).T * (Real.exp (-(Real.log c.shellRatio * h)) *
        Real.exp (-((c.aPlus - c.exponents.a) * (s n).N)) *
          Real.exp (-c.exponents.a * (s n).N))) := by
        unfold S20.tangentTime; gcongr
    _ = (s n).T * Real.exp (-c.exponents.a * (s n).N) *
        (A * Real.exp (-(Real.log c.shellRatio * h)) *
          Real.exp (-((c.aPlus - c.exponents.a) * (s n).N))) := by ring
    _ ≤ (s n).T * Real.exp (-c.exponents.a * (s n).N) * 1 := by gcongr
    _ = _ := mul_one _

/-- Actual stopped windows are functions of the finite prefix. -/
theorem window_eq_prefix {c : S20.ScaleParameters} {E : Experiment}
    (hE : S20.RawAdmissible c E) (h : ℤ) (j : ℕ) (b : Bool) (U : ℝ≥0) :
    ∀ᶠ n in atTop, ∀ x, ∀ t ∈ E.candidates n, ∀ l ∈ S20.logLevels c (E.parameters n),
      stopVector U ((S20.observeTangent (E.path n x) t
        (S20.tangentTime (E.parameters n) (Real.log c.shellRatio * ((l + h : ℤ) : ℝ)))
        (S20.tangentPerimeter (E.parameters n)
          (Real.log c.shellRatio * ((l + h : ℤ) : ℝ)))).windows j b) =
        prefixWindow c E n t (l + h) j b U (prefixReading E n x) := by
  obtain ⟨C, -, hC⟩ := hE.2.2.1
  filter_upwards [radius_le hE.1 h (add_nonneg (windowInner_nonneg j) U.coe_nonneg)]
    with n hn x t ht l hl
  have hrad := hn l hl
  have hint := (hC n).2.2.2 t ht
  refine window_congr (mul_pos (T_pos _) (Real.exp_pos _)) j b U (E.path n x 0) fun u hu a => ?_
  have h1 := abs_le.1 (hu.trans hrad)
  push_cast at h1
  have h2 : (0 : ℝ) < u := by linarith [h1.1, hint.1]
  have h3 : (u : ℝ) < (E.parameters n).T := by nlinarith [h1.2, hint.2]
  unfold S20.LargeParameters.T at h3
  exact prefixPath_reading E n x (by exact_mod_cast h2.le) (by exact_mod_cast h3.le) a

end CriticalFK.P1264
