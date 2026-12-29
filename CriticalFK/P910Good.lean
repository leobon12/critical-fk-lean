import CriticalFK.P910Data

/-! P910: along a raw coupling every address is robust from some index on. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P910
open S48 P658

variable {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] {T : TreeSpace Ω}

/-- The last survivor is small. -/
theorem rest_small {ε : ℝ} (hε : 0 < ε) {k : ℕ} (hk : 0 < k) {b : S08.SideLengths} {w : List F14.Step} {v : S07.CornerPath}
    (h : PathNearLate ε k b w v) : (rest b w : ℝ) < ε * k := by
  obtain ⟨⟨t, -, -, -, l, -, h1⟩, -⟩ := h
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  unfold rest
  cases hc : S08.runLengths b w with
  | none => simpa using mul_pos hε hk'
  | some c =>
    obtain ⟨i, hi⟩ := exists_nat_ge ((l t : ℝ) * F05.peelingTime k)
    have h2 := h1 (max i w.length) c (hi.trans (by exact_mod_cast le_max_left _ _))
      (by rw [List.take_of_length_le (le_max_right _ _)]; exact hc)
    simpa using h2

/-- What is used of `Numbers` for the sizes. -/
theorem size_near {Φ : FanSpace T Z} {X : ℕ → FanInput} {w : ℕ → Window} {z : Z} {d : ℕ} (h : NumberConvergence Φ X w z d)
    {a : List ℕ} (ha : a.length ≤ d) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n in atTop, ∃ J, I01.joinedDisk (X n).1.2 = some J ∧ ∃ c,
      fanFrom J (X n).2 (w n) a = some c ∧ |(c.disk.filling.1 : ℝ) / (X n).1.1 - Φ.size z a| < ε ∧
      (a.length < d → PathNearLate ε c.disk.filling.1 (callerSplit (seeded J (X n).2) c) (callerSteps (seeded J (X n).2) c) (Φ.path z a)) := by
  filter_upwards [h a ha ε hε] with n ⟨J, hJ, c, hc, h1⟩
  exact ⟨J, hJ, c, hc, h1.1, h1.2.2.2.2.2.2.2⟩

theorem robust_step {Φ : FanSpace T Z} {X : ℕ → FanInput} {w : ℕ → Window} {z : Z} {d : ℕ} (h0 : Tendsto (fun n => (X n).1.1) atTop atTop)
    (h : NumberConvergence Φ X w z d) (hs : ∀ a, 0 < Φ.size z a) (b : List ℕ) (i m : ℕ) (hb : b.length < d) :
    ∀ᶠ n in atTop, ∃ J, I01.joinedDisk (X n).1.2 = some J ∧ ∃ p c c', fanFrom J (X n).2 (w n) b = some p ∧
      fanFrom J (X n).2 (w n) (b ++ [i]) = some c ∧ fanFrom J (X n).2 (w n) (b ++ [i + m]) = some c' ∧ 0 < c'.disk.filling.1 ∧
      rest (callerSplit (seeded J (X n).2) p) (callerSteps (seeded J (X n).2) p) < c.disk.filling.1 := by
  have hl (j : ℕ) : (b ++ [j]).length ≤ d := by simp; omega
  have s0 := hs b; have s1 := hs (b ++ [i]); have s2 := hs (b ++ [i + m])
  obtain ⟨ε, e0, e1, e2, e3, e4⟩ : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ ε < Φ.size z b ∧ ε < Φ.size z (b ++ [i + m]) ∧
      ε * (Φ.size z b + 2) < Φ.size z (b ++ [i]) := by
    refine ⟨min (1 / 2) (min (Φ.size z b / 2) (min (Φ.size z (b ++ [i + m]) / 2) (Φ.size z (b ++ [i]) / (2 * (Φ.size z b + 2))))),
      by positivity, ?_, ?_, ?_, ?_⟩
    · exact (min_le_left _ _).trans_lt (by norm_num)
    · exact ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (by linarith)
    · exact ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))).trans_lt (by linarith)
    · refine (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))) (by positivity)).trans_lt ?_
      have : Φ.size z (b ++ [i]) / (2 * (Φ.size z b + 2)) * (Φ.size z b + 2) = Φ.size z (b ++ [i]) / 2 := by field_simp
      linarith
  filter_upwards [size_near h hb.le e0, size_near h (hl i) e0, size_near h (hl (i + m)) e0, h0.eventually_gt_atTop 0]
    with n hn1 hn2 hn3 hP
  obtain ⟨J, hJ, p, hp, p1, p2⟩ := hn1
  obtain ⟨J1, hJ1, c, hc, c1, -⟩ := hn2
  obtain ⟨J2, hJ2, c', hc', c1', -⟩ := hn3
  obtain rfl := Option.some.inj (hJ.symm.trans hJ1)
  obtain rfl := Option.some.inj (hJ.symm.trans hJ2)
  have hP' : (0 : ℝ) < (X n).1.1 := by exact_mod_cast hP
  rw [abs_lt] at p1 c1 c1'
  have q1 : (0 : ℝ) < p.disk.filling.1 := by
    have : 0 < (p.disk.filling.1 : ℝ) / (X n).1.1 := by linarith
    exact (div_pos_iff_of_pos_right hP').1 this
  have q2 : (0 : ℝ) < c'.disk.filling.1 := by
    have : 0 < (c'.disk.filling.1 : ℝ) / (X n).1.1 := by linarith
    exact (div_pos_iff_of_pos_right hP').1 this
  refine ⟨J, hJ, p, c, c', hp, hc, hc', by exact_mod_cast q2, ?_⟩
  have r1 := rest_small e0 (by exact_mod_cast q1) (p2 hb)
  have r2 : (p.disk.filling.1 : ℝ) < (Φ.size z b + ε) * (X n).1.1 := by
    rw [← div_lt_iff₀ hP']; linarith
  have r3 : (Φ.size z (b ++ [i]) - ε) * (X n).1.1 < c.disk.filling.1 := by
    rw [← lt_div_iff₀ hP']; linarith
  have r4 : ε * (p.disk.filling.1 : ℝ) < ε * ((Φ.size z b + ε) * (X n).1.1) := mul_lt_mul_of_pos_left r2 e0
  have r5 : ε * ((Φ.size z b + ε) * (X n).1.1) ≤ (Φ.size z (b ++ [i]) - ε) * (X n).1.1 := by
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ hP'.le
    nlinarith
  exact_mod_cast r1.trans (r4.trans (r5.trans_lt r3))

/-- **Robustness.** -/
theorem robust_eventually {Φ : FanSpace T Z} {X : ℕ → FanInput} {w : ℕ → Window} {z : Z} {d : ℕ}
    (h0 : Tendsto (fun n => (X n).1.1) atTop atTop) (h : NumberConvergence Φ X w z d) (hs : ∀ a, 0 < Φ.size z a) (a : List ℕ)
    (ha : a.length ≤ d) (m : ℕ) : ∀ᶠ n in atTop, ∀ J, I01.joinedDisk (X n).1.2 = some J → Robust J (X n).2 (w n) a m := by
  have key : ∀ c ∈ a.inits.toFinset, ∀ᶠ n in atTop, ∀ J, I01.joinedDisk (X n).1.2 = some J → ∀ b i, c = b ++ [i] →
      ∃ p c c', fanFrom J (X n).2 (w n) b = some p ∧ fanFrom J (X n).2 (w n) (b ++ [i]) = some c ∧
        fanFrom J (X n).2 (w n) (b ++ [i + m]) = some c' ∧ 0 < c'.disk.filling.1 ∧
        rest (callerSplit (seeded J (X n).2) p) (callerSteps (seeded J (X n).2) p) < c.disk.filling.1 := by
    intro c hc
    have hc' : c <+: a := by simpa using hc
    rcases List.eq_nil_or_concat c with rfl | ⟨b, i, rfl⟩
    · exact .of_forall fun n J _ b i e => by simp at e
    · rw [List.concat_eq_append] at *
      have hl := hc'.length_le
      simp only [List.length_append, List.length_singleton] at hl
      filter_upwards [robust_step h0 h hs b i m (by omega)] with n ⟨J, hJ, hn⟩ J' hJ' b' i' e
      obtain rfl := Option.some.inj (hJ.symm.trans hJ')
      obtain ⟨rfl, e'⟩ := List.append_inj' e rfl
      obtain rfl : i = i' := by simpa using e'
      exact hn
  filter_upwards [(eventually_all_finset _).2 key] with n hn J hJ b i hb
  exact hn _ (by simpa using hb) J hJ b i rfl

/-- The root caller has the whole disk. -/
theorem root_filling {D : S08.Filling} {J : I01.JoinedDisk D.1 D.2} {u : I01.Seeds} {w : Window}
    {c : I01.FanCaller (ST1.representative J.sample.1)} (h : fanFrom J u w [] = some c) : c.disk.filling = D := by
  have h1 : startCaller J u w = c := Option.some.inj h
  rw [← h1]
  cases w <;> rfl

end CriticalFK.P910
