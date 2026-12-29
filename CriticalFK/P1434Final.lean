import CriticalFK.P1434Sphere
import CriticalFK.P1434Trace
import CriticalFK.P1259Exists
import CriticalFK.F14LowerClock

/-! P1434: the repaired statement `P1434.Gap1`. Outside an event of small probability no balanced
word of a trunk of band at most `K` has a time interval of length `h/2` without two big rings; two
big rings are two distinct large interfaces met by the trunk. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal Classical
namespace CriticalFK.P1434

/-- An interval of time `h` of a word which is not thin contains two big letters. -/
theorem two_of_not_thin {ε h a b : ℝ} {p : ℕ} {w : F14.Word} (ha : 0 ≤ a) (hab : a + h ≤ b)
    (hb : b ≤ (w.length : ℝ) / F14.segmentBudget p) (hbig : 4 ≤ h * F14.segmentBudget p)
    (hw : w ∉ Thin ε (h/2) p) :
    ∃ i l : ℕ, TwoIn (Big (ε*p)) i l w ∧ a * F14.segmentBudget p ≤ i ∧
      ((i + l : ℕ) : ℝ) ≤ b * F14.segmentBudget p := by
  have hB : (0:ℝ) < F14.segmentBudget p := by exact_mod_cast F14.segmentBudget_pos p
  generalize hBe : (F14.segmentBudget p : ℝ) = B at *
  have h1 : b * B ≤ w.length := (le_div_iff₀ hB).1 hb
  have h2 : a * B + h * B ≤ b * B := by nlinarith
  have h3 : 0 ≤ a * B := by positivity
  have h4 := Nat.le_ceil (a * B)
  have h5 := Nat.ceil_lt_add_one h3
  have h6 := Nat.floor_le (show 0 ≤ b * B by linarith)
  have h7 := Nat.lt_floor_add_one (b * B)
  have h8 : ⌈a * B⌉₊ ≤ ⌊b * B⌋₊ := by
    have : (⌈a * B⌉₊ : ℝ) ≤ ⌊b * B⌋₊ := by linarith
    exact_mod_cast this
  obtain ⟨l, hl⟩ := Nat.exists_eq_add_of_le h8
  have hl' : (⌊b * B⌋₊ : ℝ) = ⌈a * B⌉₊ + l := by exact_mod_cast hl
  refine ⟨⌈a * B⌉₊, l, ?_, h4, by rw [← hl]; exact h6⟩
  by_contra h9
  refine hw ⟨⌈a * B⌉₊, l, ?_, ?_, h9⟩
  · rw [← hl]
    have : (⌊b * B⌋₊ : ℝ) ≤ w.length := h6.trans h1
    exact_mod_cast this
  · rw [hBe]; linarith

theorem budget_large (C : ℝ) (hC : 0 ≤ C) : ∀ᶠ p : ℕ in atTop, C ≤ (F14.segmentBudget p : ℝ) := by
  filter_upwards [F14.logClock_eventually_large C hC, eventually_ge_atTop 2] with p h1 h2
  exact h1.trans (F14.segmentBudget_clock_lower h2)

theorem B_large (C : ℝ) : ∀ᶠ n : ℕ in atTop, C ≤ S03.B n := by
  have h1 : Tendsto (fun n : ℕ => Real.sqrt n) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have h2 : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h3 := (h1.const_mul_atTop (show (0:ℝ) < 2 / Real.pi by positivity)).atTop_mul_atTop₀ h2
  exact h3.eventually_ge_atTop C

/-- **The repaired statement**, for the trunks of the definitions. -/
theorem Gap1_repaired (hP : S19.P10_6) (hL : S19.L10_7) (h1 : S09.C5_19)
    (h2 : S09.IntrinsicLengthCorrect) (h3 : S02.T1_1) (h4 : S08.P5_9) : CriticalFK.P1434.Gap1 := by
  intro K h hh η hη
  obtain ⟨ρ, hρ, hm⟩ := marks_central (P1259.CentralExists_of h1 h2 h3 h4) hP hL
    (A₀ := fun ρ p => Thin ρ (h/2) p) (fun θ hθ => thin_words (half_pos hh) hθ) K η hη
  have hE : (0:ℝ) < Real.exp (-(K+1:ℝ)) := Real.exp_pos _
  refine ⟨ρ * Real.exp (-(K+1:ℝ)), by positivity, ?_⟩
  obtain ⟨p₀, hp₀⟩ := eventually_atTop.1 (budget_large (4/h) (by positivity))
  have hB := B_large (((p₀:ℝ) + 1) / Real.exp (-(K+1:ℝ)))
  filter_upwards [hm, (tendsto_add_atTop_nat 1).eventually hB] with n hm hB
  refine (measure_mono ?_).trans hm
  rintro x ⟨i, hb, a, b, ha, hab, hbl, hno⟩
  obtain ⟨z, hz, hzi⟩ := List.mem_map.mp (List.getElem_mem (l := I01.sphereTrunks x) i.2)
  change (I01.sphereTrunks x)[i.1].band ≤ K at hb
  change b ≤ (I01.sphereTrunks x)[i.1].lifetime at hbl
  change ¬ LoopPair x (I01.sphereTrunks x)[i.1] a b _ at hno
  rw [← hzi] at hb hbl hno
  refine ⟨z, hz, hb, ?_⟩
  by_contra hw
  have hpos := (P1253.sphere_good P503.DiskEncoding_of x z hz).2
  have hlev : S03.B (n+1) * Real.exp (-(K+1:ℝ)) < z.1.perimeter :=
    P1259.level_of_band (P1259.B_nonneg _) hpos hb
  have hB0 : 0 < S03.B (n+1) := lt_of_lt_of_le (by positivity) hB
  have hbig : 4 ≤ h * F14.segmentBudget z.1.perimeter := by
    have h5 : ((p₀:ℝ) + 1) < z.1.perimeter := ((div_le_iff₀ hE).1 hB).trans_lt hlev
    have h6 : p₀ ≤ z.1.perimeter := by
      have : (p₀:ℝ) ≤ z.1.perimeter := by linarith
      exact_mod_cast this
    have h7 := (div_le_iff₀ hh).1 (hp₀ _ h6)
    linarith
  obtain ⟨j, l, h5, h6, h7⟩ := two_of_not_thin ha hab hbl hbig hw
  refine hno (loop_pair P503.DiskEncoding_of x z hz h5 h6 h7 ?_ hB0)
  rw [mul_assoc, mul_comm (Real.exp _)]
  exact mul_le_mul_of_nonneg_left hlev.le hρ.le

#print axioms Gap1_repaired
end CriticalFK.P1434
