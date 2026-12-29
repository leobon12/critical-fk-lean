import CriticalFK.P574Assemble

/-! A run in a large polygon can only stop after a large displacement or a long time. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P576
open I01 S08 P574

/-! ### The stopping rule -/

lemma next_int {s : ℕ} {a : F14.Step} (h : a.Valid s) :
    ((a.next s : ℕ) : ℤ) = s + a.increment := by
  cases a with
  | bridge side j =>
    have := h.1
    simp only [F14.Step.next, F14.Step.increment]; omega
  | face side runs =>
    have := h.2
    simp only [F14.Step.next, F14.Step.increment]; omega

lemma segment_end {p : ℕ} : ∀ (t s : ℕ) (w : F14.Word), F14.IsSegmentFrom p t s w →
    ((F14.endPerimeter s w : ℕ) : ℤ) = s + (w.map F14.Step.increment).sum ∧
      (w.length < t → ¬ F14.InBand p (F14.endPerimeter s w)) := by
  intro t
  induction t with
  | zero =>
    intro s w h
    obtain rfl : w = [] := h
    simp [F14.endPerimeter]
  | succ t ih =>
    intro s w h
    cases w with
    | nil => exact ⟨by simp [F14.endPerimeter],fun _ => h⟩
    | cons a w =>
      obtain ⟨-,h2,h3⟩ := h
      obtain ⟨h4,h5⟩ := ih _ _ h3
      refine ⟨?_,fun hl => h5 (by simpa using hl)⟩
      simp only [F14.endPerimeter, h4, next_int h2, List.map_cons, List.sum_cons]
      ring

lemma sum_moves (w : F14.Word) : (w.map F14.Step.increment).sum =
    ∑ i ∈ Finset.range w.length, (moveCoord ((w.map forgetStep)[i]?.getD (.left,0)) 0 +
      moveCoord ((w.map forgetStep)[i]?.getD (.left,0)) 1) := by
  induction w with
  | nil => simp
  | cons a w ih =>
    rw [List.length_cons, Finset.sum_range_succ']
    simp only [List.map_cons, List.sum_cons, List.getElem?_cons_succ, List.getElem?_cons_zero,
      Option.getD_some, ← ih]
    rw [add_comm]
    congr 1
    unfold forgetStep moveCoord
    cases a.side <;> simp

/-- A run which stops before its budget has moved by a quarter of its polygon. -/
lemma stop_displacement {F : S08.Filling} {i : ℕ} {coins : List Bool} {T : SegmentTrace}
    (hT : segmentFrom F i coins = some T) (r : HelperRun) (hr : r.trace = T) (tail : List RawMove)
    (hlt : T.steps.length < F14.segmentBudget F.1) :
    ∃ a : Fin 2, (F.1 : ℝ) ≤ 4 * |(walk (r.increment tail) T.steps.length a : ℝ)| := by
  unfold segmentFrom at hT
  split_ifs at hT with h0
  obtain ⟨E,hE,rfl⟩ := Option.map_eq_some_iff.mp hT
  set c := diskCode E fun k => coins[k]?.getD false with hc
  have hwf : c.WellFormed := (P503.DiskEncoding_of.1 F.1 E _).1
  have hper : c.perimeter = F.1 := (code_sides E _).2
  have hseg := F14.segment_from c.perimeter (F14.segmentBudget c.perimeter) c
    (by rw [hper]; omega) hwf
  obtain ⟨h1,h2⟩ := segment_end _ _ _ hseg
  have hlen : (balancedTrace c).steps.length = (S19.balancedSegment c).word.length := trace_length c
  have h3 := h2 (by rw [hper]; rw [← hper] at hlt ⊢; exact hlen ▸ hlt)
  rw [sum_moves, Finset.sum_add_distrib] at h1
  have hw : ∀ a : Fin 2, walk (r.increment tail) (balancedTrace c).steps.length a =
      ∑ i ∈ Finset.range (S19.balancedSegment c).word.length,
        moveCoord (((S19.balancedSegment c).word.map forgetStep)[i]?.getD (.left,0)) a := by
    intro a
    unfold walk
    rw [hlen]
    refine Finset.sum_congr rfl fun i hi => ?_
    congr 1
    have hi' : i < (balancedTrace c).steps.length := by rw [hlen]; exact Finset.mem_range.mp hi
    unfold HelperRun.increment
    rw [hr, ← trace_word c, List.map_map]
    simp only [List.getElem?_map, List.getElem?_eq_getElem hi', Option.map_some, Option.getD_some,
      Function.comp_apply]
  set X := fun a : Fin 2 => walk (r.increment tail) (balancedTrace c).steps.length a with hX
  have hq : ∀ q, q = c.perimeter → ¬ F14.InBand q
      (F14.endPerimeter c.perimeter (S19.balancedSegment c).word) := by rintro _ rfl; exact h3
  have h3' := hq F.1 hper.symm
  have h4 : ((F14.endPerimeter c.perimeter (S19.balancedSegment c).word : ℕ) : ℤ) =
      F.1 + (X 0 + X 1) := by
    rw [hX]; simp only [hw]
    exact h1.trans (congrArg (fun q : ℕ => (q : ℤ) + _) hper)
  have h5 : (F.1 : ℤ) ≤ 2 * |X 0 + X 1| := by
    unfold F14.InBand at h3'
    generalize F14.endPerimeter c.perimeter (S19.balancedSegment c).word = e at h3' h4
    generalize X 0 + X 1 = v at h4 ⊢
    rcases abs_cases v with ⟨h6,h7⟩ | ⟨h6,h7⟩ <;> rw [h6] <;> omega
  have h6 : (F.1 : ℤ) ≤ 4 * |X 0| ∨ (F.1 : ℤ) ≤ 4 * |X 1| := by
    have := abs_add_le (X 0) (X 1); omega
  rcases h6 with h6 | h6
  · exact ⟨0,by exact_mod_cast h6⟩
  · exact ⟨1,by exact_mod_cast h6⟩

/-! ### The budget -/

lemma budget_large (K : ℝ) (hK : 0 ≤ K) : ∃ r₀ : ℝ, ∀ r ≥ r₀, ∀ q : ℕ,
    3 * (K+1) * perAt r ≤ q → K * r < F14.segmentBudget q := by
  refine ⟨max 100 (4*(K+1)^2), fun r hr q hq => ?_⟩
  have hr1 : 100 ≤ r := (le_max_left _ _).trans hr
  have hr2 : 4*(K+1)^2 ≤ r := (le_max_right _ _).trans hr
  have hr0 : 0 < r := by linarith
  have hpi := Real.pi_gt_three
  have hlr : 1 < Real.log r := by
    rw [Real.lt_log_iff_exp_lt hr0]; linarith [Real.exp_one_lt_d9]
  have hP : 0 < perAt r := by unfold perAt; positivity
  have hq0 : (0:ℝ) < q := lt_of_lt_of_le (by positivity) hq
  have hPr : (2 / Real.pi^2) * r ≤ perAt r := by
    unfold perAt; exact le_mul_of_one_le_right (by positivity) hlr.le
  have hq2 : 2 ≤ q := by
    have h1 : (2 / Real.pi^2) * r * 3 ≤ q := by nlinarith
    have h2 : Real.pi^2 < 10 := by nlinarith [Real.pi_lt_d2]
    have h3 : (2:ℝ) ≤ q := by
      refine le_trans ?_ h1
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]; nlinarith
    exact_mod_cast h3
  have hq1 : (2:ℝ) ≤ q := by exact_mod_cast hq2
  have hlq : 0 < Real.log q := Real.log_pos (by linarith)
  have hfl := Nat.lt_floor_add_one (F14.timeUnit q)
  have hb : (⌊F14.timeUnit q⌋₊ : ℝ) ≤ F14.segmentBudget q := by
    exact_mod_cast le_max_right 1 ⌊F14.timeUnit q⌋₊
  suffices h : (K+1) * r ≤ F14.timeUnit q by nlinarith
  unfold F14.timeUnit
  rw [le_div_iff₀ hlq]
  by_cases hc : (q:ℝ) ≤ r^3
  · have h1 : Real.log q ≤ 3 * Real.log r := by
      calc _ ≤ Real.log (r^3) := Real.log_le_log hq0 hc
        _ = _ := by rw [Real.log_pow]; norm_num
    calc (K+1) * r * Real.log q ≤ (K+1) * r * (3 * Real.log r) := by gcongr
      _ = (Real.pi^2/2) * (3 * (K+1) * perAt r) := by unfold perAt; field_simp
      _ ≤ _ := by gcongr
  · have hsq : Real.log q ≤ 2 * √q := by
      have := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hq0)
      rw [Real.log_sqrt hq0.le] at this; linarith
    have h2 : (K+1) * r ≤ √q := by
      refine Real.le_sqrt_of_sq_le ?_
      have h3 : r^3 ≤ q := (not_le.mp hc).le
      nlinarith [sq_nonneg r, mul_le_mul_of_nonneg_right hr2 (sq_nonneg r)]
    have h4 : √q * √q = q := Real.mul_self_sqrt hq0.le
    calc (K+1) * r * Real.log q ≤ √q * (2 * √q) := by gcongr
      _ = 2 * q := by rw [mul_left_comm, h4]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by nlinarith) hq0.le

end CriticalFK.P576
