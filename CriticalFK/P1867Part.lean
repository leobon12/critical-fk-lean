import CriticalFK.P1867Arc
import CriticalFK.P1311Coords
import CriticalFK.P1341Neutral

/-! P1867: the part of a slice of a ring between two fractions belongs to an explicit shape; fair marks. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1867
open I01 P1823 P1377

/-- The place of the fraction s of the interval (U,V). -/
def cutAt (U V : ℝ) (s : ℚ) : ℝ := U + max (s : ℝ) 0 * (V - U)

/-- The shape of the part between the fractions s and t of the slice (U,V) of the ring over b. -/
def partShape (b : S12.Address) (left : Bool) (U V : ℝ) (s t : ℚ) : Shape :=
  if cutAt U V s < cutAt U V t ∧ cutAt U V s < 1 then
    (4, b, (ends left (cutAt U V s) (min (cutAt U V t) 1)).1, (ends left (cutAt U V s) (min (cutAt U V t) 1)).2) else (0, [], 0, 0)

theorem slice_none {n : ℕ+} {M : ST1.Decorated n} {R : RingPanel M} {lo hi : ℕ} (h : ∀ i, lo ≤ R.baseIndex i → ¬ R.baseIndex i < hi) :
    R.slice lo hi = ∅ := by
  refine eq_empty_of_forall_notMem fun y hy => ?_
  obtain ⟨t, ht⟩ := mem_iUnion.mp hy
  obtain ⟨⟨i, h1, h2, -⟩, -⟩ := mem_iUnion.mp ht
  exact h i h1 h2

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω}
variable {b : S12.Address} {left : Bool} {ρ : ℝ} {R : ∀ j, RingPanel (ST1.representative (p.finite j ω).2.1.1.1)}

/-- **The part of a slice of a ring.** -/
theorem RingRun.part (H : RingRun p ω b left ρ R) {U V : ℝ} (hU : 0 ≤ U) (hUV : U < V) {s t : ℚ}
    (hc : cutAt U V s = 1 → V = 1 ∧ s = 1) {start stop : ℕ → ℕ}
    (h1 : ∀ᶠ j in atTop, start j = ⌊((R j).outer : ℝ) * U⌋₊) (h2 : ∀ᶠ j in atTop, stop j = ⌊((R j).outer : ℝ) * V⌋₊) {A : Parts p ω}
    (hA : ∀ᶠ j in atTop, A j = (R j).slice (start j + ⌊(s : ℝ) * (stop j - start j : ℕ)⌋₊) (start j + ⌊(t : ℝ) * (stop j - start j : ℕ)⌋₊)) :
    Follows p ω A (partShape b left U V s t) := by
  have hO := H.outer_top
  have hO0 := hO.eventually_gt_atTop 0
  have hV : 0 < V := hU.trans_lt hUV
  have e1 : ∀ W : ℝ, 0 ≤ W → Tendsto (fun j => (⌊((R j).outer : ℝ) * W⌋₊ : ℝ) / (R j).outer) atTop (𝓝 W) := by
    intro W hW
    have h := P1311.floor_limit hO (y := fun j => ((R j).outer : ℝ) * W) (l := W)
      (tendsto_const_nhds.congr' (hO0.mono fun j hj => by field_simp))
    rwa [max_eq_left hW] at h
  have e2 : Tendsto (fun j => ((stop j - start j : ℕ) : ℝ) / (R j).outer) atTop (𝓝 (V - U)) := by
    have h := P1311.natsub_limit hO (e1 V hV.le) (e1 U hU)
    rw [max_eq_left (sub_pos.2 hUV).le] at h
    exact h.congr' (by filter_upwards [h1, h2] with j a1 a2; rw [a1, a2])
  have e3 : ∀ q : ℚ, Tendsto (fun j => ((start j + ⌊(q : ℝ) * (stop j - start j : ℕ)⌋₊ : ℕ) : ℝ) / (R j).outer) atTop (𝓝 (cutAt U V q)) := by
    intro q
    have h := P1311.floor_limit hO (y := fun j => (q : ℝ) * (stop j - start j : ℕ)) (l := q * (V - U))
      ((e2.const_mul _).congr fun j => by ring)
    have e : max ((q : ℝ) * (V - U)) 0 = max (q : ℝ) 0 * (V - U) := by
      rw [max_mul_of_nonneg _ _ (sub_pos.2 hUV).le, zero_mul]
    rw [e] at h
    refine ((e1 U hU).add h).congr' ?_
    filter_upwards [h1] with j a1
    rw [a1]; push_cast; ring
  have hlo : 0 ≤ cutAt U V s := add_nonneg hU (mul_nonneg (le_max_right _ _) (sub_pos.2 hUV).le)
  unfold partShape
  split_ifs with h
  · have := H.arc (e3 s) (e3 t) hlo h.2 h.1 hA
    simpa [Follows] using this
  · have key : ∀ᶠ j in atTop, A j = ∅ := by
      rcases not_and_or.1 h with h | h
      · have hst : max (t : ℝ) 0 ≤ max (s : ℝ) 0 := by
          by_contra hn
          exact h (by unfold cutAt; nlinarith [mul_lt_mul_of_pos_right (not_le.1 hn) (sub_pos.2 hUV)])
        filter_upwards [hA] with j hj
        rw [hj]
        refine slice_none fun i a1 a2 => absurd (a1.trans_lt a2) (not_lt.2 (Nat.add_le_add_left ?_ _))
        have hN : (0 : ℝ) ≤ (stop j - start j : ℕ) := Nat.cast_nonneg _
        have e4 : ⌊max (s : ℝ) 0 * (stop j - start j : ℕ)⌋₊ ≤ ⌊(s : ℝ) * (stop j - start j : ℕ)⌋₊ := by
          rcases le_total (s : ℝ) 0 with h | h
          · rw [max_eq_right h, zero_mul, Nat.floor_zero]; exact Nat.zero_le _
          · rw [max_eq_left h]
        exact (Nat.floor_le_floor (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans hst) hN)).trans e4
      · rcases (not_lt.1 h).eq_or_lt with h0 | h0
        · obtain ⟨rfl, rfl⟩ := hc h0.symm
          filter_upwards [hA, H.base, h1, h2] with j hj hb a1 a2
          have a3 : stop j = (R j).outer := by rw [a2, mul_one, Nat.floor_natCast]
          have a4 : start j ≤ stop j := by rw [a1, a2]; exact Nat.floor_le_floor (mul_le_mul_of_nonneg_left hUV.le (Nat.cast_nonneg _))
          rw [hj]
          refine slice_none fun i a5 _ => ?_
          rw [Rat.cast_one, one_mul, Nat.floor_natCast, Nat.add_sub_cancel' a4, a3] at a5
          exact absurd (hb i) (not_lt.2 a5)
        · filter_upwards [hA, H.base, (e3 s).eventually_const_lt h0, hO0] with j hj hb a1 a2
          rw [hj]
          refine slice_none fun i a5 _ => ?_
          rw [one_lt_div a2] at a1
          exact absurd (hb i) (not_lt.2 ((by exact_mod_cast a1.le : (R j).outer ≤ _).trans a5))
    simpa [Follows] using key

/-! Fair marks. -/

/-- No rational affine relation between two different neutral marks. -/
def Fair (m : MosaicMarks) : Prop := ∀ k k' : ℕ, k ≠ k' → ∀ q r : ℚ, m.1 (4, [], k) ≠ (q : ℝ) + (r : ℝ) * m.1 (4, [], k')

theorem fair_measurable : MeasurableSet {m | Fair m} := by
  have e : {m | Fair m} = ⋂ k : ℕ, ⋂ k' : ℕ, ⋂ _ : k ≠ k', ⋂ q : ℚ, ⋂ r : ℚ,
      {m : MosaicMarks | m.1 (4, [], k) = (q : ℝ) + (r : ℝ) * m.1 (4, [], k')}ᶜ := by
    ext m; simp [Fair]
  have h : ∀ k : ℕ, Measurable fun m : MosaicMarks => m.1 (4, [], k) := fun k => (measurable_pi_apply _).comp measurable_fst
  rw [e]
  exact .iInter fun k => .iInter fun k' => .iInter fun _ => .iInter fun q => .iInter fun r =>
    (measurableSet_eq_fun (h k) (measurable_const.add (measurable_const.mul (h k')))).compl

theorem fair_ae : ∀ᵐ m ∂mosaicMarkLaw, Fair m := by
  have h2 : ∀ᵐ u ∂seedsLaw, ∀ k k', k ≠ k' → ∀ q r : ℚ, u (4, [], k) ≠ (q : ℝ) + (r : ℝ) * u (4, [], k') := by
    refine ae_all_iff.2 fun k => ae_all_iff.2 fun k' => ae_all_iff.2 fun hk => ?_
    have hi := (iIndepFun_infinitePi (P := fun _ : SeedKey => seedLaw) (X := fun _ => id)
      (fun _ => measurable_id)).indepFun (i := (4, [], k)) (j := (4, [], k')) (by simpa using hk)
    have mk : ∀ i : SeedKey, Measurable fun u : Seeds => id (u i) := fun i => measurable_pi_apply i
    have hm := (indepFun_iff_map_prod_eq_prod_map_map (mk _).aemeasurable (mk _).aemeasurable).1 hi
    have e : ∀ i : SeedKey, (Measure.infinitePi fun _ : SeedKey => seedLaw).map (fun u => id (u i)) = seedLaw :=
      fun i => (measurePreserving_eval_infinitePi (fun _ : SeedKey => seedLaw) i).map_eq
    rw [e, e] at hm
    have h := P1341.no_relation
    rw [← hm] at h
    exact ae_of_ae_map ((mk _).prodMk (mk _)).aemeasurable h
  exact Measure.quasiMeasurePreserving_fst.ae h2

/-- A mark is not rational. -/
theorem Fair.irrational {m : MosaicMarks} (h : Fair m) (k : ℕ) (q : ℚ) : m.1 (4, [], k) ≠ q := by
  have := h k (k + 1) (Nat.succ_ne_self k).symm q 0
  simpa using this

/-- **A cut at the end of the ring** happens only at the end of the last chunk. -/
theorem Fair.cut {m : MosaicMarks} (h : Fair m) {t u : MosaicTime} (ht : t.Interior m) (hu : u.Interior m) (jt : t.isJumpCut = false)
    (ju : u.isJumpCut = false) (h0 : 0 ≤ mosaicTime m t) (h1 : mosaicTime m u ≤ 1) (h2 : mosaicTime m t < mosaicTime m u)
    (hs : ∀ lo hi lo' hi' k, t = .mark lo hi k → u = .mark lo' hi' k → lo = lo' ∧ hi = hi') {s : ℚ}
    (hc : cutAt (mosaicTime m t) (mosaicTime m u) s = 1) : mosaicTime m u = 1 ∧ s = 1 := by
  obtain ⟨s', hs'⟩ : ∃ s' : ℚ, s' = max s 0 := ⟨_, rfl⟩
  have es : max (s : ℝ) 0 = s' := by rw [hs']; push_cast; rfl
  unfold cutAt at hc
  rw [es] at hc
  have back : s' = 1 → s = 1 := fun h => by
    rcases max_choice s 0 with h' | h' <;> rw [h'] at hs' <;> rw [← h, hs']
    rw [hs'] at h; norm_num at h
  cases t with
  | stop => exact absurd h1 (not_le.2 h2)
  | beforeJump i => simp [MosaicTime.isJumpCut] at jt
  | afterJump i => simp [MosaicTime.isJumpCut] at jt
  | start => cases u with
    | start => simp [mosaicTime] at h2
    | beforeJump i => simp [MosaicTime.isJumpCut] at ju
    | afterJump i => simp [MosaicTime.isJumpCut] at ju
    | stop =>
      refine ⟨rfl, back ?_⟩
      simp only [mosaicTime] at hc
      have : (s' : ℝ) = 1 := by linarith
      exact_mod_cast this
    | mark lo hi k =>
      exfalso
      obtain ⟨-, u1, -, -⟩ := hu
      have u1 : (lo : ℝ) < hi := by exact_mod_cast u1
      simp only [mosaicTime, zero_add, sub_zero] at hc
      have hs0 : (s' : ℝ) ≠ 0 := fun h => by rw [h, zero_mul] at hc; exact zero_ne_one hc
      refine h.irrational k ((1 / s' - lo) / (hi - lo)) ?_
      have : (hi : ℝ) - lo ≠ 0 := by linarith
      push_cast
      field_simp
      linarith
  | mark lo hi k =>
    obtain ⟨-, t1, -, -⟩ := ht
    have t1 : (lo : ℝ) < hi := by exact_mod_cast t1
    have t2 : (hi : ℝ) - lo ≠ 0 := by linarith
    cases u with
    | start => exfalso; simp only [mosaicTime] at h2 h0; linarith
    | beforeJump i => simp [MosaicTime.isJumpCut] at ju
    | afterJump i => simp [MosaicTime.isJumpCut] at ju
    | stop =>
      refine ⟨rfl, back ?_⟩
      simp only [mosaicTime] at hc h2
      have h3 : ((s' : ℝ) - 1) * (1 - (lo + (hi - lo) * m.1 (4, [], k))) = 0 := by linarith
      rcases mul_eq_zero.1 h3 with h3 | h3
      · have : (s' : ℝ) = 1 := by linarith
        exact_mod_cast this
      · linarith
    | mark lo' hi' k' =>
      exfalso
      obtain ⟨-, u1, -, -⟩ := hu
      have u1 : (lo' : ℝ) < hi' := by exact_mod_cast u1
      have u2 : (hi' : ℝ) - lo' ≠ 0 := by linarith
      have hk : k ≠ k' := by
        rintro rfl
        obtain ⟨rfl, rfl⟩ := hs _ _ _ _ _ rfl rfl
        exact lt_irrefl _ h2
      simp only [mosaicTime] at hc
      by_cases h3 : (s' : ℝ) = 1
      · refine h.irrational k' ((1 - lo') / (hi' - lo')) ?_
        rw [h3] at hc
        push_cast
        field_simp
        linarith
      · have h4 : 1 - (s' : ℝ) ≠ 0 := fun h => h3 (by linarith)
        refine h k k' hk (((1 - s' * lo') / (1 - s') - lo) / (hi - lo)) (-(s' * (hi' - lo')) / ((1 - s') * (hi - lo))) ?_
        push_cast
        field_simp
        linarith

end CriticalFK.P1867
#print axioms CriticalFK.P1867.RingRun.part
#print axioms CriticalFK.P1867.fair_ae
#print axioms CriticalFK.P1867.Fair.cut
