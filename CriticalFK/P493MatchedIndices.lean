import CriticalFK.P493Perimeter

/-! Distinct limit jump labels eventually refer to distinct finite pieces. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P493
open S48

theorem component_time_side {B : S07.Branch S05.D} {t : ℝ≥0} {a : S07.Side}
    {c : S05.PinchDisk S05.D} (hc : S07.jumpComponent B t a = some c) :
    c.time = t ∧ c.side = S07.toBool a := by
  unfold S07.jumpComponent at hc
  split_ifs at hc with he
  obtain ⟨c', h', ht, ha⟩ := Nat.find_spec he
  obtain rfl : c' = c := Option.some.inj (h'.symm.trans hc)
  exact ⟨ht, ha⟩

theorem piece_time_side {S : StepData} {j : ℕ} {c : S05.PinchDisk S05.D}
    (hc : S.piece j = some c) :
    ∃ a, S07.jumpEnumeration S.path j = some (c.time, a) ∧ S07.toBool a = c.side := by
  unfold StepData.piece at hc
  cases he : S07.jumpEnumeration S.path j with
  | none => simp [he] at hc
  | some z =>
    simp only [he] at hc
    obtain ⟨ht, ha⟩ := component_time_side hc
    exact ⟨z.2, by simpa only [ht] using he, ha.symm⟩

theorem piece_index_eq {S : StepData} {j l : ℕ} {c c' : S05.PinchDisk S05.D}
    (hc : S.piece j = some c) (hc' : S.piece l = some c')
    (ht : c.time = c'.time) (hs : c.side = c'.side) : j = l := by
  obtain ⟨a, ha, hside⟩ := piece_time_side hc
  obtain ⟨a', ha', hside'⟩ := piece_time_side hc'
  have he : a = a' := by cases a <;> cases a' <;> simp_all [S07.toBool]
  apply (P142.isJumpEnumeration.2 S.path).2 j l (c.time, a) ha
  simpa only [ht, he] using ha'

theorem level_step_distinct {Ω : Type} [MeasurableSpace Ω]
    {T : TreeSpace Ω} {ω : Ω} {L : LevelData} (hL : Level T ω L)
    {j l : ℕ} (hj : (T.piece ω j).isSome) (hl : (T.piece ω l).isSome) (hne : j ≠ l) :
    ∀ᶠ n in atTop, L.step j n ≠ L.step l n := by
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp hj
  obtain ⟨c', hc'⟩ := Option.isSome_iff_exists.mp hl
  by_cases hs : c.side = c'.side
  · have ht : c.time ≠ c'.time := fun ht => hne (piece_index_eq hc hc' ht hs)
    have hdist : 0 < |(c.time : ℝ) - c'.time| :=
      abs_pos.mpr (sub_ne_zero.mpr (fun h => ht (NNReal.coe_injective h)))
    let ε := |(c.time : ℝ) - c'.time| / 3
    have hε : 0 < ε := div_pos hdist (by norm_num)
    filter_upwards [hL.2.2.2.2.2.1 j c hc ε hε,
      hL.2.2.2.2.2.1 l c' hc' ε hε] with n hn hn'
    intro he
    obtain ⟨a, -, s, b, -, -, -, -, htime, -⟩ := hn
    obtain ⟨a', -, s', b', -, -, -, -, htime', -⟩ := hn'
    rw [← he] at htime'
    have htri := abs_sub_le (c.time : ℝ) (S08.stepTime (L.size n) (L.step j n)) c'.time
    rw [abs_sub_comm (c.time : ℝ) (S08.stepTime (L.size n) (L.step j n))] at htri
    dsimp [ε] at *
    linarith
  · filter_upwards [hL.2.2.2.2.2.1 j c hc 1 zero_lt_one,
      hL.2.2.2.2.2.1 l c' hc' 1 zero_lt_one] with n hn hn'
    intro he
    obtain ⟨a, ha, s, b, hstep, -, hside, -⟩ := hn
    obtain ⟨a', ha', s', b', hstep', -, hside', -⟩ := hn'
    have hss : s = s' := Option.some.inj (hstep.symm.trans (he ▸ hstep'))
    apply hs
    rw [← ha, ← ha', ← hside, ← hside', hss]

#print axioms level_step_distinct
end CriticalFK.P493
