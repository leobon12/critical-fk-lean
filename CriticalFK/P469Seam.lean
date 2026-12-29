import CriticalFK.P291Time
import MoT.S15B2A

/-! The critical length clock on a single cut, including its endpoint values. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical

namespace CriticalFK.P469
open S41 MoT.S13V

variable {p : Cut} {s : Side} {e : CutData}

theorem timeMass_atom (hL : P291.Lst p s e)
    (hD : ∀ m, (e.out m).isSome → ∀ x, bank 2 (fieldAt e.out m) s.opp {x} = 0)
    (v : ℝ) : P291.tm e s {v} = 0 := by
  rw [P291.tm_apply (measurableSet_singleton v), ENNReal.tsum_eq_zero]
  intro m
  split_ifs with hm
  · rw [hL.tb_apply hm (measurableSet_singleton v)]
    have hs : ({x : ℝ | 0 < x ∧ (e.piece m).u s.opp x ∈ ({v} : Set ℝ)}).Subsingleton := by
      intro x hx y hy
      exact (runs_in (hL.piece m hm)).2.2.2.2.1.injOn hx.1 hy.1
        ((mem_singleton_iff.1 hx.2).trans (mem_singleton_iff.1 hy.2).symm)
    rcases hs.eq_empty_or_singleton with h | ⟨x, h⟩
    · rw [h, measure_empty]
    · rw [h, hD m hm]
  · rfl

theorem timeMass_Iic (hL : P291.Lst p s e)
    (hD : ∀ m, (e.out m).isSome → ∀ x, bank 2 (fieldAt e.out m) s.opp {x} = 0)
    (v : ℝ) : P291.tm e s (Iic v) = P291.tm e s (Iio v) := by
  rw [← Iio_union_right, measure_union (show Disjoint (Iio v) {v} from
    disjoint_singleton_right.2 (lt_irrefl v)) (measurableSet_singleton v),
    timeMass_atom hL hD, add_zero]

/-- Length along the curve, in the units of S04 at parameter two. -/
def seamClock (e : CutData) (s : Side) (t : ℝ) : ℝ := (P291.tm e s (Iio t)).toReal

theorem seamClock_continuous (hL : P291.Lst p s e)
    (hD : ∀ m, (e.out m).isSome → ∀ x, bank 2 (fieldAt e.out m) s.opp {x} = 0)
    (hF : chainLen 2 s.opp e.out < ⊤) : ContinuousOn (seamClock e s) (Icc 0 1) := by
  have hf : ∀ A : Set ℝ, P291.tm e s A < ⊤ := fun A =>
    (measure_mono (subset_univ A)).trans_lt (hL.tm_univ ▸ hF)
  exact ENNReal.continuousOn_toReal.comp
    (MoT.S15B2.clock_cont (timeMass_atom hL hD) (fun _ _ => hf _))
    (fun _ _ => (hf _).ne)

theorem seamClock_strictMono (hL : P291.Lst p s e)
    (hF : chainLen 2 s.opp e.out < ⊤)
    (hN : ∀ m, (e.out m).isSome → ∀ O : Set ℝ,
      IsOpen O → O.Nonempty → O ⊆ Ioi 0 → 0 < bank 2 (fieldAt e.out m) s.opp O) :
    StrictMonoOn (seamClock e s) (Icc 0 1) := by
  have hf : ∀ A : Set ℝ, P291.tm e s A < ⊤ := fun A =>
    (measure_mono (subset_univ A)).trans_lt (hL.tm_univ ▸ hF)
  have hm := MoT.S15B2.clock_mono (fun _ _ => hf _)
    (fun _ _ h0 hlt h1 => hL.tm_pos hN h0 hlt h1)
  intro a ha b hb hab
  exact (ENNReal.toReal_lt_toReal (hf _).ne (hf _).ne).2 (hm ha hb hab)

theorem seamClock_zero (hL : P291.Lst p s e) : seamClock e s 0 = 0 := by
  have h0 : P291.tm e s (Iio 0) = 0 :=
    measure_mono_null (t := (Ioo (0 : ℝ) 1)ᶜ)
      (fun _ hx h => (not_lt_of_ge h.1.le hx)) hL.tm_out
  simp only [seamClock, h0, ENNReal.toReal_zero]

theorem seamClock_one (hL : P291.Lst p s e) :
    seamClock e s 1 = (chainLen 2 s.opp e.out).toReal := by
  have h0 : P291.tm e s (Iio 1)ᶜ = 0 :=
    measure_mono_null (t := (Ioo (0 : ℝ) 1)ᶜ) (fun _ hx h => hx h.2) hL.tm_out
  have h := measure_add_measure_compl (μ := P291.tm e s) (measurableSet_Iio (a := 1))
  rw [h0, add_zero, hL.tm_univ] at h
  exact congrArg ENNReal.toReal h

theorem seamClock_bank (hL : P291.Lst p s e)
    (hD : ∀ m, (e.out m).isSome → ∀ x, bank 2 (fieldAt e.out m) s.opp {x} = 0)
    {m : ℕ} (hm : (e.out m).isSome) {x : ℝ} (hx : 0 < x) :
    seamClock e s ((e.piece m).u s.opp x) = (chainPos 2 e.out s.opp m x).toReal := by
  rw [hL.pos_eq hm hx, timeMass_Iic hL hD]
  rfl

/-- The first endpoint of a listed piece has its chain-prefix length. -/
theorem timeMass_start (hL : P291.Lst p s e) {m : ℕ} (hm : (e.out m).isSome) :
    P291.tm e s (Iio ((e.piece m).a s.opp)) = chainStart 2 e.out s.opp m := by
  rw [P291.tm_apply measurableSet_Iio, chainStart]
  apply tsum_congr
  intro j
  by_cases hj : (e.out j).isSome
  swap
  · simp only [hj, Bool.false_eq_true, ite_false, false_and]
  rw [ite_eq_left hj]
  by_cases hlt : lab e.out j < lab e.out m
  · rw [ite_eq_left ⟨hj, hlt⟩]
    exact hL.tb_all hj measurableSet_Iio fun v hv =>
      hv.2.trans_le (before hL.good (hL.piece j hj) (hL.piece m hm)
        ((hL.ord j m hj hm).1 hlt))
  · rw [ite_eq_right (fun h => hlt h.2)]
    have hle : (e.piece m).a s.opp ≤ (e.piece j).a s.opp :=
      not_lt.1 (fun h => hlt ((hL.ord j m hj hm).2 h))
    exact hL.tb_compl hj measurableSet_Iio (disjoint_left.2 fun v hv hv' =>
      (hle.trans_lt hv'.1).not_gt hv)

theorem seamClock_start (hL : P291.Lst p s e) {m : ℕ} (hm : (e.out m).isSome) :
    seamClock e s ((e.piece m).a s.opp) = (chainStart 2 e.out s.opp m).toReal := by
  rw [seamClock, timeMass_start hL hm]

/-- Distinct pieces of one side have distinct first endpoints. -/
theorem listed_start_injective (hL : P291.Lst p s e) {m j : ℕ}
    (hm : (e.out m).isSome) (hj : (e.out j).isSome)
    (h : (e.piece j).a s.opp = (e.piece m).a s.opp) : j = m := by
  have hp := hL.piece m hm
  have hq := hL.piece j hj
  obtain ⟨v, hv⟩ := nonempty_Ioo.2
    (lt_min (times hp s.opp).2.1 (h ▸ (times hq s.opp).2.1))
  exact hL.list.inj j m hj hm ((hL.idx j hj).trans (hL.idx m hm).symm)
    (overlap hL.good hq hp ⟨h ▸ hv.1, hv.2.trans_le (min_le_right _ _)⟩
      ⟨hv.1, hv.2.trans_le (min_le_left _ _)⟩)

/-- The second endpoint adds precisely this piece's trunk bank. -/
theorem timeMass_end (hL : P291.Lst p s e) {m : ℕ} (hm : (e.out m).isSome) :
    P291.tm e s (Iio ((e.piece m).b s.opp)) =
      chainStart 2 e.out s.opp m + len 2 s.opp (fieldAt e.out m) := by
  rw [P291.tm_apply measurableSet_Iio, chainStart,
    ← tsum_ite_eq m (fun _ => len 2 s.opp (fieldAt e.out m)), ← ENNReal.tsum_add]
  apply tsum_congr
  intro j
  by_cases hj : (e.out j).isSome
  swap
  · have hne : j ≠ m := by rintro rfl; exact hj hm
    simp only [hj, Bool.false_eq_true, ite_false, false_and, hne, add_zero]
  rw [ite_eq_left hj]
  rcases eq_or_ne j m with rfl | hne
  · simp only [lt_irrefl, and_false, ite_false, ite_true, zero_add]
    exact hL.tb_all hj measurableSet_Iio fun v hv => hv.2
  rw [ite_eq_right hne, add_zero]
  by_cases hlt : lab e.out j < lab e.out m
  · rw [ite_eq_left ⟨hj, hlt⟩]
    exact hL.tb_all hj measurableSet_Iio fun v hv =>
      (hv.2.trans_le (before hL.good (hL.piece j hj) (hL.piece m hm)
        ((hL.ord j m hj hm).1 hlt))).trans (times (hL.piece m hm) s.opp).2.1
  · rw [ite_eq_right (fun h => hlt h.2)]
    have hle : (e.piece m).a s.opp ≤ (e.piece j).a s.opp :=
      not_lt.1 (fun h => hlt ((hL.ord j m hj hm).2 h))
    have hlt' : (e.piece m).a s.opp < (e.piece j).a s.opp :=
      lt_of_le_of_ne hle (fun h => hne (listed_start_injective hL hm hj h.symm))
    have hb := before hL.good (hL.piece m hm) (hL.piece j hj) hlt'
    exact hL.tb_compl hj measurableSet_Iio (disjoint_left.2 fun v hv hv' =>
      (hb.trans_lt hv'.1).not_gt hv)


end CriticalFK.P469

#print axioms CriticalFK.P469.seamClock_continuous
#print axioms CriticalFK.P469.seamClock_strictMono
