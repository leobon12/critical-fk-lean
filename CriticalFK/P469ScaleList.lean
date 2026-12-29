import CriticalFK.P469ListMove
import CriticalFK.P285Bead
import MoT.S08JH

/-! Canonical cut lists when a constant is added to the quantum field. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical

namespace CriticalFK.P469
open S41 S44 MoT.S13M

def shiftChain (c : ℝ) (r : RawChain HField) : RawChain HField :=
  fun k => (r k).map fun p => (Real.exp c * p.1, shift p.2 c)

def shiftList (c : ℝ) (d : CutData) : CutData :=
  ⟨d.idx, d.piece, shiftChain c d.out⟩

theorem shiftChain_some (c : ℝ) (r : RawChain HField) (k : ℕ) :
    (shiftChain c r k).isSome = (r k).isSome := by simp [shiftChain]

theorem shiftChain_lab (c : ℝ) (r : RawChain HField) (k : ℕ) :
    lab (shiftChain c r) k = Real.exp c * lab r k := by
  cases he : r k <;> simp [shiftChain, lab, he]

theorem shiftChain_field (c : ℝ) {r : RawChain HField} {k : ℕ}
    (hk : (r k).isSome) : fieldAt (shiftChain c r) k = shift (fieldAt r k) c := by
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 hk
  simp [shiftChain, fieldAt, hp]

theorem shiftList_of {p : Cut} {s : Side} {d : CutData}
    (hd : Lists 2 p.raw s d) (c : ℝ) :
    Lists 2 (Cut.raw (shift p.1 c, p.2)) s (shiftList c d) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k l g hk
    obtain ⟨⟨l', g'⟩, he, hp⟩ := Option.map_eq_some_iff.1 hk
    obtain ⟨i, h, curves, hi, hpiece, hfield⟩ := hd.1 k l' g' he
    obtain ⟨hi0, _, rfl, rfl⟩ := P291.raw_some hi
    refine ⟨0, shift p.1 c, fun _ => p.2, ?_, hpiece, ?_⟩
    · change Cut.raw (shift p.1 c, p.2) (d.idx k) = _
      rw [hi0]
      exact P291.raw_zero _
    · have hg : shift g' c = g := congrArg Prod.snd hp
      rw [← hg, hfield]
      exact (S08J.chg_shift (S13S1.conf_piece hpiece) p.1 c).symm
  · intro k j hk hj hi hu
    exact hd.2.1 k j ((shiftChain_some c d.out k) ▸ hk)
      ((shiftChain_some c d.out j) ▸ hj) hi hu
  · intro i l h curves hi p' hp
    obtain ⟨rfl, _, _, rfl⟩ := P291.raw_some hi
    obtain ⟨k, hk, hi, hu⟩ := hd.2.2.1 0 0 p.1 _ (P291.raw_zero p) p' hp
    exact ⟨k, by simpa only [shiftList, shiftChain_some] using hk, hi, hu⟩
  · intro k j hk hj
    change lab (shiftChain c d.out) k < lab (shiftChain c d.out) j ↔ _
    rw [shiftChain_lab, shiftChain_lab, mul_lt_mul_iff_right₀ (Real.exp_pos c),
      P291.lab_raw (shift p.1 c, p.2) p, P291.lab_raw (shift p.1 c, p.2) p]
    exact hd.2.2.2 k j ((shiftChain_some c d.out k) ▸ hk)
      ((shiftChain_some c d.out j) ▸ hj)

theorem chainStart_shift (c : ℝ) (r : RawChain HField) (s : Side) (k : ℕ) :
    chainStart 2 (shiftChain c r) s k =
      ENNReal.ofReal (Real.exp c) * chainStart 2 r s k := by
  unfold chainStart
  rw [← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro j
  simp only [shiftChain_some, shiftChain_lab,
    mul_lt_mul_iff_right₀ (Real.exp_pos c)]
  by_cases h : (r j).isSome ∧ lab r j < lab r k
  · rw [ite_eq_left h, ite_eq_left h, shiftChain_field c h.1, P285.len_shift]
    norm_num
  · rw [ite_eq_right h, ite_eq_right h, mul_zero]

theorem numbered_shift {t : Side} {d : CutData} (hN : Numbered t d) (c : ℝ) :
    Numbered t (shiftList c d) := by
  intro k hk
  have hk' : (d.out k).isSome := (shiftChain_some c d.out k) ▸ hk
  change medianRadius 2 (fieldAt (shiftChain c d.out) k) = 1 ∧
    lab (shiftChain c d.out) k = (chainStart 2 (shiftChain c d.out) t k).toReal ∧ _
  rw [shiftChain_field c hk', P285.med_shift, shiftChain_lab, chainStart_shift,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos c).le]
  refine ⟨(hN k hk').1, congrArg (Real.exp c * ·) (hN k hk').2.1, ?_⟩
  intro j hj
  obtain ⟨hj', hlt⟩ := (hN k hk').2.2 j hj
  refine ⟨by simpa only [shiftList, shiftChain_some] using hj', ?_⟩
  change len 2 t (fieldAt (shiftChain c d.out) k) <
    len 2 t (fieldAt (shiftChain c d.out) j)
  rw [shiftChain_field c hk', shiftChain_field c hj', P285.len_shift, P285.len_shift]
  exact (ENNReal.mul_lt_mul_iff_right
    (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne' ENNReal.ofReal_ne_top).2 hlt

theorem dil_shift {h : HField} (hD : P282.Dil 2 h) (c : ℝ) :
    P282.Dil 2 (shift h c) := by
  intro a ha
  rw [S08J.chg_shift (conf_mul_half ha), P285.lenM_shift, hD a ha,
    P285.lenM_shift, Measure.map_smul _ (measurable_const_mul _).aemeasurable]

theorem cutList_shift {x : Duo} {curve : Curve} {s t : Side} {d : CutData}
    (hd : Lists 2 (Cut.raw (x.1, curve)) s d) (hN : Numbered t d)
    (hD : ∀ k, (d.out k).isSome → P282.Dil 2 (fieldAt d.out k))
    (hG : Chords (Cut.raw (x.1, curve))) (c : ℝ) :
    let e := cutList s t (shift x.1 c, x.2) curve
    e.out = shiftChain c d.out ∧ ∀ k, (d.out k).isSome →
      EqOn (e.piece k).F (d.piece k).F (closure half) ∧
      psiIn (e.piece k) x.2 = psiIn (d.piece k) x.2 := by
  dsimp only
  have hd' := shiftList_of hd c
  have hn' := numbered_shift hN c
  have hs := cutList_spec (s := s) (t := t) (x := (shift x.1 c, x.2))
    (c := curve) ⟨shiftList c d, hd', hn'⟩
  have hg' : Chords (Cut.raw (shift x.1 c, curve)) := by
    intro i l h curves hi
    obtain ⟨_, _, _, rfl⟩ := P291.raw_some hi
    exact hG 0 0 x.1 _ (P291.raw_zero (x.1, curve))
  have hf' : ∀ k, ((shiftList c d).out k).isSome →
      P282.Dil 2 (fieldAt (shiftList c d).out k) := by
    intro k hk
    have hk' : (d.out k).isSome := (shiftChain_some c d.out k) ▸ hk
    change P282.Dil 2 (fieldAt (shiftChain c d.out) k)
    rw [shiftChain_field c hk']
    exact dil_shift (hD k hk') c
  obtain ⟨he, hm⟩ := numbered_lists_eq hg' hs.1 hd' hs.2 hn' hf'
  refine ⟨he, fun k hk => ?_⟩
  have hk' : ((cutList s t (shift x.1 c, x.2) curve).out k).isSome := by
    rw [he]
    simpa only [shiftList, shiftChain_some] using hk
  refine ⟨(hm k hk').chart, ?_⟩
  unfold psiIn
  apply Lib.PullAddCongr.pullAdd_congr
  intro z hz
  exact congrArg value ((hm k hk').chart (subset_closure ⟨z, hz, rfl⟩))

end CriticalFK.P469

#print axioms CriticalFK.P469.cutList_shift
