import CriticalFK.P282Median
import CriticalFK.P469ListOrder
import MoT.S13MI

/-! Uniqueness of the median-normalized, decreasing-length lists. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical

namespace CriticalFK.P469
open S41 S44 MoT.S13M

structure SamePiece (d d' : CutData) (k k' : ℕ) : Prop where
  idx : d'.idx k' = d.idx k
  region : (d'.piece k').U = (d.piece k).U
  chart : EqOn (d.piece k).F (d'.piece k').F (closure half)
  first : (d.piece k).a = (d'.piece k').a
  last : (d.piece k).b = (d'.piece k').b
  field : fieldAt d.out k = fieldAt d'.out k'

theorem numbered_match {p : RawChain (Dec hWin 1)} {s t : Side} {d d' : CutData}
    (hG : Chords p) (hd : Lists 2 p s d) (hd' : Lists 2 p s d')
    (hN : Numbered t d) (hN' : Numbered t d')
    (hD' : ∀ k, (d'.out k).isSome → P282.Dil 2 (fieldAt d'.out k))
    {k : ℕ} (hk : (d.out k).isSome) :
    ∃ k', (d'.out k').isSome ∧ SamePiece d d' k k' := by
  obtain ⟨k', a, hk', ha, hi, hU, hH, hR, -, hA, hB, hP, hF⟩ := hd.match hG hd' hk
  have he : a = 1 := by
    have hm := (hN k hk).1
    rw [hF, S13R1.dl, P282.median_dil (hD' k' hk') ha, (hN' k' hk').1,
      mul_one] at hm
    exact inv_eq_one.1 hm
  subst a
  refine ⟨k', hk', hi, hU, ?_, hA, hB, ?_⟩
  · intro z hz
    rcases half_cases hz with ⟨w, hw, rfl⟩ | ⟨r, rfl⟩ | rfl
    · simpa using hH w hw
    · simpa using hR r
    · exact hP
  · simpa only [S13R1.dl_one] using hF

theorem numbered_lists_matching {p : RawChain (Dec hWin 1)} {s t : Side} {d d' : CutData}
    (hG : Chords p) (hd : Lists 2 p s d) (hd' : Lists 2 p s d')
    (hN : Numbered t d) (hN' : Numbered t d')
    (hD' : ∀ k, (d'.out k).isSome → P282.Dil 2 (fieldAt d'.out k)) :
    (∀ k, (d.out k).isSome ↔ (d'.out k).isSome) ∧
      ∀ k, (d.out k).isSome → SamePiece d d' k k := by
  choose f hf hM using fun k : {k // (d.out k).isSome} =>
    numbered_match hG hd hd' hN hN' hD' k.property
  have hD : ∀ k, (d.out k).isSome → P282.Dil 2 (fieldAt d.out k) := by
    intro k hk
    rw [(hM ⟨k, hk⟩).field]
    exact hD' _ (hf ⟨k, hk⟩)
  choose f' hf' hM' using fun k : {k // (d'.out k).isSome} =>
    numbered_match hG hd' hd hN' hN hD k.property
  let E : {k // (d.out k).isSome} ≃ {k // (d'.out k).isSome} :=
    { toFun := fun k => ⟨f k, hf k⟩
      invFun := fun k => ⟨f' k, hf' k⟩
      left_inv := fun k => Subtype.ext (hd.2.1 _ _ (hf' _) k.property
        ((hM' _).idx.trans (hM k).idx) ((hM' _).region.trans (hM k).region))
      right_inv := fun k => Subtype.ext (hd'.2.1 _ _ (hf _) k.property
        ((hM _).idx.trans (hM' k).idx) ((hM _).region.trans (hM' k).region)) }
  have hEq : ∀ k, (E k).val = k.val := by
    apply numbered_equiv_eq
      (fun k hk j hj => ((hN k hk).2.2 j hj).1)
      (fun k hk j hj => ((hN' k hk).2.2 j hj).1) E
    intro i j
    rw [← numbered_lt_iff (fun k hk => (hN' k hk).2.2) _ _ (E i).property (E j).property,
      ← numbered_lt_iff (fun k hk => (hN k hk).2.2) _ _ i.property j.property]
    change len 2 t (fieldAt d'.out (f j)) < len 2 t (fieldAt d'.out (f i)) ↔ _
    rw [← (hM j).field, ← (hM i).field]
  refine ⟨fun k => ⟨fun hk => ?_, fun hk => ?_⟩, fun k hk => ?_⟩
  · have he := hEq ⟨k, hk⟩
    change f ⟨k, hk⟩ = k at he
    exact he ▸ hf ⟨k, hk⟩
  · have he := hEq (E.symm ⟨k, hk⟩)
    rw [E.apply_symm_apply] at he
    simpa only [← he] using (E.symm ⟨k, hk⟩).property
  · have he := hEq ⟨k, hk⟩
    change f ⟨k, hk⟩ = k at he
    simpa only [he] using hM ⟨k, hk⟩

theorem numbered_lists_eq {p : RawChain (Dec hWin 1)} {s t : Side} {d d' : CutData}
    (hG : Chords p) (hd : Lists 2 p s d) (hd' : Lists 2 p s d')
    (hN : Numbered t d) (hN' : Numbered t d')
    (hD' : ∀ k, (d'.out k).isSome → P282.Dil 2 (fieldAt d'.out k)) :
    d.out = d'.out ∧ ∀ k, (d.out k).isSome → SamePiece d d' k k := by
  obtain ⟨hS, hM⟩ := numbered_lists_matching hG hd hd' hN hN' hD'
  refine ⟨funext fun k => ?_, hM⟩
  by_cases hk : (d.out k).isSome
  · have hk' := (hS k).1 hk
    have hord : ∀ j, (d.out j).isSome →
        (lab d.out j < lab d.out k ↔ lab d'.out j < lab d'.out k) := by
      intro j hj
      rw [hd.2.2.2 j k hj hk, hd'.2.2.2 j k ((hS j).1 hj) hk',
        (hM j hj).idx, (hM k hk).idx,
        ← (hM j hj).first, ← (hM k hk).first]
    have hstart : chainStart 2 d.out t k = chainStart 2 d'.out t k := by
      apply tsum_congr
      intro j
      by_cases hj : (d.out j).isSome
      · simp only [hj, (hS j).1 hj, true_and, hord j hj, (hM j hj).field]
      · have hj' : ¬ (d'.out j).isSome := fun h => hj ((hS j).2 h)
        simp [hj, hj']
    have hl : lab d.out k = lab d'.out k :=
      (hN k hk).2.1.trans ((congrArg ENNReal.toReal hstart).trans (hN' k hk').2.1.symm)
    obtain ⟨⟨l, f⟩, hf⟩ := Option.isSome_iff_exists.1 hk
    obtain ⟨⟨l', f'⟩, hf'⟩ := Option.isSome_iff_exists.1 hk'
    have hfield := (hM k hk).field
    simp only [lab, hf, hf', Option.map_some, Option.getD_some] at hl
    simp only [fieldAt, hf, hf', Option.map_some, Option.getD_some] at hfield
    rw [hf, hf', hl, hfield]
  · have hk' : ¬ (d'.out k).isSome := fun h => hk ((hS k).2 h)
    rw [Option.not_isSome_iff_eq_none.1 hk, Option.not_isSome_iff_eq_none.1 hk']

end CriticalFK.P469

#print axioms CriticalFK.P469.numbered_lists_matching
