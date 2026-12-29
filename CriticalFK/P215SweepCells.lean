import CriticalFK.P215ParentCells

/-! Full-cell recognition alternates with the parity of the sweep. -/
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint
open scoped Classical
namespace CriticalFK.P215
open S10

section
variable {J : AuxiliaryField} (C : P211.Ctx J) {W : S10.Wall}
  (hW : Occurs (walls false J) W) {s : Side} (hs : IsJordanWindow (sideWindow W s))
  {P : S10.Wall} {r : Side} (hP : EnclosingParent (walls true J) (W.side s) P r)
  (hNC : ∀ V, Occurs (walls true J) V → NoCrossing W V) {b : Bool}
  (hA : (closure (W.side s) ∩ (sideCarpet (walls true J) P r ∪ W.loop.trace)) \ {pole} =
    pt '' (asymmetricLayer (sideWindow W s) (baseMean W s) (P211.sg b) (baseField J W s)).trace)
include C hW hs hP hA

theorem sweep_even_fullCells (n : ℕ) (a : List ℕ) (ha : a.length = 2 * n)
    (hp : (sweepNode (sideWindow W s) (baseMean W s) (baseField J W s) a).present = true)
    (hl : (sweepNode (sideWindow W s) (baseMean W s) (baseField J W s) a).active = true) :
    FullCells (walls false J) (sweepNode (sideWindow W s) (baseMean W s) (baseField J W s) a) := by
  have hr := fullCells_of_carpet (C.val false) hW (N := P211.sideNode J W s)
    rfl hs.2 (C.car false W hW s)
  have hst := P211.st_all C hW hs hP hA n a ha hp hl
  exact fullCells_under (C.val false) hr hst.under
    (P214.sweepNode_domain_subset_root _ _ _ a) (C.nice false W hW s hs a hp hl).two hs.2

include hNC

theorem sweep_odd_fullCells (n : ℕ) : ∀ a : List ℕ, a.length = 2 * n + 1 →
    (sweepNode (sideWindow W s) (baseMean W s) (baseField J W s) a).present = true →
    (sweepNode (sideWindow W s) (baseMean W s) (baseField J W s) a).active = true →
    FullCells (walls true J) (sweepNode (sideWindow W s) (baseMean W s) (baseField J W s) a) := by
  induction n with
  | zero =>
    intro a ha hp hl
    obtain ⟨i, rfl⟩ := List.length_eq_one_iff.mp (by omega : a.length = 1)
    have hn : P211.Nice (P211.sideNode J W s) := C.nice false W hW s hs [] rfl rfl
    have hi := (P211.next_index hp).2.2
    have hch : P211.Nice (P211.ch (P211.sideNode J W s) i) :=
      P211.nice_ch (C.nice false W hW s hs [i] hp hl)
    have hkv := P211.root_kv C hW hs hP hA
    change FullCells (walls true J) (P211.ch (P211.sideNode J W s) i)
    by_cases hm : (P211.ch (P211.sideNode J W s) i).mean = baseMean W s + P211.sg b
    · exact fullCells_first_high C hW hs hP hNC hA hi hm
    · have hml : (P211.ch (P211.sideNode J W s) i).mean = baseMean W s - P211.sg b := by
        have hh := P211.ch_mean hn.two hi
        change (P211.ch (P211.sideNode J W s) i).mean = baseMean W s - 1 ∨
          (P211.ch (P211.sideNode J W s) i).mean = baseMean W s + 1 at hh
        rcases P211.sg_cases b with hb | hb <;> rcases hh with hh | hh <;>
          first | linarith | (exfalso; apply hm; linarith)
      exact fullCells_island C hW hch
        (P212.next_field (baseMean W s) (P211.sideNode J W s) i
          (liftAtWall J W) le_top rfl)
        (hs.2.subset (P202.cell_le' _ _ _)) ((hkv i hi).1 hml)
  | succ n ih =>
    intro a ha hp hl
    rcases List.eq_nil_or_concat a with rfl | ⟨e, k, rfl⟩
    · simp at ha
    rcases List.eq_nil_or_concat e with rfl | ⟨d, i, rfl⟩
    · simp at ha
    simp only [List.concat_eq_append] at ha hp hl ⊢
    have hd : d.length = 2 * n + 1 := by simp at ha; omega
    have he : (d ++ [i]).length = 2 * (n + 1) := by simp [hd]; omega
    have ek := P214.sweepNode_append_singleton (sideWindow W s) (baseMean W s)
      (baseField J W s) (d ++ [i]) k
    have ei := P214.sweepNode_append_singleton (sideWindow W s) (baseMean W s)
      (baseField J W s) d i
    have hp' := hp
    rw [ek] at hp'
    obtain ⟨hpe, hle, hk⟩ := P211.next_index hp'
    have hpe' := hpe
    rw [ei] at hpe'
    obtain ⟨hpd, hld, hi⟩ := P211.next_index hpe'
    have hnd : P211.Nice (sweepNode (sideWindow W s) (baseMean W s) (baseField J W s) d) :=
      C.nice false W hW s hs d hpd hld
    have hne : P211.Nice (sweepNode (sideWindow W s) (baseMean W s) (baseField J W s) (d ++ [i])) :=
      C.nice false W hW s hs (d ++ [i]) hpe hle
    have hna : P211.Nice (sweepNode (sideWindow W s) (baseMean W s) (baseField J W s) (d ++ [i] ++ [k])) :=
      C.nice false W hW s hs _ hp hl
    have hst := P211.st_all C hW hs hP hA (n + 1) (d ++ [i]) he hpe hle
    have hsg : restartSign (sideWindow W s) (baseMean W s) (P211.sg b)
        (baseField J W s) (d ++ [i]) =
        (sweepNode (sideWindow W s) (baseMean W s) (baseField J W s) d).mean - baseMean W s := by
      simp only [restartSign, List.append_eq_nil_iff, List.cons_ne_nil, and_false, ↓reduceIte,
        List.dropLast_concat]
    rw [ek] at hna ⊢
    by_cases hm : (P211.ch (sweepNode (sideWindow W s) (baseMean W s)
        (baseField J W s) (d ++ [i])) k).mean =
        (sweepNode (sideWindow W s) (baseMean W s) (baseField J W s) d).mean
    · have hk' := hk
      rw [ei] at hk'
      have hm' := hm
      rw [ei] at hm'
      have hU := P211.under_step (P211.under_refl _) hnd hi hk' hm' 
      rw [ei] at hna ⊢
      exact fullCells_under (C.val true) (ih d hd hpd hld) ⟨hU.sub, hU.up, hU.down⟩
        ((P202.cell_le' _ _ _).trans (P202.cell_le' _ _ _)) hna.two
        (hs.2.subset (P214.sweepNode_domain_subset_root _ _ _ d))
    · have hlow : (P211.ch (sweepNode (sideWindow W s) (baseMean W s)
          (baseField J W s) (d ++ [i])) k).mean =
          (sweepNode (sideWindow W s) (baseMean W s) (baseField J W s) (d ++ [i])).mean -
            restartSign (sideWindow W s) (baseMean W s) (P211.sg b) (baseField J W s) (d ++ [i]) := by
        have hsign := hst.sign
        have hc := P211.ch_mean hne.two hk
        simp only [hsg, hst.mean] at hsign hc ⊢
        rcases hsign with hsign | hsign <;> rcases hc with hc | hc <;>
          first | linarith | (exfalso; apply hm; linarith)
      exact fullCells_island C hW hna
        (P212.next_field (baseMean W s) _ k (liftAtWall J W) le_top hst.field)
        (hst.bdd.subset (P202.cell_le' _ _ _)) ((hst.kv k hk).1 hlow)

end
end CriticalFK.P215
