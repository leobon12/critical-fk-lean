import CriticalFK.P432Path2
import CriticalFK.P432Fit
import CriticalFK.P437Sides
import CriticalFK.P430Palm
import CriticalFK.P430Quant

/-! P432, part 11 (chains of surfaces): sums over the beads of a chain, as measurable functions of the chain of surfaces. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT
open MoT.S05M5 (Occ ob eq_some exists_iso occMap ob_map lab_map)
open CriticalFK.S41 (len bank chainLen afterBead beforeBead)
open CriticalFK.P291 (Nice cr bank_atom bank_full bank_apply len_bank)
open CriticalFK.P437 (Cod code2 Ruled upto leng tot)
open scoped ENNReal NNReal Classical

namespace CriticalFK.P432

/-! ## Codes exist -/

theorem bank_dil {h : HField} (H : Nice h) (s : Side) {a : ℝ} (ha : 0 < a) {B : Set ℝ} (hB : B ⊆ Ioi 0) (hm : MeasurableSet B) :
    bank 2 (chg 2 hWin (mulChart (a : ℂ)) h) s B = bank 2 h s ((fun x => a * x) '' B) := by
  have hB' : (fun x => a * x) '' B ⊆ Ioi 0 := by rintro _ ⟨x, hx, rfl⟩; exact mul_pos ha (hB hx)
  have hm' : MeasurableSet ((fun x => a * x) '' B) := (Homeomorph.mulLeft₀ a ha.ne').measurableEmbedding.measurableSet_image.2 hm
  have hs : (fun x => s.sign * x) '' B ⊆ ({0}ᶜ : Set ℝ) := P291.img_ne s hB
  have hs' : MeasurableSet ((fun x => s.sign * x) '' B) := (P291.rf s).measurableEmbedding.measurableSet_image.2 hm
  rw [bank_apply _ _ hB hm, bank_apply _ _ hB' hm', (P291.cr_dil H.cg ha).2 _ hs hs', image_image, image_image]
  congr 2
  exact image_congr fun x _ => by ring

theorem bank_ruled {g : HField} (H : Nice g) (s : Side) (hf : len 2 s g < ⊤) : Ruled s g := by
  have hu : ∀ h : HField, tot s h = len 2 s h := fun h => (len_bank h s).symm
  refine ⟨fun a ha r hr => ?_, fun a ha => ?_, fun a b ha hab => ?_, fun l hl hl' => ?_⟩
  · unfold upto
    rw [bank_dil H s ha Ioo_subset_Ioi_self measurableSet_Ioo]
    congr 1
    rw [image_mul_left_Ioo ha, mul_zero]
  · rw [hu, hu]; exact P291.len_dil H s ha
  · unfold upto
    have h1 : Ioo 0 b = Ioo 0 a ∪ Ico a b ∨ a = 0 := by
      rcases ha.eq_or_lt with h | h
      · exact Or.inr h.symm
      · exact Or.inl (Ioo_union_Ico_eq_Ioo h hab.le).symm
    have hbt : bank 2 g s (Ioo 0 a) ≠ ⊤ := ((measure_mono (subset_univ _)).trans_lt (len_bank g s ▸ hf)).ne
    have hp : 0 < bank 2 g s (Ioo a b) := bank_full H s isOpen_Ioo (nonempty_Ioo.2 hab) fun x hx => ha.trans_lt hx.1
    have h2 : bank 2 g s (Ioo 0 a) + bank 2 g s (Ioo a b) ≤ bank 2 g s (Ioo 0 b) := by
      rw [← measure_union (disjoint_left.2 fun x hx hx' => hx.2.not_gt hx'.1) measurableSet_Ioo]
      exact measure_mono (union_subset (Ioo_subset_Ioo_right hab.le) (Ioo_subset_Ioo_left ha))
    exact (ENNReal.lt_add_right hbt hp.ne').trans_le h2
  · rw [hu] at hl'
    have hlt : l ≠ ⊤ := hl'.ne_top
    have hb : ENNReal.ofReal l.toReal < bank 2 g s (Ioi 0) := by
      rw [ENNReal.ofReal_toReal hlt]
      rw [len_bank, P291.bank_restrict, Measure.restrict_apply_univ] at hl'; exact hl'
    have h0 : 0 < l.toReal := ENNReal.toReal_pos hl.ne' hlt
    have : IsFiniteMeasure (bank 2 g s) := ⟨len_bank g s ▸ hf⟩
    have h1 := P430.q_len (m := bank 2 g s) (bank_atom H s) hb h0
    set a := P430.q (bank 2 g s) l.toReal
    have ha : 0 < a := by
      by_contra h
      rw [Ioc_eq_empty (not_lt.2 (not_lt.1 h)), measure_empty] at h1
      exact (ENNReal.ofReal_pos.2 h0).ne h1
    refine ⟨a, ha, ?_⟩
    unfold upto
    rw [← ENNReal.ofReal_toReal hlt, ← h1, ← Ioo_union_right ha]
    exact le_antisymm (measure_mono subset_union_left) ((measure_union_le _ _).trans (by rw [bank_atom H, add_zero]))

/-- A chain which is seen completely. -/
structure Gd (G : Set HField) (r : RawChain HField) : Prop where
  mem : ∀ n p, r n = some p → p.2 ∈ G
  fin : ∀ s, chainLen 2 s r < ⊤
  diff : Diff r

variable {G : Set HField}

theorem Gd.at {r : RawChain HField} (H : Gd G r) {n : ℕ} (hn : (r n).isSome) : fieldAt r n ∈ G := by
  obtain ⟨l, e⟩ := MoT.S13V.some_eq hn; exact H.mem n _ e

/-- What the set of fields has to satisfy. -/
structure Ok (G : Set HField) : Prop where
  inv : P291.Inv G
  fin : ∀ h ∈ G, ∀ s, len 2 s h < ⊤

theorem Gd.cod (hG : Ok G) {r : RawChain HField} (H : Gd G r) : Cod (plainBeads 2 r) := by
  have hr : ∀ i : Occ r, Ruled .left (ob r i) := fun i => by
    have h := H.mem i _ (eq_some r i)
    exact bank_ruled (hG.inv.nice _ h) .left (hG.fin _ h .left)
  have T : S05M5.Tidy (tot .left) r := by
    refine ⟨fun i => (hr i).pos, fun i => ?_, fun i j h => Subtype.ext (H.diff i j i.2 j.2 h)⟩
    refine lt_of_le_of_lt ?_ (H.fin .left)
    refine (P437.pre_le _ r i).trans (le_of_eq (tsum_congr fun j => ?_))
    unfold S05M5.len
    cases r j with
    | none => rfl
    | some p => exact (len_bank p.2 .left).symm
  refine ⟨_, ⟨S05M5.tidy_map (Bead.of 2) r (fun j => (hr j).leng_eq.symm) T, fun i => ?_⟩, rfl⟩
  obtain ⟨j, rfl⟩ := (occMap (Bead.of 2) r).surjective i
  rw [ob_map]; exact (hr j).of_nform

/-! ## The same surfaces -/

theorem iso_of {r r' : RawChain HField} (h : plainBeads 2 r = plainBeads 2 r') : ∃ e : Occ r ≃ Occ r',
    (∀ j, Bead.of 2 (ob r j) = Bead.of 2 (ob r' (e j))) ∧ ∀ i j : Occ r, lab r i < lab r j ↔ lab r' (e i) < lab r' (e j) := by
  obtain ⟨e, e1, e2⟩ := exists_iso (Quotient.exact h : SameChain (r.map (Bead.of 2)) (r'.map (Bead.of 2)))
  refine ⟨(occMap (Bead.of 2) r).trans (e.trans (occMap (Bead.of 2) r').symm), fun j => ?_, fun i j => ?_⟩
  · have h1 := e1 (occMap (Bead.of 2) r j)
    obtain ⟨j', hj'⟩ := (occMap (Bead.of 2) r').surjective (e (occMap (Bead.of 2) r j))
    simp only [Equiv.trans_apply]
    rw [← hj', ob_map, ob_map] at h1
    rw [← hj', Equiv.symm_apply_apply]; exact h1
  · have h1 := e2 (occMap (Bead.of 2) r i) (occMap (Bead.of 2) r j)
    obtain ⟨i', hi'⟩ := (occMap (Bead.of 2) r').surjective (e (occMap (Bead.of 2) r i))
    obtain ⟨j', hj'⟩ := (occMap (Bead.of 2) r').surjective (e (occMap (Bead.of 2) r j))
    simp only [Equiv.trans_apply]
    rw [← hi', ← hj', lab_map, lab_map, lab_map, lab_map] at h1
    rw [← hi', ← hj', Equiv.symm_apply_apply, Equiv.symm_apply_apply]; exact h1

theorem before_some {r : RawChain HField} {n m : ℕ} : (beforeBead r n m).isSome ↔ (r m).isSome ∧ lab r m < lab r n := by
  unfold beforeBead; split_ifs with h <;> simp [h]
theorem before_eq {r : RawChain HField} {n m : ℕ} (h : lab r m < lab r n) : beforeBead r n m = r m := ite_eq_left h

section Iso
variable {r r' : RawChain HField} (e : Occ r ≃ Occ r') (h1 : ∀ j, Bead.of 2 (ob r j) = Bead.of 2 (ob r' (e j)))
  (h2 : ∀ i j : Occ r, lab r i < lab r j ↔ lab r' (e i) < lab r' (e j))
include h1 h2

theorem after_same (n : Occ r) : plainBeads 2 (afterBead r n) = plainBeads 2 (afterBead r' (e n)) := by
  let f : Occ (afterBead r n) → Occ r := fun j => ⟨j, (after_some.1 j.2).1⟩
  have hl : ∀ j : Occ (afterBead r n), lab r n < lab r j := fun j => (after_some.1 j.2).2
  have hl' : ∀ j, lab r' (e n) < lab r' (e (f j)) := fun j => (h2 n (f j)).1 (hl j)
  refine same_plain (fun j => ⟨e (f j), after_some.2 ⟨(e (f j)).2, hl' j⟩⟩) (fun j j' h => ?_) (fun i => ?_) (fun j => ?_) fun i j => ?_
  · have h3 : (e (f j) : ℕ) = e (f j') := congrArg (fun x => x.1) h
    have h4 : f j = f j' := e.injective (Subtype.ext h3)
    have h5 : (f j : ℕ) = f j' := congrArg (fun x => x.1) h4
    exact Subtype.ext h5
  · obtain ⟨hi, hi'⟩ := after_some.1 i.2
    obtain ⟨j, hj⟩ := e.surjective ⟨i, hi⟩
    have hj' : lab r n < lab r j := (h2 n j).2 (by rw [hj]; exact hi')
    have h3 : (e j : ℕ) = i := congrArg (fun x => x.1) hj
    exact ⟨⟨j, after_some.2 ⟨j.2, hj'⟩⟩, Subtype.ext h3⟩
  · have a1 : ob (afterBead r n) j = ob r (f j) := ob_eq (after_eq (hl j))
    have a2 : ob (afterBead r' (e n)) ⟨e (f j), after_some.2 ⟨(e (f j)).2, hl' j⟩⟩ = ob r' (e (f j)) := ob_eq (after_eq (hl' j))
    rw [a1, a2]; exact h1 _
  · show _ ↔ lab (afterBead r' (e n)) (e (f i)) < lab (afterBead r' (e n)) (e (f j))
    rw [lab_eq (after_eq (hl i)), lab_eq (after_eq (hl j)), lab_eq (after_eq (hl' i)), lab_eq (after_eq (hl' j))]; exact h2 (f i) (f j)

theorem before_same (n : Occ r) : plainBeads 2 (beforeBead r n) = plainBeads 2 (beforeBead r' (e n)) := by
  let f : Occ (beforeBead r n) → Occ r := fun j => ⟨j, (before_some.1 j.2).1⟩
  have hl : ∀ j : Occ (beforeBead r n), lab r j < lab r n := fun j => (before_some.1 j.2).2
  have hl' : ∀ j, lab r' (e (f j)) < lab r' (e n) := fun j => (h2 (f j) n).1 (hl j)
  refine same_plain (fun j => ⟨e (f j), before_some.2 ⟨(e (f j)).2, hl' j⟩⟩) (fun j j' h => ?_) (fun i => ?_) (fun j => ?_) fun i j => ?_
  · have h3 : (e (f j) : ℕ) = e (f j') := congrArg (fun x => x.1) h
    have h4 : f j = f j' := e.injective (Subtype.ext h3)
    have h5 : (f j : ℕ) = f j' := congrArg (fun x => x.1) h4
    exact Subtype.ext h5
  · obtain ⟨hi, hi'⟩ := before_some.1 i.2
    obtain ⟨j, hj⟩ := e.surjective ⟨i, hi⟩
    have hj' : lab r j < lab r n := (h2 j n).2 (by rw [hj]; exact hi')
    have h3 : (e j : ℕ) = i := congrArg (fun x => x.1) hj
    exact ⟨⟨j, before_some.2 ⟨j.2, hj'⟩⟩, Subtype.ext h3⟩
  · have a1 : ob (beforeBead r n) j = ob r (f j) := ob_eq (before_eq (hl j))
    have a2 : ob (beforeBead r' (e n)) ⟨e (f j), before_some.2 ⟨(e (f j)).2, hl' j⟩⟩ = ob r' (e (f j)) := ob_eq (before_eq (hl' j))
    rw [a1, a2]; exact h1 _
  · show _ ↔ lab (beforeBead r' (e n)) (e (f i)) < lab (beforeBead r' (e n)) (e (f j))
    rw [lab_eq (before_eq (hl i)), lab_eq (before_eq (hl j)), lab_eq (before_eq (hl' i)), lab_eq (before_eq (hl' j))]; exact h2 (f i) (f j)

theorem cons_same (h : HField) : plainBeads 2 (cons' h r) = plainBeads 2 (cons' h r') := by
  let F : Occ (cons' h r) → ℕ := fun j => match j with
    | ⟨0, _⟩ => 0
    | ⟨n + 1, hn⟩ => e ⟨n, cons_some.1 hn⟩ + 1
  have hF : ∀ j, (cons' h r' (F j)).isSome := fun j => by
    obtain ⟨n, hn⟩ := j
    cases n with
    | zero => rfl
    | succ n => exact cons_some.2 (e ⟨n, cons_some.1 hn⟩).2
  refine same_plain (fun j => ⟨F j, hF j⟩) (fun j j' h => ?_) (fun i => ?_) (fun j => ?_) fun i j => ?_
  · have h : F j = F j' := congrArg Subtype.val h
    obtain ⟨n, hn⟩ := j; obtain ⟨n', hn'⟩ := j'
    cases n <;> cases n'
    · rfl
    · exact absurd h (Nat.succ_ne_zero _).symm
    · exact absurd h (Nat.succ_ne_zero _)
    · have := e.injective (Subtype.ext (Nat.succ_injective h))
      simpa using this
  · obtain ⟨n, hn⟩ := i
    cases n with
    | zero => exact ⟨⟨0, rfl⟩, rfl⟩
    | succ n =>
      obtain ⟨j, hj⟩ := e.surjective ⟨n, cons_some.1 hn⟩
      have h3 : (e j : ℕ) = n := congrArg (fun x => x.1) hj
      refine ⟨⟨j + 1, (cons_some (h := h)).2 j.2⟩, Subtype.ext ?_⟩
      show (e j : ℕ) + 1 = n + 1
      rw [h3]
  · obtain ⟨n, hn⟩ := j
    cases n with
    | zero => rfl
    | succ n =>
      rw [ob_cons_succ h (cons_some.1 hn) hn]
      show _ = Bead.of 2 (ob (cons' h r') ⟨e ⟨n, cons_some.1 hn⟩ + 1, _⟩)
      rw [ob_cons_succ h (e ⟨n, cons_some.1 hn⟩).2]; exact h1 _
  · obtain ⟨n, hn⟩ := i; obtain ⟨n', hn'⟩ := j
    rcases n with _ | n <;> rcases n' with _ | n'
    · exact ⟨fun h => absurd h (lt_irrefl _), fun h => absurd h (lt_irrefl _)⟩
    · show lab _ 0 < lab _ (n' + 1) ↔ lab (cons' h r') 0 < lab (cons' h r') (e ⟨n', cons_some.1 hn'⟩ + 1)
      rw [lab_cons_zero, lab_cons_zero, lab_cons_succ h (cons_some.1 hn'), lab_cons_succ h (e ⟨n', cons_some.1 hn'⟩).2]
      have k1 := Real.exp_pos (lab r' (e ⟨n', cons_some.1 hn'⟩))
      have k2 := Real.exp_pos (lab r n')
      exact ⟨fun _ => by linarith, fun _ => by linarith⟩
    · show lab _ (n + 1) < lab _ 0 ↔ lab (cons' h r') (e ⟨n, cons_some.1 hn⟩ + 1) < lab (cons' h r') 0
      rw [lab_cons_zero, lab_cons_zero, lab_cons_succ h (cons_some.1 hn), lab_cons_succ h (e ⟨n, cons_some.1 hn⟩).2]
      have k1 := Real.exp_pos (lab r' (e ⟨n, cons_some.1 hn⟩))
      have k2 := Real.exp_pos (lab r n)
      exact ⟨fun h => by linarith, fun h => by linarith⟩
    · show lab _ (n + 1) < lab _ (n' + 1) ↔ lab (cons' h r') (e ⟨n, cons_some.1 hn⟩ + 1) < lab (cons' h r') (e ⟨n', cons_some.1 hn'⟩ + 1)
      rw [lab_cons_succ h (cons_some.1 hn), lab_cons_succ h (cons_some.1 hn'), lab_cons_succ h (e ⟨n, cons_some.1 hn⟩).2,
        lab_cons_succ h (e ⟨n', cons_some.1 hn'⟩).2, Real.exp_lt_exp, Real.exp_lt_exp]
      exact h2 ⟨n, cons_some.1 hn⟩ ⟨n', cons_some.1 hn'⟩

end Iso
end CriticalFK.P432
