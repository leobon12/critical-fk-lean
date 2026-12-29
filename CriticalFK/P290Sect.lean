import CriticalFK.P291Totals

/-! P290, 9: a sector of a chain of cut beads, bead by bead; the outer lengths of the pieces add up to the length of the bead. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open IGBlueprint.Lib.N5_3Fin (Good)
open scoped ENNReal NNReal Classical

namespace CriticalFK.P290
open S41 MoT.S13V MoT.S13P1 MoT.S12G
open MoT.S15B2 (On)

theorem goodWalls_of {c : Curve} (hc : Good c) (i : Fin 2) : S13C0.GoodWalls (walls i fun _ : Fin 1 => c) :=
  S13C0.goodWalls_chord (c := fun _ => c) hc.1 (S13C1.outwards hc) i

theorem const_one (c : Fin 1 → Curve) : c = fun _ => c 0 := funext fun j => by rw [Subsingleton.elim j 0]

/-- The part of a list which lies in the bead `n`. -/
def partOf (d : CutData) (n : ℕ) : CutData := ⟨fun _ => 0, d.piece, fun m => if d.idx m = n then d.out m else none⟩

theorem part_some {d : CutData} {n m : ℕ} (h : ((partOf d n).out m).isSome) : (d.out m).isSome ∧ d.idx m = n := by
  simp only [partOf] at h
  split_ifs at h with h1
  · exact ⟨h, h1⟩
  · simp at h

theorem part_of {γ : ℝ} {k : ℕ} {A : (Fin k → Curve) → Side → Curve} {r : RawChain (Dec hWin k)} {d : CutData} (hd : d.Of γ half A r) {n : ℕ} {l : ℝ}
    {x : Dec hWin k} (hn : r n = some (l, x)) : (partOf d n).Of γ half A (RawChain.single x) := by
  obtain ⟨h1, h2, h3, h4⟩ := hd
  have e0 : RawChain.single x 0 = some (0, x) := by simp [RawChain.single]
  refine ⟨fun m l' g hm => ?_, fun m m' hm hm' _ hU => ?_, fun i l' h c hi p hp => ?_, fun m m' hm hm' => ?_⟩
  · have hs := part_some (d := d) (n := n) (m := m) (by rw [hm]; rfl)
    have hm2 : d.out m = some (l', g) := by rw [← hm]; simp only [partOf, hs.2, ite_true]
    obtain ⟨l2, h, c, e1, e2, e3⟩ := h1 m l' g hm2
    rw [hs.2, hn] at e1
    simp only [Option.some.injEq, Prod.mk.injEq] at e1
    exact ⟨0, h, c, by show RawChain.single x 0 = _; rw [e0, e1.2], e2, e3⟩
  · exact h2 m m' (part_some hm).1 (part_some hm').1 ((part_some hm).2.trans (part_some hm').2.symm) hU
  · obtain ⟨rfl, e1⟩ := S13C0.single_eq hi
    obtain ⟨m, hm, e2, e3⟩ := h3 n l h c (by rw [hn, e1]) p hp
    exact ⟨m, by simp only [partOf, e2, ite_true]; exact hm, rfl, e3⟩
  · have a := part_some hm
    have b := part_some hm'
    have e : ∀ m, d.idx m = n → lab (partOf d n).out m = lab d.out m := fun m h => by unfold lab; simp only [partOf, h, ite_true]
    rw [e m a.2, e m' b.2, h4 m m' a.1 b.1, a.2, b.2]
    simp [partOf]

/-- **A sum over the pieces of a chain, bead by bead.** -/
theorem sum_sector {γ : ℝ} {k : ℕ} (f : Bead γ → ℝ≥0∞) {r : RawChain (Dec hWin k)} (hr : S13C0.Labelled r) (i : Fin (k + 1))
    (hA : ∀ j l h c, r j = some (l, h, c) → S13C0.GoodWalls (walls i c)) :
    sumOf f (sector γ i r) = ∑' n, (r n).elim 0 fun q => sumOf f (sector γ i (RawChain.single q.2)) := by
  obtain ⟨⟨d, hd⟩, h2⟩ := S13C0.sector_chain (γ := γ) hr i hA
  rw [h2 d hd, sumOf_beads]
  have h3 : ∀ n, ((r n).elim 0 fun q => sumOf f (sector γ i (RawChain.single q.2))) =
      ∑' m, if d.idx m = n then (if (d.out m).isSome then f (Bead.of γ (fieldAt d.out m)) else 0) else 0 := fun n => by
    cases hn : r n with
    | none =>
      refine (ENNReal.tsum_eq_zero.2 fun m => ?_).symm
      split_ifs with a b
      · obtain ⟨⟨l', g⟩, hg⟩ := Option.isSome_iff_exists.1 b
        obtain ⟨l, h, c, e1, -⟩ := hd.1 m l' g hg
        rw [a, hn] at e1; exact absurd e1 (by simp)
      all_goals rfl
    | some q =>
      obtain ⟨l, h, c⟩ := q
      simp only [Option.elim_some]
      rw [(S13C0.sector_chain (γ := γ) (S13C0.labelled_single _) i fun j l' h' c' e => by
        obtain ⟨-, e2⟩ := S13C0.single_eq e
        have : c = c' := congrArg Prod.snd e2
        exact this ▸ hA n l h c hn).2 _ (part_of hd hn), sumOf_beads]
      refine tsum_congr fun m => ?_
      by_cases a : d.idx m = n
      · simp only [partOf, a, ite_true, fieldAt]
      · simp [partOf, a]
  simp only [h3]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun m => ?_
  rw [tsum_eq_single (d.idx m) fun n hn => ite_eq_right fun h => hn h.symm, ite_eq_left rfl]

/-! ## Outer lengths -/

/-- The clauses of `GoodCut` which are needed for the outer lengths. -/
structure Outer (γ : ℝ) (p : Cut) : Prop where
  good : Good p.2
  null : volume p.2.realTrace = 0
  contact : lenM γ p.1 p.2.realTrace = 0
  outer : ∀ s q, PieceOn p.2 s q → ∀ B ⊆ Ioi (0 : ℝ), MeasurableSet B →
    bank γ (chg γ hWin (localCoord q.F) p.1) s B = lenM γ p.1 (outerImage q.F s B)

theorem bank_all (γ : ℝ) (h : HField) (s : Side) : bank γ h s (Ioi 0) = len γ s h := by
  unfold S41.bank len
  rw [Measure.restrict_apply_self, Measure.map_apply (measurable_const_mul _) measurableSet_Ioi]; rfl

/-- **The outer lengths add up** to the length of the bank. -/
theorem outer_total {γ : ℝ} {p : Cut} (H : Outer γ p) {s : Side} {e : CutData} (he : e.Of γ half (walls (sideOf s)) p.raw) :
    chainLen γ s e.out = len γ s p.1 := by
  have hL : Listed p.raw s e := listed (fun i hi => by rw [(P291.raw_crv p hi).2]; exact ⟨H.good, H.null⟩) he
  have hidx : ∀ m, (e.out m).isSome → e.idx m = 0 := fun m hm => (P291.raw_crv p (hL.piece m hm).1).1
  have hpiece : ∀ m, (e.out m).isSome → PieceOn p.2 s (e.piece m) := fun m hm => by
    have := (hL.piece m hm).2
    rwa [(P291.raw_crv p (hL.piece m hm).1).2] at this
  let A : ℕ → Set ℝ := fun m => if (e.out m).isSome then outerImage (e.piece m).F s (Ioi 0) else ∅
  have eA : ∀ m, (e.out m).isSome → A m = outerImage (e.piece m).F s (Ioi 0) := fun m hm => ite_eq_left hm
  have eA' : ∀ m, ¬ (e.out m).isSome → A m = ∅ := fun m hm => ite_eq_right hm
  have hA : ∀ m, MeasurableSet (A m) := fun m => by
    by_cases hm : (e.out m).isSome
    · rw [eA m hm]; exact outer_measurable (hpiece m hm)
    · rw [eA' m hm]; exact MeasurableSet.empty
  have hd : Pairwise (Function.onFun Disjoint A) := fun m m' hne => by
    show Disjoint (A m) (A m')
    by_cases hm : (e.out m).isSome
    swap
    · rw [eA' m hm]; exact empty_disjoint _
    by_cases hm' : (e.out m').isSome
    swap
    · rw [eA' m' hm']; exact disjoint_empty _
    rw [eA m hm, eA m' hm']
    exact outer_disjoint H.good (hpiece m hm) (hpiece m' hm') fun hU =>
      hne (hL.inj m m' hm hm' ((hidx m hm).trans (hidx m' hm').symm) hU)
  have h1 : chainLen γ s e.out = lenM γ p.1 (⋃ m, A m) := by
    rw [measure_iUnion hd hA]
    unfold chainLen
    refine tsum_congr fun m => ?_
    by_cases hm : (e.out m).isSome
    · obtain ⟨⟨l, g⟩, hl⟩ := Option.isSome_iff_exists.1 hm
      obtain ⟨l', h', c', e1, -, e2⟩ := he.1 m l g hl
      rw [eA m hm, ← H.outer s _ (hpiece m hm) _ subset_rfl measurableSet_Ioi, hl, bank_all, Option.elim_some, e2, (P291.raw_some e1).2.2.1]
    · rw [eA' m hm, measure_empty, Option.not_isSome_iff_eq_none.1 hm]; rfl
  rw [h1]
  refine le_antisymm (measure_mono (iUnion_subset fun m => ?_)) ?_
  · by_cases hm : (e.out m).isSome
    · rw [eA m hm]; exact outer_ray_sub (hpiece m hm)
    · rw [eA' m hm]; exact empty_subset _
  · have hsub : s.ray ⊆ (⋃ m, A m) ∪ p.2.realTrace := fun v hv => by
      by_cases hn : v ∈ p.2.realTrace
      · exact Or.inr hn
      obtain ⟨q, hq, hvq⟩ := P291.cover_outer H.good hv hn
      have hz : (p.raw 0).isSome := by rw [P291.raw_zero]; rfl
      obtain ⟨m, hm, -, hU⟩ := hL.all 0 hz q (by rw [(P291.raw_crv p hz).2]; exact hq)
      refine Or.inl (mem_iUnion.2 ⟨m, ?_⟩)
      rw [eA m hm, outer_same H.good (hpiece m hm) hq hU]; exact hvq
    refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
    rw [H.contact, add_zero]

/-- Another chart for the piece `m` of a list. -/
def swapAt (γ : ℝ) (p : Cut) (e : CutData) (m : ℕ) (q : Piece) : CutData :=
  ⟨e.idx, fun j => if j = m then q else e.piece j, fun j => if j = m then some (lab e.out m, chg γ hWin (localCoord q.F) p.1) else e.out j⟩

theorem swap_of {γ : ℝ} {p : Cut} (hg : Good p.2) {i : Fin 2} {e : CutData} (he : e.Of γ half (walls i) p.raw) {m : ℕ} (hm : (e.out m).isSome)
    {q : Piece} (hq : IsPiece half (walls i fun _ => p.2) q) (hU : (e.piece m).U = q.U) : (swapAt γ p e m q).Of γ half (walls i) p.raw := by
  obtain ⟨h1, h2, h3, h4⟩ := he
  have hz : p.raw 0 = some (0, p.1, fun _ => p.2) := P291.raw_zero p
  have hidx : e.idx m = 0 := by
    obtain ⟨⟨l, g⟩, hl⟩ := Option.isSome_iff_exists.1 hm
    obtain ⟨l', h', c', e1, -⟩ := h1 m l g hl
    exact (P291.raw_some e1).1
  have hpm : IsPiece half (walls i fun _ => p.2) (e.piece m) := by
    obtain ⟨⟨l, g⟩, hl⟩ := Option.isSome_iff_exists.1 hm
    obtain ⟨l', h', c', e1, e2, -⟩ := h1 m l g hl
    rw [(P291.raw_some e1).2.2.2] at e2; exact e2
  have ha : (e.piece m).a = q.a := by
    have hK : pole ∉ half := fun hx => by obtain ⟨z, -, e⟩ := hx; exact OnePoint.coe_ne_infty z e
    obtain ⟨-, -, -, -, -, h5, -⟩ := S13C0.determined (goodWalls_of hg i) hpm hq hU hK
    exact h5
  have s1 : ∀ j, ((swapAt γ p e m q).out j).isSome → (e.out j).isSome := fun j hj => by
    by_cases h : j = m
    · rw [h]; exact hm
    · simpa only [swapAt, h, ite_false] using hj
  have s2 : ∀ j, (e.out j).isSome → ((swapAt γ p e m q).out j).isSome := fun j hj => by
    by_cases h : j = m
    · simp [swapAt, h]
    · simpa only [swapAt, h, ite_false] using hj
  have s3 : ∀ j, ((swapAt γ p e m q).piece j).U = (e.piece j).U := fun j => by
    by_cases h : j = m
    · simp only [swapAt, h, ite_true]; exact hU.symm
    · simp only [swapAt, h, ite_false]
  have s4 : ∀ j, ((swapAt γ p e m q).piece j).a = (e.piece j).a := fun j => by
    by_cases h : j = m
    · simp only [swapAt, h, ite_true]; exact ha.symm
    · simp only [swapAt, h, ite_false]
  have s5 : ∀ j, lab (swapAt γ p e m q).out j = lab e.out j := fun j => by
    by_cases h : j = m
    · simp [swapAt, h, lab]
    · simp only [swapAt, lab, h, ite_false]
  refine ⟨fun j l g hj => ?_, fun j j' hj hj' hi hU' => ?_, fun k l h c hk p' hp' => ?_, fun j j' hj hj' => ?_⟩
  · by_cases h : j = m
    · subst h
      simp only [swapAt, ite_true, Option.some.injEq, Prod.mk.injEq] at hj
      exact ⟨0, p.1, fun _ => p.2, by show p.raw (e.idx j) = _; rw [hidx, hz], by simp only [swapAt, ite_true]; exact hq,
        by simp only [swapAt, ite_true]; exact hj.2.symm⟩
    · simp only [swapAt, h, ite_false] at hj ⊢
      exact h1 j l g hj
  · rw [s3, s3] at hU'
    exact h2 j j' (s1 j hj) (s1 j' hj') hi hU'
  · obtain ⟨j, a, b, c'⟩ := h3 k l h c hk p' hp'
    exact ⟨j, s2 j a, b, (s3 j).trans c'⟩
  · rw [s5, s5, s4, s4]
    exact h4 j j' (s1 j hj) (s1 j' hj')

/-- The good cuts have the outer lengths. -/
theorem outer_of {γ : ℝ} {p : Cut} (h : GoodCut γ p) : Outer γ p := by
  obtain ⟨h1, h2, ⟨d, hd⟩, h3⟩ := h
  obtain ⟨-, hM⟩ := h3 d hd
  have hg : Good p.2 := ⟨h1, h2⟩
  have hn := hM.null 0 0 p.1 _ (P291.raw_zero p)
  refine ⟨hg, hn, (hM.contact 0 0 p.1 _ (P291.raw_zero p)).1, fun s q hq B hB mB => ?_⟩
  have hz : p.raw 0 = some (0, p.1, fun _ => p.2) := P291.raw_zero p
  obtain ⟨m, hm, h0, hU⟩ := (hd s).2.2.1 0 0 p.1 _ hz q hq
  -- the list with the chart of `q` in place of the listed one
  let d' : Side → CutData := fun t => if t = s then swapAt γ p (d s) m q else d t
  have hd' : S41.IsCut γ p.raw d' := fun t => by
    by_cases ht : t = s
    · subst ht; rw [show d' t = swapAt γ p (d t) m q from ite_eq_left rfl]; exact swap_of hg (hd t) hm hq hU
    · rw [show d' t = d t from ite_eq_right ht]; exact hd t
  have e1 : d' s = swapAt γ p (d s) m q := ite_eq_left rfl
  have := (h3 d' hd').2.outer s m (lab (d s).out m) (chg γ hWin (localCoord q.F) p.1) (by rw [e1]; simp [swapAt]) 0 p.1 (fun _ => p.2)
    (by rw [e1]; show p.raw ((d s).idx m) = _; rw [h0, hz]) B hB mB
  rw [e1] at this
  simpa only [swapAt, ite_true] using this

end CriticalFK.P290
