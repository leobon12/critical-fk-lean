import CriticalFK.P291Time
import CriticalFK.S41StatementsFirst
import MoT.S13P1C
import MoT.S28C3A

/-! P291, part 8: `Cut_totals`, deterministic. The outer images of the pieces on the side `s` are disjoint and cover the ray up to the
contacts, which have no length; the two totals on the curve agree because the positions agree at a dense set of times. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open IGBlueprint.Lib
open IGBlueprint.Lib.N5_3Fin (Good)
open scoped ENNReal NNReal Classical

namespace CriticalFK.P291
open S41 MoT.S13V MoT.S13P1 MoT.S12G
open MoT.S15B2 (On)

/-- Every point of the ray which is not on the curve is an outer point of a piece (`MoT.S13P1.outer_cover` for every good chord). -/
theorem cover_outer {W : Curve} {s : Side} (hc : Good W) {v : ℝ} (hv : v ∈ s.ray) (hn : v ∉ W.realTrace) :
    ∃ p, On W s p ∧ v ∈ outerImage p.F s (Ioi 0) := by
  have hG : N4_5I.Good W := ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2, N6_6Rec.rec_of_simple hc.1 hc.2.1 hc.2.2.1 hc.2.2.2⟩
  obtain ⟨q, hq, rfl, hb⟩ := exists_base hG hv hn
  obtain ⟨p, hp, hU, ea, eb⟩ := S13C1.pocket_piece_times hc hq
  have hp : On W q.side p := hp
  refine ⟨p, hp, ?_⟩
  rw [outer_eq hp]
  have hpole : ∀ x : ℝ, realPt x ≠ pole := fun x => OnePoint.coe_ne_infty _
  obtain ⟨y, my, hy⟩ := S13X.ray_dist q.side
  obtain ⟨t, ht, et⟩ := S12E1.ray_time (s := q.side) (z := realPt v) (subset_closure ⟨v, hv, rfl⟩)
  have one : ∀ {t x : ℝ}, t ∈ Icc (0 : ℝ) 1 → (rayCurve q.side).run t = realPt x → t ∈ Ico (0 : ℝ) 1 ∧ y t = q.side.sign * x := by
    intro t x ht e
    have h1 : t ∈ Ico (0 : ℝ) 1 := ⟨ht.1, lt_of_le_of_ne ht.2 fun h => hpole x (by rw [← e, h]; exact S12E1.ray_one _)⟩
    refine ⟨h1, ?_⟩
    rw [← S13O.realPt_inj ((hy t h1).2.symm.trans e), S13O.sign_mul_self]
  obtain ⟨ht1, et1⟩ := one ht et
  obtain ⟨x, -, ex, h3⟩ := (pocket_shape hc hq).interval
  have ha := one (mem_a hp q.side) (by rw [← meet_a hp, ea, ex])
  refine ⟨t, ⟨(my.lt_iff_lt ha.1 ht1).1 ?_, ?_⟩, et⟩
  · rw [ha.2, et1]
    rcases h3 with ⟨-, h4, -⟩ | ⟨-, y', -, -, h4, -⟩ <;> rw [h4] at hb <;> obtain ⟨v', hv', e⟩ := hb <;> rw [← S13O.realPt_inj e]
    exacts [hv', hv'.1]
  · rcases h3 with ⟨h5, -⟩ | ⟨-, y', -, ey, h4, -⟩
    · have : p.b q.side = 1 := S13C0.ray_simple q.side (mem_b hp _) ⟨zero_le_one, le_rfl⟩
        (by rw [← meet_b hp, eb, h5, S12E1.ray_one]; exact hc.2.2.1)
      rw [this]; exact ht1.2
    · have hb' := one (mem_b hp q.side) (by rw [← meet_b hp, eb, ey])
      refine (my.lt_iff_lt ht1 hb'.1).1 ?_
      rw [hb'.2, et1]
      rw [h4] at hb; obtain ⟨v', hv', e⟩ := hb; rw [← S13O.realPt_inj e]; exact hv'.2

variable {p : Cut} {s : Side}

/-- **The outer lengths add up** to the length of the surface. -/
theorem outer_total {e : CutData} (hL : Lst p s e) (h0 : lenM 2 p.1 p.2.realTrace = 0)
    (ho : ∀ m, (e.out m).isSome → bank 2 (fieldAt e.out m) s (Ioi 0) = lenM 2 p.1 (outerImage (e.piece m).F s (Ioi 0))) :
    chainLen 2 s e.out = len 2 s p.1 := by
  let A : ℕ → Set ℝ := fun m => if (e.out m).isSome then outerImage (e.piece m).F s (Ioi 0) else ∅
  have eA : ∀ m, (e.out m).isSome → A m = outerImage (e.piece m).F s (Ioi 0) := fun m hm => ite_eq_left hm
  have eA' : ∀ m, ¬ (e.out m).isSome → A m = ∅ := fun m hm => ite_eq_right hm
  have hA : ∀ m, MeasurableSet (A m) := fun m => by
    by_cases hm : (e.out m).isSome
    · rw [eA m hm]; exact outer_measurable (hL.piece m hm)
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
    exact outer_disjoint hL.good (hL.piece m hm) (hL.piece m' hm') fun hU =>
      hne (hL.list.inj m m' hm hm' ((hL.idx m hm).trans (hL.idx m' hm').symm) hU)
  have h1 : chainLen 2 s e.out = lenM 2 p.1 (⋃ m, A m) := by
    rw [measure_iUnion hd hA]
    unfold chainLen
    refine tsum_congr fun m => ?_
    by_cases hm : (e.out m).isSome
    · obtain ⟨⟨l, g⟩, hl⟩ := Option.isSome_iff_exists.1 hm
      rw [eA m hm, ← ho m hm]
      have : (e.out m).elim 0 (fun q => len 2 s q.2) = len 2 s (fieldAt e.out m) := by rw [fieldAt_eq hl, hl]; rfl
      rw [this, len_bank, bank_restrict, Measure.restrict_apply_univ, Measure.restrict_apply measurableSet_Ioi, inter_self]
    · rw [eA' m hm, measure_empty, Option.not_isSome_iff_eq_none.1 hm]; rfl
  rw [h1]
  refine le_antisymm (measure_mono (iUnion_subset fun m => ?_)) ?_
  · by_cases hm : (e.out m).isSome
    · rw [eA m hm]; exact outer_ray_sub (hL.piece m hm)
    · rw [eA' m hm]; exact empty_subset _
  · have hsub : s.ray ⊆ (⋃ m, A m) ∪ p.2.realTrace := fun v hv => by
      by_cases hn : v ∈ p.2.realTrace
      · exact Or.inr hn
      obtain ⟨q, hq, hvq⟩ := cover_outer hL.good hv hn
      have hz : (p.raw 0).isSome := by rw [raw_zero]; rfl
      obtain ⟨m, hm, -, hU⟩ := hL.list.all 0 hz q (by rw [(raw_crv p hz).2]; exact hq)
      refine Or.inl (mem_iUnion.2 ⟨m, ?_⟩)
      rw [eA m hm]
      have e1 := outer_same hL.good (hL.piece m hm) hq hU
      rw [e1]; exact hvq
    refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
    rw [h0, add_zero]

/-- Equal positions at the times off both rays give equal totals. -/
theorem total_of {d : Side → CutData} (hl : ∀ s, Lst p s (d s)) {t t' : Side}
    (h : ∀ v, (∀ s, v ∈ Off s p.2) → tm (d t) t (Iic v) = tm (d t') t' (Iic v)) : tm (d t) t univ ≤ tm (d t') t' univ := by
  have hv : ∀ n : ℕ, ∃ v ∈ Ioo (1 - 1 / ((n : ℝ) + 1)) 1, ∀ s, v ∈ Off s p.2 := fun n => by
    refine off_both (hl t).good (hl t).null ?_ (sub_lt_self _ (by positivity)) le_rfl
    rw [sub_nonneg, div_le_one (by positivity)]
    linarith [n.cast_nonneg (α := ℝ)]
  choose v hv1 hv2 using hv
  have hsub : Ioo (0 : ℝ) 1 ⊆ ⋃ n, Iic (v n) := fun x hx => by
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hx.2)
    exact mem_iUnion.2 ⟨n, show x ≤ v n by linarith [(hv1 n).1]⟩
  have hdir : Directed (· ⊆ ·) fun n => Iic (v n) := fun i j => by
    rcases le_total (v i) (v j) with h1 | h1
    · exact ⟨j, Iic_subset_Iic.2 h1, subset_rfl⟩
    · exact ⟨i, subset_rfl, Iic_subset_Iic.2 h1⟩
  calc tm (d t) t univ = tm (d t) t (Ioo 0 1) := by
        rw [← measure_add_measure_compl (measurableSet_Ioo (a := (0 : ℝ)) (b := 1)), (hl t).tm_out, add_zero]
    _ ≤ tm (d t) t (⋃ n, Iic (v n)) := measure_mono hsub
    _ = ⨆ n, tm (d t) t (Iic (v n)) := hdir.measure_iUnion
    _ ≤ tm (d t') t' univ := iSup_le fun n => by rw [h _ (hv2 n)]; exact measure_mono (subset_univ _)

/-- **The two totals on the curve agree.** -/
theorem trunk_total {d : Side → CutData} (hl : ∀ s, Lst p s (d s)) (hs : SeamMatched 2 (d .left) .right (d .right) .left) :
    chainLen 2 .right (d .left).out = chainLen 2 .left (d .right).out := by
  have hz : (p.raw 0).isSome := by rw [raw_zero]; rfl
  have h : ∀ v, (∀ s, v ∈ Off s p.2) → tm (d .left) .left (Iic v) = tm (d .right) .right (Iic v) := fun v hv => by
    obtain ⟨m, x, hm, h1, hx, e1⟩ := (hl .left).list.at hz (t := v) (by rw [(raw_crv p hz).2]; exact hv .left)
    obtain ⟨m', y, hm', h2, hy, e2⟩ := (hl .right).list.at hz (t := v) (by rw [(raw_crv p hz).2]; exact hv .right)
    have h3 := (hs.2.2 m m' x y hm hm' hx hy).1 ⟨h1.trans h2.symm, e1.trans e2.symm⟩
    have h4 := (hl .left).pos_eq hm hx
    have h5 := (hl .right).pos_eq hm' hy
    rw [e1] at h4; rw [e2] at h5
    exact h4.symm.trans (h3.trans h5)
  have h1 := (hl .left).tm_univ
  have h2 := (hl .right).tm_univ
  exact h1.symm.trans ((le_antisymm (total_of hl h) (total_of hl fun v hv => (h v hv).symm)).trans h2)

/-- **`Cut_totals`**, with no hypotheses. -/
theorem Cut_totals_of : CriticalFK.S41.Cut_totals := fun p d hg hd => by
  obtain ⟨h1, h2, -, h3⟩ := hg
  obtain ⟨-, hM⟩ := h3 d hd
  have hl : ∀ s, Lst p s (d s) := fun s => lst ⟨h1, h2⟩ (hM.null 0 0 p.1 _ (raw_zero p)) (hd s)
  refine ⟨fun s => outer_total (hl s) (hM.contact 0 0 p.1 _ (raw_zero p)).1 fun m hm => ?_, trunk_total hl hM.seam⟩
  obtain ⟨l, e⟩ := some_eq hm
  exact hM.outer s m l _ e 0 p.1 _ (by rw [(hl s).idx m hm]; exact raw_zero p) _ subset_rfl measurableSet_Ioi

#print axioms Cut_totals_of

end CriticalFK.P291
