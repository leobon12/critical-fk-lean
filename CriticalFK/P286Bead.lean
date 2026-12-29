import CriticalFK.P286Unit
import MoT.S13VG
import MoT.S13VH

/-! P286, 29: one bead of a matched chain: every list of the pieces of the bead alone sees the same measure on the times of the curve. Deterministic. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc MoT.S13C0 MoT.S13V MoT.S12E1
open IGBlueprint.Lib.N5_3Fin (Good)
open scoped ENNReal NNReal Classical

namespace CriticalFK.P286

variable {γ : ℝ} {r : RawChain (Dec hWin 1)} {d : Side → CutData} {i : ℕ} {s : Side}

/-- `S13V.rechart`, with the chart on the half-plane. -/
theorem rechart' (hg : Chords r) (h : IsCut γ r d) (hi : (r i).isSome) {p : Piece} (hp : PieceOn (crv r i) s p) :
    ∃ d', IsCut γ r d' ∧ d s.opp = d' s.opp ∧ ∃ m, ((d' s).out m).isSome ∧ (d' s).idx m = i ∧
      (∀ t : ℝ, ((d' s).piece m).F (realPt t) = p.F (realPt t)) ∧ (∀ z ∈ H, ((d' s).piece m).F (pt z) = p.F (pt z)) ∧
      fieldAt (d' s).out m = chg γ hWin (localCoord p.F) (fld r i) := by
  have hL := listed hg (h s)
  obtain ⟨m, hm, rfl, hU⟩ := hL.all i hi p hp
  have hc := (hg _ hi).1
  have hq := (hL.piece m hm).2
  obtain ⟨α, hα, h1, h2, -⟩ := determined (goodWalls_chord (c := fun _ => crv r ((d s).idx m)) hc.1 (S13C1.outwards hc) _) hp hq hU.symm
    S13C1.pole_notMem_half
  have hs : s.opp ≠ s := by cases s <;> simp [Side.opp]
  refine ⟨Function.update d s (redo γ (d s) fun _ => α), fun t => ?_, by rw [Function.update_of_ne hs], m, ?_⟩
  · by_cases ht : t = s
    · subst ht; rw [Function.update_self]; exact redo_of (h t) fun _ => hα
    · rw [Function.update_of_ne ht]; exact h t
  rw [Function.update_self]
  refine ⟨by rwa [redo_isSome], rfl, fun t => ?_, fun z hz => ?_, ?_⟩
  · show ((d s).piece m).F (dilation α (realPt t)) = _
    rw [dil_real, h2]
  · show ((d s).piece m).F (dilation α (pt z)) = _
    rw [h1 z hz]; rfl
  · rw [redo_field _ _ hm, field_piece (h s) hm]
    have hq' : PieceOf ⟨0, crv r ((d s).idx m), 0, 0⟩ s ((d s).piece m) := hq
    rw [← field_dil hα hq']
    exact chg_congr _ fun z hz => congrArg value (h1 z hz).symm

theorem meas_times {u : ℝ → ℝ} (hu : ContinuousOn u (Ioi 0)) {A : Set ℝ} (hA : MeasurableSet A) : MeasurableSet {x | 0 < x ∧ u x ∈ A} := by
  have h1 : Measurable ((Ioi (0 : ℝ)).piecewise u fun _ => 0) := hu.measurable_piecewise continuousOn_const measurableSet_Ioi
  have e : {x | 0 < x ∧ u x ∈ A} = Ioi 0 ∩ (Ioi (0 : ℝ)).piecewise u (fun _ => 0) ⁻¹' A := by
    ext x
    refine and_congr_right fun hx => ?_
    rw [mem_preimage, piecewise_eq_of_mem _ _ _ (mem_Ioi.2 hx)]
  rw [e]; exact measurableSet_Ioi.inter (h1 hA)

variable (hg : Chords r) (hall : AllMatch γ r) (h : IsCut γ r d) (hi : (r i).isSome)
include hg hall h hi

/-- The inner bank of any piece, on the times of the curve. -/
theorem inner_time {p : Piece} (hp : PieceOn (crv r i) s p) {B : Set ℝ} (hB1 : B ⊆ Ioi 0) (hB2 : MeasurableSet B) :
    bankLen γ (chg γ hWin (localCoord p.F) (fld r i)) s.opp B = beadTime γ (d .left) .left i (p.u s.opp '' B) := by
  have hS := seamed' hg hall h
  obtain ⟨d', h', e, m, hm, rfl, hF, -, hf⟩ := rechart' hg h hi hp
  have hS' := seamed' hg hall h'
  have hq := ((hS'.list s).piece m hm).2
  have hu := runs_in hp
  obtain ⟨h0, -, h2⟩ := times hp s.opp
  have hsub : p.u s.opp '' B ⊆ Ioo 0 1 := by
    rintro _ ⟨x, hx, rfl⟩
    have : p.u s.opp x ∈ Ioo (p.a s.opp) (p.b s.opp) := hu.2.2.2.2.2.1 ▸ mem_image_of_mem _ (show x ∈ Ioi (0 : ℝ) from hB1 hx)
    exact Ioo_subset_Ioo h0 h2 this
  have hA : MeasurableSet (p.u s.opp '' B) := hB2.image_of_continuousOn_injOn (hu.2.2.2.1.mono hB1) (hu.2.2.2.2.1.injOn.mono hB1)
  rw [← hf, bank_inner hS' s hm hB1 hB2, ← lenOf_congr hS hS' hi s.opp e, ← lenOf_image hS hi hA hsub .left]
  congr 1
  rw [image_image, image_image]
  exact image_congr fun x hx => by rw [← (runs_in hq).2.2.2.2.2.2 x (hB1 hx), hF, hu.2.2.2.2.2.2 x (hB1 hx)]

/-- The chain with this bead alone. -/
abbrev one (r : RawChain (Dec hWin 1)) (i : ℕ) : RawChain (Dec hWin 1) := RawChain.single (fld r i, fun _ : Fin 1 => crv r i)

omit hg hall h hi in
theorem one_some {j : ℕ} : (one r i j).isSome ↔ j = 0 := by unfold one RawChain.single; split_ifs with h <;> simp [h]
omit hg hall h hi in
theorem crv_one : crv (one r i) 0 = crv r i := by simp [crv, Sk13.curveAt, one, RawChain.single]
omit hg hall h hi in
theorem fld_one : fld (one r i) 0 = fld r i := by simp [fld, fieldAt, forget, RawChain.map, one, RawChain.single]

omit hall h in
theorem chords_one : Chords (one r i) := fun j hj => by
  rw [one_some.1 hj, crv_one]; exact hg i hi

omit hg hall h hi in
theorem idx_one {e : CutData} (hL : Listed (one r i) s e) {m : ℕ} (hm : (e.out m).isSome) : e.idx m = 0 := one_some.1 (hL.piece m hm).1

/-- **The time measure of the bead does not depend on the list.** -/
theorem time_one {d' : Side → CutData} (h' : IsCut γ (one r i) d') (s : Side) : beadTime γ (d' s) s 0 = beadTime γ (d .left) .left i := by
  have hS := seamed' hg hall h
  have hg1 := chords_one hg hi
  have hL := listed hg1 (h' s)
  have hc := (hg i hi).1
  set T := beadTime γ (d .left) .left i with hT
  have hp : ∀ m, ((d' s).out m).isSome → PieceOn (crv r i) s ((d' s).piece m) := fun m hm => by
    have := (hL.piece m hm).2
    rwa [show (d' s).idx m = 0 from one_some.1 (hL.piece m hm).1, crv_one] at this
  refine Measure.ext fun A hA => ?_
  let I : ℕ → Set ℝ := fun m => if ((d' s).out m).isSome then A ∩ Ioo (((d' s).piece m).a s.opp) (((d' s).piece m).b s.opp) else ∅
  have mI : ∀ m, MeasurableSet (I m) := fun m => by
    show MeasurableSet (if _ then _ else _); split_ifs
    exacts [hA.inter measurableSet_Ioo, MeasurableSet.empty]
  have e1 : ∀ m, (if ((d' s).out m).isSome ∧ (d' s).idx m = 0 then bankTime γ (d' s) s m A else 0) = T (I m) := fun m => by
    by_cases hm : ((d' s).out m).isSome
    · have h0 : (d' s).idx m = 0 := one_some.1 (hL.piece m hm).1
      have hq := hp m hm
      have hu := runs_in hq
      rw [ite_eq_left ⟨hm, h0⟩, bankTime_apply hq hA, field_piece (h' s) hm, h0, fld_one,
        inner_time hg hall h hi hq (fun x hx => hx.1) (meas_times hu.2.2.2.1 hA)]
      show T _ = T (if _ then _ else _)
      rw [ite_eq_left hm]
      congr 1
      ext t; constructor
      · rintro ⟨x, hx, rfl⟩; exact ⟨hx.2, u_mem hq hx.1⟩
      · rintro ⟨ht, ht'⟩
        rw [← hu.2.2.2.2.2.1] at ht'
        obtain ⟨x, hx, rfl⟩ := ht'
        exact ⟨x, ⟨hx, ht⟩, rfl⟩
    · rw [ite_eq_right fun h => hm h.1]
      show 0 = T (if _ then _ else _)
      rw [ite_eq_right hm, measure_empty]
  rw [beadTime_apply hL hA]
  simp only [e1]
  rw [← measure_iUnion (fun m m' hne => disjoint_left.2 fun t ht ht' => hne ?_) mI]
  · refine le_antisymm (measure_mono (iUnion_subset fun m => ?_)) ?_
    · show (if _ then _ else _) ⊆ A
      split_ifs
      exacts [inter_subset_left, empty_subset _]
    · have h0 : T (Off s (crv r i))ᶜ = 0 := by rw [hT, time_side hS hi s]; exact beadTime_contacts (hS.list s) hi
      refine (measure_mono (t := (⋃ m, I m) ∪ (Off s (crv r i))ᶜ) fun t ht => ?_).trans ((measure_union_le _ _).trans (by rw [h0, add_zero]))
      by_cases ho : t ∈ Off s (crv r i)
      · obtain ⟨m, x, hm, -, hx, e⟩ := hL.at (i := 0) (one_some.2 rfl) (by rwa [crv_one])
        refine Or.inl (mem_iUnion.2 ⟨m, ?_⟩)
        show t ∈ if _ then _ else _
        rw [ite_eq_left hm]
        exact ⟨ht, e ▸ u_mem (hp m hm) hx⟩
      · exact Or.inr ho
  · have hm : ((d' s).out m).isSome := by
      by_contra hn; have : t ∈ (if _ then _ else _ : Set ℝ) := ht; rw [ite_eq_right hn] at this; exact this
    have hm' : ((d' s).out m').isSome := by
      by_contra hn; have : t ∈ (if _ then _ else _ : Set ℝ) := ht'; rw [ite_eq_right hn] at this; exact this
    have a1 : t ∈ (if _ then _ else _ : Set ℝ) := ht
    have a2 : t ∈ (if _ then _ else _ : Set ℝ) := ht'
    rw [ite_eq_left hm] at a1; rw [ite_eq_left hm'] at a2
    exact hL.inj m m' hm hm' ((one_some.1 (hL.piece m hm).1).trans (one_some.1 (hL.piece m' hm').1).symm) (overlap hc (hp m hm) (hp m' hm') a1.2 a2.2)

end CriticalFK.P286
