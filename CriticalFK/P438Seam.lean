import CriticalFK.P438Side

/-! P438, part C: other charts of the pieces, and the measure on the chord as a measure on the plane (`S41.seamOf`). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint MoT MoT.Anc MoT.S13C0 MoT.S12E1 MoT.S13V
open IGBlueprint.Lib.N5_3Fin (Good shore)
open CriticalFK.S41 (bank chainPos SeamMatched Cut seamOf)
open scoped ENNReal Classical

namespace CriticalFK.P438

variable {γ : ℝ} {r : RawChain (Dec hWin 1)} {d d' : Side → CutData} {s : Side} {i : ℕ}

/-- The length on the chord does not depend on the list of one side. -/
theorem lenOf_congr (hS : Seamed γ r d) (hS' : Seamed γ r d') (hi : (r i).isSome) (t : Side) (h : d t = d' t) : lenOf γ r d i = lenOf γ r d' i := by
  unfold lenOf
  rw [time_side hS hi t, time_side hS' hi t, h]

section

variable (hS : Seamed γ r d) (hi : (r i).isSome)
include hS hi

theorem lenOf_pole : lenOf γ r d i {pole} = 0 := (arc hS hi).atom pole

theorem lenOf_univ (s : Side) : lenOf γ r d i univ = beadTime γ (d s) s i univ := by
  rw [lenOf, Measure.map_apply (cont_run _).measurable MeasurableSet.univ, preimage_univ, time_side hS hi s]

/-- Mass of the chord off a set of times. -/
theorem lenOf_null {A : Set Sph} (hA : MeasurableSet A) (s : Side) (h : ∀ t ∈ Ioo (0 : ℝ) 1, (crv r i).run t ∈ A → t ∉ Off s (crv r i)) :
    lenOf γ r d i A = 0 := by
  rw [lenOf, Measure.map_apply (cont_run _).measurable hA, time_side hS hi s]
  refine measure_mono_null (t := (Ioo 0 1)ᶜ ∪ (Off s (crv r i))ᶜ) (fun t ht => ?_)
    (measure_union_null (beadTime_out (hS.list s) i) (beadTime_contacts (hS.list s) hi))
  by_cases h' : t ∈ Ioo (0 : ℝ) 1
  exacts [Or.inr (h t h' ht), Or.inl h']

theorem lenOf_real : lenOf γ r d i (range realPt) = 0 := by
  have hm : ∀ s : Side, MeasurableSet (shore s) := fun s => isClosed_closure.measurableSet
  have h : ∀ s : Side, lenOf γ r d i (shore s) = 0 := fun s => lenOf_null hS hi (hm s) s fun t _ h h' => h'.2 h
  refine measure_mono_null ?_ (measure_union_null (h .left) (h .right))
  rintro _ ⟨x, rfl⟩
  have key : ∀ s : Side, 0 ≤ s.sign * x → realPt x ∈ shore s := fun s h => by
    rcases h.eq_or_lt with h | h
    · have : x = 0 := (mul_eq_zero.1 h.symm).resolve_left (Lib.N4_5G.sign_ne s)
      rw [this]; exact Lib.N14_1.zero_mem_closure_ray s
    · exact subset_closure ⟨x, h, rfl⟩
  rcases le_total 0 x with h | h
  · exact Or.inr (key .right (by simpa [Side.sign] using h))
  · exact Or.inl (key .left (by simpa [Side.sign] using h))

end

/-- The bank of a piece on the chord is the restriction of the length on the chord. -/
theorem bank_inner (hS : Seamed γ r d) (s : Side) {m : ℕ} (hm : ((d s).out m).isSome) {B : Set ℝ} (hB : B ⊆ Ioi 0) (hBm : MeasurableSet B) :
    bank γ (fieldAt (d s).out m) s.opp B =
      lenOf γ r d ((d s).idx m) ((crv r ((d s).idx m)).run '' (((d s).piece m).u s.opp '' B)) := by
  obtain ⟨hi, hp⟩ := (hS.list s).piece m hm
  obtain ⟨h0, h1, h2⟩ := times hp s.opp
  have hu := runs_in hp
  have hA : MeasurableSet (((d s).piece m).u s.opp '' B) := hBm.image_of_continuousOn_injOn (hu.2.2.2.1.mono hB) (hu.2.2.2.2.1.injOn.mono hB)
  have hsub : ((d s).piece m).u s.opp '' B ⊆ Ioo (((d s).piece m).a s.opp) (((d s).piece m).b s.opp) := by
    rintro _ ⟨x, hx, rfl⟩; exact u_mem hp (hB hx)
  rw [lenOf_image hS hi hA (hsub.trans (Ioo_subset_Ioo h0 h2)) s, beadTime_apply (hS.list s) hA, tsum_eq_single m fun j hj => ?_]
  · rw [ite_eq_left ⟨hm, rfl⟩, bankTime_apply hp hA]
    congr 1; ext x; constructor
    · exact fun hx => ⟨hB hx, x, hx, rfl⟩
    · rintro ⟨hx, y, hy, e⟩; exact hu.2.2.2.2.1.injOn (hB hy) hx e ▸ hy
  · by_cases h : ((d s).out j).isSome ∧ (d s).idx j = (d s).idx m
    · rw [ite_eq_left h]
      have hq := ((hS.list s).piece j h.1).2
      refine bankTime_compl hq hA (disjoint_left.2 fun t ht ht' => hj ?_)
      rw [h.2] at hq
      exact (hS.list s).inj j m h.1 hm h.2 (overlap ((hS.list s).good _ hi).1 hq hp ht' (hsub ht))
    · rw [ite_eq_right h]

/-! ## The measure on the plane -/

variable {p : Cut}

theorem raw_zero : (p.raw 0) = some (0, p.1, fun _ => p.2) := by simp [Cut.raw, RawChain.single]

theorem raw_some : (p.raw 0).isSome := by rw [raw_zero]; rfl

theorem raw_idx {i : ℕ} (h : (p.raw i).isSome) : i = 0 := by
  by_contra hne
  simp [Cut.raw, RawChain.single, hne] at h

theorem crv_raw : crv p.raw 0 = p.2 := by simp [crv, Sk13.curveAt, raw_zero]

theorem fld_raw : fld p.raw 0 = p.1 := by simp [fld, fieldAt, forget, RawChain.map, raw_zero]

/-- On the chord bank the chart is finite, and there it is the chord. -/
theorem chart_bank {c : Curve} (hc : Good c) {q : Piece} (hq : PieceOn c .left q) {x : ℝ} (hx : 0 < x) :
    pt (localCoord q.F (x : ℂ)) = c.run (q.u .right x) := by
  have h1 : q.F (realPt x) = c.run (q.u .right x) := by
    have := (runs_in hq).2.2.2.2.2.2 x hx
    simpa [Side.opp, Side.sign] using this
  obtain ⟨h0, -, h2⟩ := times hq .right
  have ht : q.u .right x ∈ Ioo (q.a .right) (q.b .right) := (runs_in hq).2.2.2.2.2.1 ▸ mem_image_of_mem _ (show x ∈ Ioi (0 : ℝ) from hx)
  have hne : c.run (q.u .right x) ≠ pole := fun e => (ht.2.trans_le h2).ne
    (hc.1 ⟨h0.trans ht.1.le, (ht.2.trans_le h2).le⟩ ⟨zero_le_one, le_rfl⟩ (e.trans (show c.run 1 = pole from hc.2.2.1).symm))
  show pt (value (q.F (pt (x : ℂ)))) = _
  rw [show pt (x : ℂ) = realPt x from rfl, h1]
  generalize c.run (q.u .right x) = z at hne ⊢
  induction z using OnePoint.rec with
  | infty => exact absurd rfl hne
  | coe z => rfl

theorem aem_chart {c : Curve} (hc : Good c) {q : Piece} (hq : PieceOn c .left q) (h : HField) :
    AEMeasurable (fun x : ℝ => localCoord q.F (x : ℂ)) (bank γ h .right) := by
  rw [bankLen_restrict]
  refine ContinuousOn.aemeasurable ?_ measurableSet_Ioi
  rw [OnePoint.isOpenEmbedding_coe.isInducing.continuousOn_iff]
  exact ((Lib.N17_2Window.continuous_run c).comp_continuousOn (runs_in hq).2.2.2.1).congr fun x hx => chart_bank hc hq hx

/-- **`seamOf` is the length on the chord.** -/
theorem lenOf_eq (hL : Listed p.raw .left (d .left)) : lenOf 2 p.raw d 0 = (seamOf p d).map pt := by
  have hc := (hL.good 0 raw_some).1
  refine Measure.ext fun A hA => ?_
  rw [emb_pt.map_apply, lenOf, Measure.map_apply (cont_run _).measurable hA, beadTime_apply hL ((cont_run _).measurable hA), seamOf,
    Measure.sum_apply _ (emb_pt.measurable hA)]
  refine tsum_congr fun m => ?_
  by_cases hm : ((d .left).out m).isSome
  swap
  · rw [ite_eq_right fun h => hm h.1, Option.not_isSome_iff_eq_none.1 hm]; rfl
  obtain ⟨hi, hq⟩ := hL.piece m hm
  have h0 := raw_idx hi
  rw [h0] at hq
  obtain ⟨l, e⟩ := some_eq hm
  rw [ite_eq_left ⟨hm, h0⟩, bankTime_apply hq ((cont_run _).measurable hA), e]
  show _ = (bank 2 (fieldAt (d .left).out m) .right).map _ _
  rw [Measure.map_apply_of_aemeasurable (aem_chart hc hq _) (emb_pt.measurable hA)]
  refine measure_congr ?_
  filter_upwards [bankLen_pos (γ := 2) (fieldAt (d .left).out m) .right] with x hx
  refine propext ⟨fun h => ?_, fun h => ⟨hx, ?_⟩⟩
  · show pt (localCoord _ (x : ℂ)) ∈ A
    rw [chart_bank hc hq hx]; exact h.2
  · have h' : pt (localCoord ((d .left).piece m).F (x : ℂ)) ∈ A := h
    rwa [chart_bank hc hq hx] at h'

theorem seam_apply (hS : Seamed 2 p.raw d) (A : Set Sph) : seamOf p d (pt ⁻¹' A) = lenOf 2 p.raw d 0 A := by
  rw [lenOf_eq (hS.list .left), emb_pt.map_apply]

end CriticalFK.P438
