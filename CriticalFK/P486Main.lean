import CriticalFK.P486Slots
import CriticalFK.P486Area
import CriticalFK.S48StatementsSphere

/-! P486: the frame of a filling extends over the half ring of the cut sphere (`S48.CollarTransfer`). -/
noncomputable section
open Set Topology MeasureTheory
open scoped Classical ENNReal
namespace CriticalFK.P486
open ST1 S03 P84 P84.RingData S48

variable {D : S08.Filling}

/-- The star of a set is a finite union of closed flags. -/
theorem star_closed (F : Frame D) (S : Set ST3.Sphere) : IsClosed (S48.flagStar F S) := by
  refine (Set.toFinite _).isClosed_biUnion fun t _ => ?_
  have : CompactSpace ST1.Triangle := inferInstance
  exact (isCompact_range (F.place.continuous.comp
    (continuous_quot_mk.comp (continuous_const.prodMk continuous_id)))).isClosed

/-- The capped disk of a frame as a cut map. -/
structure CapCut (F : Frame D) where
  G : RingData (DiskDart D.2 ⊕ DiskDart pointDisk) (Fin (D.1+0))
  C : CutOn false (representative F.cap.sample.1) D.2 G
  e : C.e = F.cap.darts
  m : C.emb = Sum.inl
  w : ∀ i, G.w i = true
  b : ∀ i, ringBase (I01.capWord D.1) D.2 pointDisk i = some (.inl (G.base i))
  ring : C.Ring F.cap.anchor

theorem exists_cap (F : Frame D) (hk : 0 < D.1) : Nonempty (CapCut F) := by
  obtain ⟨ha, h1, h2, h3, j, hj, h0⟩ := F.exact
  obtain ⟨G, hw, hs, hb, ⟨C, he, hm⟩, -⟩ := cut_on (M := representative F.cap.sample.1) (w := I01.capWord D.1) (D := D.2)
    (E := pointDisk) (by omega) F.cap.darts ha h1 h2 h3 h0
  exact ⟨⟨G, C, he, hm, fun i => by rw [hw]; rfl, hb, ⟨(j, true), by rw [he]; exact h0⟩⟩⟩

namespace CapCut
variable {F : Frame D} (K : CapCut F)

theorem seam : F.place '' K.C.setL = cir := by rw [K.C.setL_eq K.ring]; exact F.seam
theorem outer : F.place.symm OnePoint.infty ∉ K.C.setA := by
  rw [← F.outer, F.place.symm_apply_apply]; exact K.C.corner_out K.ring
theorem disc : F.place '' K.C.setA = dis := by
  have hne : K.C.setO.Nonempty := ⟨_, F.cap.anchor, triangleCorner 0, Or.inr ⟨K.ring, by
    cases ocb false (representative F.cap.sample.1) F.cap.anchor <;> simp [ht, triangleCorner]⟩, rfl⟩
  rw [K.C.setA_eq, image_union, K.C.place_O K.seam K.outer hne, K.seam, ← dis_diff, sdiff_union_of_subset cir_dis]

/-- The ring flags of the cap by their slots. -/
theorem slot {r : DiskDart D.2} (hr : ∀ i, boundaryDart D.2 i = some ((dP D.2)^[i] r)) (c : BD D.2) (y : Bool)
    {j : ℕ} (hj : j < D.1) (h : (dP D.2)^[j] r = c.1) : ringFlag F.cap j y = some (K.C.fl (.inr (c, y))) := by
  have h1 : K.G.base ⟨j, hj⟩ = K.C.emb c.1 := by
    obtain ⟨d, h2, h3⟩ := base_blue (K.b ⟨j, hj⟩) rfl
    have h0 : rk (I01.capWord D.1).val j true = j := rk_const (fun _ => rfl) j (Nat.le_of_lt hj)
    change boundaryDart D.2 (rk (I01.capWord D.1).val j true) = _ at h2
    rw [h0, hr, Option.some.injEq] at h2
    rw [h3, K.m, ← h2, h]
  have h4 := K.C.rf_spec (K.C.ix c) y
  rw [K.C.rf_fl, ← K.C.ix_eq h1, K.e] at h4
  have h5 : F.cap.darts.symm (.inr (⟨j, hj⟩, y)) = .inl (K.C.fl (.inr (c, y))) := by rw [← h4, Equiv.symm_apply_apply]
  unfold ringFlag
  rw [dite_eq_left (show j < D.1 + 0 from hj)]
  simp only [h5]
end CapCut

/-- The collar from a cut map, for either side. -/
theorem collar_of (x : S09.FiniteMarked) (c : P191.CutCode) (e) (side : Bool) (F : Frame (codeDisk c side)) (K : CapCut F)
    {R : Type} {G : RingData R (Fin (c.1.1 + c.1.2))} (C : CutOn side (representative x.1.2.1) (codeDisk c side).2 G)
    (t : Flag x.1.1) (hrt : C.Ring t) (hcomp : comp (representative x.1.2.1) t = x.2.1) (hw : ∃ i, G.w i = true) (hk : 0 < (codeDisk c side).1)
    (hdart : ∀ t' a, e (.inl t') = sideDart c side a → C.e (.inl t') = .inl (C.emb a))
    (hring : ∀ t' i b, e (.inl t') = .inr (i, b) → ∃ b', C.e (.inl t') = .inr (i, b'))
    (hslot : ∀ r, Function.minimalPeriod (dP (codeDisk c side).2) r = (codeDisk c side).1 →
      (∀ i, boundaryDart (codeDisk c side).2 i = some ((dP (codeDisk c side).2)^[i] r)) → ∀ b q, q ≤ C.len b + 1 →
        (dP (codeDisk c side).2)^[ringSlot c side (G.s^[q] (C.ix b))] r = b.1 ∨
        (dP (codeDisk c side).2)^[ringSlot c side (G.s^[q] (C.ix b))] r = dP (codeDisk c side).2 b.1) :
    ∃ G η, Collar x c e side F G η := by
  obtain ⟨H, hH, hL, hA⟩ := C.exists_place K.C hw ⟨⟨0, hk⟩, K.w _⟩ K.seam K.outer
  obtain ⟨η, hη, hη'⟩ := C.exists_tours K.C hH F.tour F.tour_spec
  refine ⟨H, η, hη, C.positive K.C hw hH, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← hcomp]
    change H '' interfaceTrace _ _ (comp (representative x.1.2.1) t) = _
    rw [← C.setL_eq hrt]; exact hL
  · rw [← hcomp]; exact C.blue_image hL hA hrt
  · intro t' a ha
    obtain ⟨q, rfl, hq⟩ := C.link_same K.C (hdart t' a ha)
    refine ⟨K.C.fl (.inl q), by rw [← K.e, hq, K.m], C.range_same K.C hH q, hη' q, ?_, ?_, C.perimeters K.C q⟩
    · intro h
      exact C.inn_not ⟨q, rfl⟩ ((C.ring_comp hrt _).1 (h.trans hcomp.symm))
    · intro h
      exact K.C.inn_not ⟨q, rfl⟩ ((K.C.ring_comp K.ring _).1 h)
  · intro t' i b p ht hp
    obtain ⟨b', hb'⟩ := hring t' i b ht
    have e1 : (sheet side (representative x.1.2.1)).inc t' (coi side _ t' p) = flagInclusion (representative x.1.2.1).1.val t' p :=
      congrArg (flagInclusion (representative x.1.2.1).1.val t') (co_coi side _ t' p)
    have hin : C.InA t' (coi side _ t' p) := (C.mem_dis hA t' _).1 (by rw [e1]; exact hp)
    obtain ⟨z, hz⟩ := C.exists_rel K.C hw hin
    have hz' := hH _ _ _ hz
    rw [e1] at hz'
    obtain ⟨b₀, q, d, y, hq, hi, hd, p', hp'⟩ := C.rel_point K.C K.w hz (C.rf_eq hb')
    rcases disk_cases (codeDisk c side).2 with ⟨h0, -⟩ | ⟨r, col, hr, hbd⟩
    · exact absurd h0 hk.ne'
    · have h1 := hslot r hr.per hbd b₀ q hq
      rw [← hi] at h1
      obtain ⟨m, hm, h2⟩ := slot_near hk hr.per rfl h1 (hd.imp (congrArg Subtype.val) (congrArg Subtype.val))
      refine ⟨m, hm, y, _, K.slot hbd d y (Nat.mod_lt _ hk) h2, p', ?_⟩
      change F.place (flagInclusion _ _ p') = _
      rw [hp']; exact hz'.symm
  · intro S hS
    have h := C.area_bound K.C (H := H) (pl := F.place) (C.mem_dis hA) (K.C.mem_dis K.disc) (C.range_same K.C hH) hS
      (star_closed F S).measurableSet (fun t ht z hz => mem_iUnion₂.2 ⟨t, ht, hz⟩)
    rw [Fintype.card_fin] at h
    rw [ENNReal.ofReal_natCast]
    exact h

/-- **E2a.** The frame of a filling extends over the half ring of the cut sphere. -/
theorem CollarTransfer_of : CriticalFK.S48.CollarTransfer := by
  rintro x t c e ⟨ht, hkl, hper, hcomp, h1, h2, h3, i₀, hi₀, h0⟩ hk hl side F
  obtain ⟨G, hw, hs, hb, ⟨C, hCe, hCm⟩, C', hCe', hCm'⟩ := cut_on hkl e ht h1 h2 h3 h0
  cases side
  · obtain ⟨K⟩ := exists_cap F hk
    refine collar_of x c e false F K C t ⟨(i₀, true), by rw [hCe]; exact h0⟩ hcomp ?_ hk ?_ ?_ ?_
    · obtain ⟨i, hi⟩ := (word_blue c.2.1).2 hk
      exact ⟨i, by rw [hw]; exact hi⟩
    · intro t' a h; rw [hCe, h, hCm]; rfl
    · intro t' i b h; exact ⟨b, by rw [hCe]; exact h⟩
    · intro r hr1 hr2 b q hq
      exact slot_blue C hCm hw hs hb hk hr1 hr2 b hq
  · obtain ⟨K⟩ := exists_cap F hl
    refine collar_of x c e true F K C' t ⟨(i₀, false), ?_⟩ hcomp ?_ hl ?_ ?_ ?_
    · rw [hCe']; change turn (e (.inl t)) = _; rw [h0]; rfl
    · obtain ⟨i, hi⟩ := (word_red c.2.1).2 hl
      exact ⟨i, by change (!G.w i) = true; rw [hw, hi]; rfl⟩
    · intro t' a h; rw [hCe', hCm']; change turn (e (.inl t')) = _; rw [h]; rfl
    · intro t' i b h; refine ⟨!b, ?_⟩; rw [hCe']; change turn (e (.inl t')) = _; rw [h]; rfl
    · intro r hr1 hr2 b q hq
      exact slot_red C' hCm' hw hs hb hl hr1 hr2 b hq

#print axioms CollarTransfer_of
end CriticalFK.P486
