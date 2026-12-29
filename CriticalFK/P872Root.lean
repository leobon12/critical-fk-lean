import CriticalFK.P872Step
import CriticalFK.P873Stuff
import CriticalFK.P874Split
import CriticalFK.P84Ring
import CriticalFK.P70
import CriticalFK.P73Proofs
import CriticalFK.P659ReadCode

/-! P872: the two root disks and the central ring cover the sphere and have nothing in common. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal
namespace CriticalFK.P872
open I01 S03 ST1

section ring
variable {n : ℕ+} {m : MarkedLoop n} {k l : ℕ} {w : RingWord k l} {D : Disk k} {E : Disk l}
  {e : TutteSide (representative m.map) ≃ RingDart D E} (H : RingInOriginal m w D E e)
include H

/-- The letter number `i` of the ring is a flag, and the other half of its triangle is a ring
dart too. -/
theorem ring_partner {i : Fin (k + l)} {u t : Flag n} (hu : e.symm (.inr (i, w.val i)) = .inl u)
    (ht : triangleOf (representative m.map) t = triangleOf (representative m.map) u) :
    ∃ b, e (.inl t) = .inr (i, b) := by
  have hu' : e (.inl u) = .inr (i, w.val i) := by rw [← hu, e.apply_symm_apply]
  rcases triangle_pair ht.symm with rfl | rfl
  · exact ⟨_, hu'⟩
  · have h1 := H.2.1 (.inl u)
    rw [hu'] at h1
    have h2 : ringNext w D E (.inr (i, w.val i)) = .inr (i, !(w.val i)) := by
      simp only [ringNext, ite_true]
    rw [h2] at h1
    obtain ⟨v, hv⟩ := (H.2.2.1 (tutteNext (representative m.map) (.inl u))).2 (by rw [h1]; trivial)
    rw [hv, P874.next_flag hv] at h1
    exact ⟨_, h1⟩

/-- Two flags of the ring with one letter position are the two halves of one triangle. -/
theorem ring_triangle {i : Fin (k + l)} {b : Bool} {t : Flag n}
    (ht : e (.inl t) = .inr (i, b)) :
    ∃ u, e.symm (.inr (i, w.val i)) = .inl u ∧
      triangleOf (representative m.map) t = triangleOf (representative m.map) u := by
  obtain ⟨u, hu⟩ := (H.2.2.1 (e.symm (.inr (i, w.val i)))).2 (by
    rw [e.apply_symm_apply]; trivial)
  refine ⟨u, hu, ?_⟩
  have hu' : e (.inl u) = .inr (i, w.val i) := by rw [← hu, e.apply_symm_apply]
  by_cases hb : b = w.val i
  · rw [show t = u from Sum.inl.inj (e.injective (by rw [ht, hu', hb]))]
  · have hb' : b = !(w.val i) := by cases b <;> cases hh : w.val i <;> simp_all
    have h1 := H.2.1 (.inl u)
    rw [hu'] at h1
    have h2 : ringNext w D E (.inr (i, w.val i)) = .inr (i, !(w.val i)) := by
      simp only [ringNext, ite_true]
    rw [h2, ← hb', ← ht] at h1
    rw [P874.next_flag (e.injective h1), triangle_seam]
end ring

theorem count_word {k l : ℕ} (w : RingWord k l) : (List.ofFn w.val).count true = k := by
  rw [P874.count_ofFn]
  exact w.2

theorem count_lt {N k : ℕ} (w : Fin N → Bool) (hw : (List.ofFn w).count true = k) (hk : 0 < k)
    (i : ℕ) : ((List.ofFn w).take i).count true - 1 < k := by
  have := (List.take_sublist i (List.ofFn w)).count_le true
  omega

/-- Everything about the central cut except the lengths of the two boundaries. -/
theorem roots_split {x : PalmSample} (hc : ∃ pair, embeddedCut (markedLoop x) = some pair)
    (hk : 0 < palmBlue x) :
    Disjoint (P873.nameDarts x []) (P873.nameDarts x [0]) ∧
    (Disjoint (P873.ringStuff x) (P873.nameDarts x []) ∧
      Disjoint (P873.ringStuff x) (P873.nameDarts x [0])) ∧
    P873.nameCell x [] ∪ P873.nameCell x [0] ∪ (centralPanel x).slice 0 (palmBlue x) = univ := by
  obtain ⟨pair, hp⟩ := hc
  have c1 : mosaicCaller x [] = some (freshCaller x.2.1 pair.1 true) := by
    simp [mosaicCaller, hp]
  have c2 : mosaicCaller x [0] = some (freshCaller x.2.1 pair.2 true) := by
    simp [mosaicCaller, hp, descendMosaicCaller]
  have h1 : P873.nameCell x [] = pair.1.cell := by rw [P873.nameCell, c1]; rfl
  have h2 : P873.nameCell x [0] = pair.2.cell := by rw [P873.nameCell, c2]; rfl
  have h3 : P873.nameDarts x [] = range pair.1.dart := by rw [P873.nameDarts, c1]; rfl
  have h4 : P873.nameDarts x [0] = range pair.2.dart := by rw [P873.nameDarts, c2]; rfl
  rw [h1, h2, h3, h4]
  clear c1 c2 h1 h2 h3 h4
  unfold embeddedCut at hp
  dsimp only at hp
  cases hq : selectedCut (markedLoop x)
      (bluePerimeter (representative (markedLoop x).map) (markedLoop x).loop)
      (redPerimeter (representative (markedLoop x).map) (markedLoop x).loop) with
  | none => rw [hq] at hp; simp only [bind, Option.bind] at hp; contradiction
  | some q =>
    rw [hq] at hp
    simp only [bind, Option.bind] at hp
    split at hp
    case isFalse => contradiction
    case isTrue h =>
    cases Option.some.inj hp
    have H := h.choose_spec
    have hpanel : centralPanel x = ⟨palmBlue x + palmRed x, palmBlue x,
        (fun i => ((List.ofFn q.1.val).take (i.val+1)).count true - 1),
        (fun i => crossedFlag (h.choose.symm (.inr (i,q.1.val i)))),
        (fun i => (ringBase q.1 q.2.1 q.2.2 i).map (fun a => sideNumber (h.choose.symm a))),
        q.1.val⟩ := by
      unfold centralPanel palmBlue palmRed
      dsimp only
      rw [hq]
      exact dif_pos h
    have hring : ∀ d ∈ P873.ringStuff x, ∃ i b, h.choose d = .inr (i, b) := by
      rintro _ ⟨t, ht, rfl⟩
      obtain ⟨i, u, hu, htu⟩ := P874.slice_flag (ht ⟨P874.centre, rfl⟩)
      have key : ∀ r : RingPanel (representative x.2.1.1.1), r = centralPanel x →
          ∀ i, r.flag i = some u →
            ∃ i, h.choose.symm (.inr (i, q.1.val i)) = .inl u := by
        intro r hr
        rw [hpanel] at hr
        subst hr
        exact fun i hi => ⟨i, P874.crossed_some hi⟩
      obtain ⟨i, hi⟩ := key _ rfl i hu
      obtain ⟨b, hb⟩ := ring_partner H hi htu
      exact ⟨i, b, hb⟩
    refine ⟨?_, ⟨?_, ?_⟩, ?_⟩
    · refine Set.disjoint_left.mpr ?_
      rintro _ ⟨a, rfl⟩ ⟨b, hb⟩
      have := h.choose.symm.injective hb
      simp at this
    · refine Set.disjoint_left.mpr ?_
      rintro _ hd ⟨a, rfl⟩
      obtain ⟨i, b, hb⟩ := hring _ hd
      have := (h.choose.apply_symm_apply (.inl (.inl a))).symm.trans hb
      simp at this
    · refine Set.disjoint_left.mpr ?_
      rintro _ hd ⟨a, rfl⟩
      obtain ⟨i, b, hb⟩ := hring _ hd
      have := (h.choose.apply_symm_apply (.inl (.inr a))).symm.trans hb
      simp at this
    refine eq_univ_of_forall fun y => ?_
    obtain ⟨⟨t, s⟩, rfl⟩ := Quotient.exists_rep y
    change flagInclusion _ t s ∈ _
    have hx := (H.2.2.1 (.inl t)).1 ⟨t, rfl⟩
    rcases hd : h.choose (.inl t) with (a | a) | ⟨i, b⟩
    · refine Or.inl (Or.inl (Or.inl (Or.inl (mem_iUnion₂.mpr ⟨t, ⟨a, ?_, t, ?_, rfl⟩, ⟨s, rfl⟩⟩))))
      · intro j _ hj
        rw [hd] at hx
        exact crossed_off hx _ hj
      · exact h.choose.symm_apply_eq.mpr hd.symm
    · refine Or.inl (Or.inr (Or.inl (Or.inl (mem_iUnion₂.mpr ⟨t, ⟨a, ?_, t, ?_, rfl⟩, ⟨s, rfl⟩⟩))))
      · intro j _ hj
        rw [hd] at hx
        exact crossed_off hx _ hj
      · exact h.choose.symm_apply_eq.mpr hd.symm
    · obtain ⟨u, hu, htu⟩ := ring_triangle H hd
      right
      rw [hpanel]
      refine mem_iUnion₂.mpr ⟨t, ⟨i, Nat.zero_le _, ?_, u, ?_, htu⟩, ⟨s, rfl⟩⟩
      · exact count_lt q.1.val (count_word q.1) hk _
      · simp only [hu, crossedFlag]

/-- Almost every sample of the pair law has a central cut and a blue boundary. -/
theorem palm_ae (P : ℝ) : ∀ᵐ x ∂pairLaw P,
    (∃ pair, embeddedCut (markedLoop x) = some pair) ∧ 0 < palmBlue x := by
  apply Measure.ae_smul_measure
  apply (ae_withDensity_iff (P659.palmWeight_measurable P)).mpr
  refine Filter.Eventually.of_forall fun x hx => ?_
  have h : x.2.2.2 = false ∧ 0 < palmBlue x := by
    by_contra hn
    exact hx (if_neg fun hh => hn ⟨hh.1, hh.2.1⟩)
  exact ⟨P505.embeddedCut_exists (P84.U3_ring_of P70.U3_tutte_of P73.U3_gasketWeights_of P73.E3_3_of) _ h.1, h.2⟩

end CriticalFK.P872
