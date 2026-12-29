import CriticalFK.P1989Port
import CriticalFK.P1649Arcs
import CriticalFK.P1649Jump

/-! P1989: an interval on a side and an arc of a rim are good interfaces. -/
noncomputable section
open Set Filter Topology
open scoped Classical
namespace CriticalFK.P1989
open I01 S08 P965 P873 P1514 P1649
open P1893 (Seen LooseSharp Loose)
open P1302 (callers readsTarget)

variable {c : FiniteChartCode} {Q : ℕ → ℝ} {M : ℕ → MosaicMarks} {X : ℕ → PalmSample} {n : S12.Address} {t u : MosaicTime} {v v' : ℕ → ℕ}

/-- **An interval on a side.** -/
theorem Good.side (C : Ctx c Q M X) (hn : readsTarget c n) (ht : IsCut c.key.requests n t) (s : F14.Side) {A B : ℕ → ℤ} {I : ℕ → List ℕ}
    (hA0 : Seen c Q M X n A) (hB0 : Seen c Q M X n B)
    (hr : ∀ᶠ j in atTop, 0 ≤ A j ∧ B j ≤ sideLen (X j) n (stp c Q M X n t j) s + 2)
    (hI : ∀ᶠ j in atTop, Reads (I j) (A j) (B j) (Dep (X j) n (stp c Q M X n t j) s)) : Good c Q M X I := by
  have hk := C.caller n hn
  have hs := seen_side (Q := Q) (M := M) (X := X) hn ht s
  have hA := hs.sub hA0
  have hB := hs.sub hB0
  have st := C.state hn ht
  have at0 := (C.le hk hs hA).congr (q := fun j => A j ≤ 0) (.of_forall fun j => by omega)
  have at1 := (C.lt hk hB hs).congr (q := fun j => 0 < B j) (.of_forall fun j => by omega)
  have at2 := (C.le hk (.const n (-1)) hA).congr (q := fun j => A j ≤ sideLen (X j) n (stp c Q M X n t j) s + 1) (.of_forall fun j => by omega)
  have at3 := (C.lt hk hB (.const n (-1))).congr (q := fun j => sideLen (X j) n (stp c Q M X n t j) s + 1 < B j) (.of_forall fun j => by omega)
  have mem : ∀ {v}, Loc c Q M X n t v → Settles fun j => ∃ y, A j ≤ y ∧ y < B j ∧ Dep (X j) n (stp c Q M X n t j) s y (v j) := by
    intro v L
    refine (((at0.and at1).and L.act).or (((at2.and at3).and L.tgt).or ((L.on s _ (seen_add hA 1)).and (L.on s _ (seen_add hB 1)).not))).congr ?_
    filter_upwards [st] with j ⟨H, _⟩
    constructor
    · rintro ⟨y, h1, h2, ⟨rfl, h3⟩ | ⟨rfl, h3⟩ | ⟨g, h3, h4⟩⟩
      · exact .inl ⟨⟨h1, h2⟩, h3⟩
      · exact .inr (.inl ⟨⟨h1, h2⟩, h3⟩)
      · refine .inr (.inr ⟨⟨g, by omega, h4⟩, ?_⟩)
        rintro ⟨g', h5, h6⟩
        have := (h4.uniq H h6).2; omega
    · rintro (⟨⟨h1, h2⟩, h3⟩ | ⟨⟨h1, h2⟩, h3⟩ | ⟨⟨g, h3, h4⟩, h5⟩)
      · exact ⟨0, h1, h2, .inl ⟨rfl, h3⟩⟩
      · exact ⟨_, h1, h2, .inr (.inl ⟨rfl, h3⟩)⟩
      · refine ⟨sideLen (X j) n (stp c Q M X n t j) s - g, by omega, ?_, .inr (.inr ⟨g, by omega, h4⟩)⟩
        by_contra h6
        exact h5 ⟨g, by omega, h4⟩
  have own : ∀ {y : ℕ → ℤ}, (Seen c Q M X n fun j => sideLen (X j) n (stp c Q M X n t j) s - y j) →
      (∀ᶠ j in atTop, 0 ≤ y j ∧ y j < sideLen (X j) n (stp c Q M X n t j) s + 2) →
      ∃ v, Tame c Q M X v ∧ ∀ᶠ j in atTop, Dep (X j) n (stp c Q M X n t j) s (y j) (v j) := by
    intro y hy hb
    have ex : ∀ᶠ j in atTop, ∃ w, Dep (X j) n (stp c Q M X n t j) s (y j) w := by
      filter_upwards [hb, st] with j ⟨h1, h2⟩ ⟨_, z, hz⟩
      obtain ⟨h3, h4⟩ := dep_reads s hz
      obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le h1
      have h5 : k < ((z.frame.active :: (z.frame.sideList s).reverse) ++ [z.frame.target]).length := by omega
      have := (h4 k _ (List.getElem?_eq_getElem h5) _).2 rfl
      rw [zero_add, ← hk] at this; exact ⟨_, this⟩
    let v : ℕ → ℕ := fun j => if h : ∃ w, Dep (X j) n (stp c Q M X n t j) s (y j) w then h.choose else 0
    have hv : ∀ᶠ j in atTop, Dep (X j) n (stp c Q M X n t j) s (y j) (v j) := ex.mono fun j h => by
      simp only [v, dite_eq_left h]; exact h.choose_spec
    refine ⟨v, ⟨n, .inl ⟨hn, Own.of_home C hn ht ?_ ?_⟩⟩, hv⟩
    · rcases C.eq hk hy hs with q | q
      · refine .inr (.inl ?_)
        filter_upwards [q, hv] with j q1 q2
        rcases q2 with ⟨h0, h⟩ | ⟨h0, h⟩ | ⟨g, hg, h⟩
        · exact h
        · omega
        · have := h.len; omega
      rcases C.eq hk hy (.const n (-1)) with q' | q'
      · refine .inr (.inr (.inl ?_))
        filter_upwards [q', hv] with j q1 q2
        rcases q2 with ⟨h0, h⟩ | ⟨h0, h⟩ | ⟨g, hg, h⟩
        · omega
        · exact h
        · omega
      · refine .inr (.inr (.inr ⟨s, _, hy, ?_⟩))
        filter_upwards [q, q', hv] with j q0 q1 q2
        rcases q2 with ⟨h0, h⟩ | ⟨h0, h⟩ | ⟨g, hg, h⟩
        · exact absurd (by omega) q0
        · exact absurd (by omega) q1
        · exact ⟨g, hg, h⟩
    · filter_upwards [hv, st] with j q2 ⟨H, _⟩
      rcases q2 with ⟨h0, h⟩ | ⟨h0, h⟩ | ⟨g, hg, h⟩
      · exact h.bd H
      · exact h.bd H
      · exact h.bd H
  refine Good.of_reads hI (st.mono fun j H y y' w _ _ _ _ h1 h2 => h1.uniq H.1 h2) (fun v hv => mem (tame_loc C hv hn ht)) ?_ ?_ ?_ ?_
  · intro v v' hv hv'
    have L := tame_loc C hv hn ht
    have L' := tame_loc C hv' hn ht
    refine ((mem L).and ((mem L').and ((L.act.and L'.act.not).or ((L'.tgt.and L.tgt.not).or (tame_pair C hv' hv hn ht s))))).congr ?_
    filter_upwards [st] with j ⟨H, _⟩
    constructor
    · rintro ⟨y, y', h1, h2, h3, h4, h5, h6, h7⟩
      refine ⟨⟨y, h1, h2, h6⟩, ⟨y', h3, h4, h7⟩, ?_⟩
      rcases h6 with ⟨h0, h⟩ | ⟨h0, h⟩ | ⟨g, hg, h⟩ <;> rcases h7 with ⟨h0', h'⟩ | ⟨h0', h'⟩ | ⟨g', hg', h'⟩
      · omega
      · exact .inl ⟨h, fun h8 => h8.not_t H h'⟩
      · exact .inl ⟨h, h'.not_a H⟩
      · omega
      · omega
      · omega
      · have := h.len; omega
      · exact .inr (.inl ⟨h', h.not_t H⟩)
      · exact .inr (.inr ⟨g', g, by omega, h', h⟩)
    · rintro ⟨⟨y, h1, h2, h6⟩, ⟨y', h3, h4, h7⟩, h8⟩
      refine ⟨y, y', h1, h2, h3, h4, ?_, h6, h7⟩
      rcases h6 with ⟨h0, h⟩ | ⟨h0, h⟩ | ⟨g, hg, h⟩ <;> rcases h7 with ⟨h0', h'⟩ | ⟨h0', h'⟩ | ⟨g', hg', h'⟩ <;>
        rcases h8 with ⟨q1, q2⟩ | ⟨q1, q2⟩ | ⟨g1, g2, q0, q1, q2⟩
      all_goals first
        | omega
        | exact absurd h' q2
        | exact absurd h q2
        | exact absurd q1 (h.not_a H)
        | exact absurd q1 (h'.not_t H)
        | exact absurd q1 (IsA.not_t H h')
        | exact absurd h (IsA.not_t H q1)
        | exact absurd h (q2.not_a H)
        | exact absurd h (q2.not_t H)
        | exact absurd h' (q1.not_a H)
        | (have := h'.len; omega)
        | (have := h.len; omega)
        | (have := (h.uniq H q2).2; have := (h'.uniq H q1).2; omega)
  · exact (C.lt hk hB hA).congr (.of_forall fun j => by omega)
  · intro hlt
    exact own hA (by filter_upwards [hr, hlt] with j a b; omega)
  · intro hlt
    exact own (seen_of (seen_add hB 1) (.of_forall fun j => by ring)) (by filter_upwards [hr, hlt] with j a b; omega)


/-! Arcs of a rim. -/

theorem rimZ_iff {x : PalmSample} {n : S12.Address} {y : ℤ} {w : ℕ} (h0 : 0 ≤ y) (h1 : y ≤ rimLen x n) :
    RimZ x n y w ↔ ∃ p : ℕ, Rim x n p w ∧ ((p : ℤ) = y ∨ y = rimLen x n ∧ p = 0) := by
  constructor
  · rintro ⟨p, hp, h⟩
    refine ⟨p, h, ?_⟩
    rcases h1.lt_or_eq with h1 | h1
    · rw [Int.emod_eq_of_lt h0 h1] at hp; exact .inl hp
    · rw [h1, Int.emod_self] at hp; exact .inr ⟨h1, by omega⟩
  · rintro ⟨p, h, rfl | ⟨rfl, rfl⟩⟩
    · exact ⟨p, (Int.emod_eq_of_lt h0 (rim_len h)).symm, h⟩
    · exact ⟨0, by simp, h⟩

/-- **An arc of the rim** between two marked places; it has every slot at most once, and it may run over the slot 0 as its last place. -/
theorem Good.arc (C : Ctx c Q M X) (hn : n ∈ callers c) {A B : ℕ → ℤ} (hA : RP c Q M X n A) (hB : RP c Q M X n B)
    (hr : ∀ᶠ j in atTop, 0 ≤ A j ∧ B j ≤ rimLen (X j) n + 1 ∧ B j ≤ A j + rimLen (X j) n) {I : ℕ → List ℕ}
    (hI : ∀ᶠ j in atTop, Reads (I j) (A j) (B j) (RimZ (X j) n)) : Good c Q M X I := by
  have hR : RP c Q M X n fun j => rimLen (X j) n := .inl (.rim n)
  have hAB := hA.lt C hn hB
  have hfull := hR.lt C hn hB
  -- the place 0 behind the end, and the places in front of the end
  have key : ∀ j, (0 ≤ A j ∧ B j ≤ rimLen (X j) n + 1 ∧ B j ≤ A j + rimLen (X j) n) → ∀ y, A j ≤ y → y < B j → ∀ w, RimZ (X j) n y w ↔
      ∃ p : ℕ, Rim (X j) n p w ∧ ((p : ℤ) = y ∨ y = rimLen (X j) n ∧ p = 0) := fun j h y h1 h2 w => rimZ_iff (by omega) (by omega)
  have inn : ∀ {v}, Tame c Q M X v → Settles fun j => ∃ p : ℕ, A j ≤ p ∧ (p : ℤ) < B j ∧ Rim (X j) n p (v j) := fun hv => by
    have L := tame_rim C hv hn
    refine ((L _ hB).and (L _ hA).not).congr (.of_forall fun j => ⟨fun ⟨p, h1, h2, h3⟩ => ⟨⟨p, h2, h3⟩, fun ⟨p', h4, h5⟩ => ?_⟩, fun ⟨⟨p, h1, h2⟩, h3⟩ => ⟨p, ?_, h1, h2⟩⟩)
    · have := rim_inj h3 h5; omega
    · by_contra hh; exact h3 ⟨p, by omega, h2⟩
  have zer : ∀ {v}, Tame c Q M X v → Settles fun j => Rim (X j) n 0 (v j) := fun hv =>
    (tame_rim C hv hn _ (.inl (.const n 1))).congr (.of_forall fun j => ⟨fun h => ⟨0, by simp, h⟩, fun ⟨p, h, h'⟩ => by rwa [show p = 0 by omega] at h'⟩)
  have own : ∀ {y : ℕ → ℤ}, RP c Q M X n y → (∀ᶠ j in atTop, A j ≤ y j ∧ y j < B j) → ∃ v, Tame c Q M X v ∧ ∀ᶠ j in atTop, RimZ (X j) n (y j) (v j) := by
    intro y hy hb
    rcases hy.lt C hn hR with q | q
    · have ex : ∀ᶠ j in atTop, ∃ w, ∃ p : ℕ, (p : ℤ) = y j ∧ Rim (X j) n p w := by
        filter_upwards [hb, hr, q] with j h1 h2 h3
        obtain ⟨p, hp⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ y j by omega)
        obtain ⟨w, hw⟩ := rim_ex (x := X j) (n := n) (p := p) (by omega)
        exact ⟨w, p, hp.symm, hw⟩
      obtain ⟨v, hv⟩ := ex.choice
      refine ⟨v, ⟨n, Stand.mine C hn ⟨y, hy, hv⟩⟩, ?_⟩
      filter_upwards [hv, hb, hr] with j ⟨p, h1, h2⟩ h3 h4
      exact (key j h4 _ h3.1 h3.2 _).2 ⟨p, h2, .inl h1⟩
    · have ex : ∀ᶠ j in atTop, ∃ w, ∃ p : ℕ, (p : ℤ) = 0 ∧ Rim (X j) n p w := by
        filter_upwards [hb, hr, q] with j h1 h2 h3
        obtain ⟨w, hw⟩ := rim_ex (x := X j) (n := n) (p := 0) (by omega)
        exact ⟨w, 0, rfl, hw⟩
      obtain ⟨v, hv⟩ := ex.choice
      refine ⟨v, ⟨n, Stand.mine C hn ⟨fun _ => 0, .inl (.const n 0), hv⟩⟩, ?_⟩
      filter_upwards [hv, hb, hr, q] with j ⟨p, h1, h2⟩ h3 h4 h5
      exact (key j h4 _ h3.1 h3.2 _).2 ⟨p, h2, .inr ⟨by omega, by omega⟩⟩
  refine Good.of_reads hI ?_ (fun v hv => ?_) (fun v v' hv hv' => ?_) hAB ?_ ?_
  · filter_upwards [hr] with j h y y' w h1 h2 h3 h4 h5 h6
    obtain ⟨p, h5, h7⟩ := (key j h y h1 h2 w).1 h5
    obtain ⟨p', h6, h8⟩ := (key j h y' h3 h4 w).1 h6
    have := rim_inj h5 h6; omega
  · rcases hAB with q | q
    swap
    · exact .inr (q.mono fun j q ⟨y, h1, h2, _⟩ => by omega)
    refine ((inn hv).or (hfull.and (zer hv))).congr ((hr.and q).mono fun j ⟨h, q⟩ => ⟨fun ⟨y, h1, h2, h3⟩ => ?_, ?_⟩)
    · obtain ⟨p, h4, h5 | ⟨h5, rfl⟩⟩ := (key j h y h1 h2 _).1 h3
      · exact .inl ⟨p, by omega, by omega, h4⟩
      · exact .inr ⟨by omega, h4⟩
    · rintro (⟨p, h1, h2, h3⟩ | ⟨h1, h2⟩)
      · exact ⟨p, h1, h2, (key j h p h1 h2 _).2 ⟨p, h3, .inl rfl⟩⟩
      · exact ⟨rimLen (X j) n, by omega, h1, (key j h _ (by omega) h1 _).2 ⟨0, h2, .inr ⟨rfl, rfl⟩⟩⟩
  · rcases hAB with q | q
    swap
    · exact .inr (q.mono fun j q ⟨y, _, h1, h2, _⟩ => by omega)
    refine ((inn hv).and (((inn hv').and (tame_rimPair C hv hv' hn)).or (hfull.and (zer hv')))).congr ((hr.and q).mono fun j ⟨h, q⟩ => ⟨fun ⟨y, y', h1, h2, h1', h2', h0, h3, h3'⟩ => ?_, ?_⟩)
    · obtain ⟨p, h4, h5⟩ := (key j h y h1 h2 _).1 h3
      obtain ⟨p', h4', h5'⟩ := (key j h y' h1' h2' _).1 h3'
      refine ⟨⟨p, by omega, by omega, h4⟩, ?_⟩
      rcases h5' with h5' | ⟨h5', rfl⟩
      · exact .inl ⟨⟨p', by omega, by omega, h4'⟩, p, p', by omega, h4, h4'⟩
      · exact .inr ⟨by omega, h4'⟩
    · rintro ⟨⟨p, h1, h2, h3⟩, ⟨⟨p', h1', h2', h3'⟩, r, r', h4, h5, h6⟩ | ⟨h4, h5⟩⟩
      · have := rim_inj h3 h5; have := rim_inj h3' h6
        exact ⟨p, p', h1, h2, h1', h2', by omega, (key j h p h1 h2 _).2 ⟨p, h3, .inl rfl⟩, (key j h p' h1' h2' _).2 ⟨p', h3', .inl rfl⟩⟩
      · have := rim_len h3
        exact ⟨p, rimLen (X j) n, h1, h2, by omega, h4, this, (key j h p h1 h2 _).2 ⟨p, h3, .inl rfl⟩, (key j h _ (by omega) h4 _).2 ⟨0, h5, .inr ⟨rfl, rfl⟩⟩⟩
  · exact fun hlt => own hA (hlt.mono fun j h => ⟨le_rfl, h⟩)
  · exact fun hlt => own (hB.add (-1)) (hlt.mono fun j h => by omega)

end CriticalFK.P1989
