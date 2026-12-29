import CriticalFK.P2115Port
import CriticalFK.P1989Reads

/-! P2115: an interval on a side and an arc of a rim are good interfaces. -/
noncomputable section
open Set Filter Topology
open scoped Classical
namespace CriticalFK.P2115
open I01 S08 P965 P873 P1514 P1649
open P1989 (rim_inj rim_val rim_len rim_nonneg rim_ex rim_bd rim_of_bd rimZ_iff)

variable {W : World} {n : W.ι → S12.Address} {t u : W.ι → ℕ} {v v' : W.ι → ℕ}

/-- **An interval on a side.** -/
theorem Good.side (C : Ctx W) (hn : W.Rd n) (ht : W.Cut n t) (s : F14.Side) {A B : W.ι → ℤ} {I : W.ι → List ℕ}
    (hA : W.HP n s t fun j => sideLen (W.x j) (n j) (t j) s - A j) (hB : W.HP n s t fun j => sideLen (W.x j) (n j) (t j) s - B j)
    (hr : ∀ᶠ j in W.F, 0 ≤ A j ∧ B j ≤ sideLen (W.x j) (n j) (t j) s + 2)
    (hI : ∀ᶠ j in W.F, Reads (I j) (A j) (B j) (Dep (W.x j) (n j) (t j) s)) : Good W I := by
  have hk := C.caller n hn
  have hs := C.hp_side hn ht s
  have st := C.state hn ht
  have at0 := (C.hp_le hn ht hs hA).congr (q := fun j => A j ≤ 0) (.of_forall fun j => by omega)
  have at1 := (C.hp_lt hn ht hB hs).congr (q := fun j => 0 < B j) (.of_forall fun j => by omega)
  have at2 := (C.hp_le hn ht (C.hp_const hn ht (-1)) hA).congr (q := fun j => A j ≤ sideLen (W.x j) (n j) (t j) s + 1) (.of_forall fun j => by omega)
  have at3 := (C.hp_lt hn ht hB (C.hp_const hn ht (-1))).congr (q := fun j => sideLen (W.x j) (n j) (t j) s + 1 < B j) (.of_forall fun j => by omega)
  have mem : ∀ {v}, Loc W n t v → Settles W.F fun j => ∃ y, A j ≤ y ∧ y < B j ∧ Dep (W.x j) (n j) (t j) s y (v j) := by
    intro v L
    refine (((at0.and at1).and L.act).or (((at2.and at3).and L.tgt).or ((L.on s _ (C.hp_add hA 1)).and (L.on s _ (C.hp_add hB 1)).not))).congr ?_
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
      · refine ⟨sideLen (W.x j) (n j) (t j) s - g, by omega, ?_, .inr (.inr ⟨g, by omega, h4⟩)⟩
        by_contra h6
        exact h5 ⟨g, by omega, h4⟩
  have own : ∀ {y : W.ι → ℤ}, (W.HP n s t fun j => sideLen (W.x j) (n j) (t j) s - y j) →
      (∀ᶠ j in W.F, 0 ≤ y j ∧ y j < sideLen (W.x j) (n j) (t j) s + 2) →
      ∃ v, Tame W v ∧ ∀ᶠ j in W.F, Dep (W.x j) (n j) (t j) s (y j) (v j) := by
    intro y hy hb
    have ex : ∀ᶠ j in W.F, ∃ w, Dep (W.x j) (n j) (t j) s (y j) w := by
      filter_upwards [hb, st] with j ⟨h1, h2⟩ ⟨_, z, hz⟩
      obtain ⟨h3, h4⟩ := dep_reads s hz
      obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le h1
      have h5 : k < ((z.frame.active :: (z.frame.sideList s).reverse) ++ [z.frame.target]).length := by omega
      have := (h4 k _ (List.getElem?_eq_getElem h5) _).2 rfl
      rw [zero_add, ← hk] at this; exact ⟨_, this⟩
    let v : W.ι → ℕ := fun j => if h : ∃ w, Dep (W.x j) (n j) (t j) s (y j) w then h.choose else 0
    have hv : ∀ᶠ j in W.F, Dep (W.x j) (n j) (t j) s (y j) (v j) := ex.mono fun j h => by
      simp only [v, dite_eq_left h]; exact h.choose_spec
    refine ⟨v, ⟨n, .inl ⟨hn, Own.of_home C hn ht ?_ ?_⟩⟩, hv⟩
    · rcases C.hp_eq hn ht hy hs with q | q
      · refine .inr (.inl ?_)
        filter_upwards [q, hv] with j q1 q2
        rcases q2 with ⟨h0, h⟩ | ⟨h0, h⟩ | ⟨g, hg, h⟩
        · exact h
        · omega
        · have := h.len; omega
      rcases C.hp_eq hn ht hy (C.hp_const hn ht (-1)) with q' | q'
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
  · exact (C.hp_lt hn ht hB hA).congr (.of_forall fun j => by omega)
  · intro hlt
    exact own hA (by filter_upwards [hr, hlt] with j a b; omega)
  · intro hlt
    exact own (C.hp_congr (C.hp_add hB 1) (.of_forall fun j => by ring)) (by filter_upwards [hr, hlt] with j a b; omega)


/-! Arcs of a rim. -/

/-- **An arc of the rim** between two marked places; it has every slot at most once, and it may run over the slot 0 as its last place. -/
theorem Good.arc (C : Ctx W) (hn : W.Cal n) {A B : W.ι → ℤ} (hA : W.RP n A) (hB : W.RP n B)
    (hr : ∀ᶠ j in W.F, 0 ≤ A j ∧ B j ≤ rimLen (W.x j) (n j) + 1 ∧ B j ≤ A j + rimLen (W.x j) (n j)) {I : W.ι → List ℕ}
    (hI : ∀ᶠ j in W.F, Reads (I j) (A j) (B j) (RimZ (W.x j) (n j))) : Good W I := by
  have hR : W.RP n fun j => rimLen (W.x j) (n j) := C.rp_full hn
  have hAB := C.rp_lt hn hA hB
  have hfull := C.rp_lt hn hR hB
  -- the place 0 behind the end, and the places in front of the end
  have key : ∀ j, (0 ≤ A j ∧ B j ≤ rimLen (W.x j) (n j) + 1 ∧ B j ≤ A j + rimLen (W.x j) (n j)) → ∀ y, A j ≤ y → y < B j → ∀ w, RimZ (W.x j) (n j) y w ↔
      ∃ p : ℕ, Rim (W.x j) (n j) p w ∧ ((p : ℤ) = y ∨ y = rimLen (W.x j) (n j) ∧ p = 0) := fun j h y h1 h2 w => rimZ_iff (by omega) (by omega)
  have inn : ∀ {v}, Tame W v → Settles W.F fun j => ∃ p : ℕ, A j ≤ p ∧ (p : ℤ) < B j ∧ Rim (W.x j) (n j) p (v j) := fun hv => by
    have L := tame_rim C hv hn
    refine ((L _ hB).and (L _ hA).not).congr (.of_forall fun j => ⟨fun ⟨p, h1, h2, h3⟩ => ⟨⟨p, h2, h3⟩, fun ⟨p', h4, h5⟩ => ?_⟩, fun ⟨⟨p, h1, h2⟩, h3⟩ => ⟨p, ?_, h1, h2⟩⟩)
    · have := rim_inj h3 h5; omega
    · by_contra hh; exact h3 ⟨p, by omega, h2⟩
  have zer : ∀ {v}, Tame W v → Settles W.F fun j => Rim (W.x j) (n j) 0 (v j) := fun hv =>
    (tame_rim C hv hn _ (C.rp_const hn 1)).congr (.of_forall fun j => ⟨fun h => ⟨0, by simp, h⟩, fun ⟨p, h, h'⟩ => by rwa [show p = 0 by omega] at h'⟩)
  have own : ∀ {y : W.ι → ℤ}, W.RP n y → (∀ᶠ j in W.F, A j ≤ y j ∧ y j < B j) → ∃ v, Tame W v ∧ ∀ᶠ j in W.F, RimZ (W.x j) (n j) (y j) (v j) := by
    intro y hy hb
    rcases C.rp_lt hn hy hR with q | q
    · have ex : ∀ᶠ j in W.F, ∃ w, ∃ p : ℕ, (p : ℤ) = y j ∧ Rim (W.x j) (n j) p w := by
        filter_upwards [hb, hr, q] with j h1 h2 h3
        obtain ⟨p, hp⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ y j by omega)
        obtain ⟨w, hw⟩ := rim_ex (x := W.x j) (n := n j) (p := p) (by omega)
        exact ⟨w, p, hp.symm, hw⟩
      obtain ⟨v, hv⟩ := ex.choice
      refine ⟨v, ⟨n, Stand.mine C hn ⟨y, hy, hv⟩⟩, ?_⟩
      filter_upwards [hv, hb, hr] with j ⟨p, h1, h2⟩ h3 h4
      exact (key j h4 _ h3.1 h3.2 _).2 ⟨p, h2, .inl h1⟩
    · have ex : ∀ᶠ j in W.F, ∃ w, ∃ p : ℕ, (p : ℤ) = 0 ∧ Rim (W.x j) (n j) p w := by
        filter_upwards [hb, hr, q] with j h1 h2 h3
        obtain ⟨w, hw⟩ := rim_ex (x := W.x j) (n := n j) (p := 0) (by omega)
        exact ⟨w, 0, rfl, hw⟩
      obtain ⟨v, hv⟩ := ex.choice
      refine ⟨v, ⟨n, Stand.mine C hn ⟨fun _ => 0, C.rp_const hn 0, hv⟩⟩, ?_⟩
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
      · exact ⟨rimLen (W.x j) (n j), by omega, h1, (key j h _ (by omega) h1 _).2 ⟨0, h2, .inr ⟨rfl, rfl⟩⟩⟩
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
        exact ⟨p, rimLen (W.x j) (n j), h1, h2, by omega, h4, this, (key j h p h1 h2 _).2 ⟨p, h3, .inl rfl⟩, (key j h _ (by omega) h4 _).2 ⟨0, h5, .inr ⟨rfl, rfl⟩⟩⟩
  · exact fun hlt => own hA (hlt.mono fun j h => ⟨le_rfl, h⟩)
  · exact fun hlt => own (C.rp_add hB (-1)) (hlt.mono fun j h => by omega)

end CriticalFK.P2115
