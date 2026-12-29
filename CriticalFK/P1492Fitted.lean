import CriticalFK.P1492Cap

/-! P1492: two walks with two common intervals fit. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1492
open I01 S03 ST1 P490 P506 P1487

variable {n n' : ℕ+} {M : ST1.Decorated n} {M' : ST1.Decorated n'}
  {W W' : ℕ} {S C : ℕ → EmbeddedDisk M} {g : ℕ → F14.Step} {h f : ℕ → ℤ}
  {S' C' : ℕ → EmbeddedDisk M'} {g' : ℕ → F14.Step} {h' f' : ℕ → ℤ}
  {w : Walk M W S C g h f} {w' : Walk M' W' S' C' g' h' f'} {a a' n₁ c n₂ : ℕ} {l l' r r' β ζ : ℤ} {Win : ℤ → Prop} {δ : ℤ}
  {near far : Set (FlagSphere M.1.val)}

theorem own_link {T E : EmbeddedDisk M} (hT : DiskGeometry T) (hE : DiskGeometry E) {t : Flag n} (h : Own T E t) :
    Own T E (across M.1.val 1 t) :=
  ⟨mem_flip hT h.1, fun h1 => h.2 (by have : .inl (across M.1.val 1 (across M.1.val 1 t)) ∈ range E.dart := mem_flip hE h1; rwa [P70.across_involutive] at this)⟩

theorem inl_flags {T : EmbeddedDisk M} (hT : DiskGeometry T) {t : Flag n} : t ∈ T.flags ↔ .inl t ∈ range T.dart := (good hT).flags_iff t

theorem out_slot {T : EmbeddedDisk M} (hT : DiskGeometry T) {i : ℕ} {t : Flag n} (h : sd T i = some (bs M t)) : .inl t ∉ range T.dart := by
  intro ht
  obtain ⟨a, ha, e⟩ := Option.map_eq_some_iff.1 h
  exact inner_of_has hT e (tri_has hT (P70.triangleOf_triangleFlag M _).symm ht) ⟨i, ha⟩

variable (H : Two w w' a a' n₁ c n₂ l l' r r' β ζ Win δ near far) {R : ℕ → TutteSide M → TutteSide M' → Prop}
  (hR : Pars S h f S' a a' n₁ c n₂ l r R)
include H

namespace Two

theorem ret_lt {x x' : ℕ} (hx : Ret a a' n₁ c n₂ x x') : x < W ∧ x' < W' := by
  have := H.len; have := H.len'
  rcases hx with ⟨i, hi, rfl, rfl⟩ | ⟨i, hi, rfl, rfl⟩ <;> omega

omit H in
theorem ret_iff {x x' y y' : ℕ} (hx : Ret a a' n₁ c n₂ x x') (hy : Ret a a' n₁ c n₂ y y') : x = y ↔ x' = y' := by
  rcases hx with ⟨i, hi, rfl, rfl⟩ | ⟨i, hi, rfl, rfl⟩ <;> rcases hy with ⟨j, hj, rfl, rfl⟩ | ⟨j, hj, rfl, rfl⟩ <;> omega

theorem cap_index {L : ℤ} (hL : Win L) : 1 ≤ (h 0 - L).toNat ∧ (h 0 - L).toNat < (S 0).filling.1 ∧ h 0 - (h 0 - L).toNat = L ∧
    1 ≤ (h' 0 - (L+δ)).toNat ∧ (h' 0 - (L+δ)).toNat < (S' 0).filling.1 ∧ h' 0 - (h' 0 - (L+δ)).toNat = L + δ := by
  obtain ⟨e1, e2, -⟩ := H.win L hL
  have b1 := e1 0 (Nat.zero_le _)
  have b2 := e2 0 (Nat.zero_le _)
  have p1 := w.per 0 (Nat.zero_le _)
  have p2 := w'.per 0 (Nat.zero_le _)
  omega

/-- Two flags over corresponding slots of the window. -/
theorem cap_rel {L : ℤ} (hL : Win L) {u : Flag n} {u' : Flag n'} (hb : u.2 = u'.2) (h1 : sd (S 0) (h 0 - L).toNat = some (bs M u))
    (h2 : sd (S' 0) (h' 0 - (L+δ)).toNat = some (bs M' u')) : CapRel S S' h' Win δ h u u' := by
  have g1 := w.geo 0 (Nat.zero_le _)
  have g2 := w'.geo 0 (Nat.zero_le _)
  refine ⟨out_slot g1 h1, out_slot g2 h2, ⟨hb, ?_⟩, L, hL, h1, h2⟩
  have e1 := slot_occ g1 h1
  have e2 := slot_occ g2 h2
  rw [H.blue, ← e2, decide_eq_decide] at e1
  exact e1

theorem not_gap_cap {u' : Flag n'} (h1 : .inl u' ∉ range (S' 0).dart) : ¬ GapF S' a' n₁ c u' := by
  rintro ⟨x, hx, hx2, h2, -⟩
  exact h1 (w'.nest (Nat.zero_le x) (by have := H.len'; omega) h2)

omit H in
theorem bit_exists (q : TutteSide M) (hq : ∃ p, q = .inr p) (b : Bool) : ∃ u, bs M u = q ∧ u.2 = b := by
  obtain ⟨p, rfl⟩ := hq
  have e : bs M (triangleFlag M p) = .inr p := congrArg Sum.inr (P70.triangleOf_triangleFlag M p)
  by_cases hb : (triangleFlag M p).2 = b
  · exact ⟨_, e, hb⟩
  · refine ⟨seam M (triangleFlag M p), (congrArg Sum.inr (P70.triangleOf_seam M _)).trans e, ?_⟩
    rw [P70.seam_bit]; cases h : (triangleFlag M p).2 <;> cases b <;> simp_all

include hR

omit H in
theorem mem_ret {x x' u u'} (hx : Ret a a' n₁ c n₂ x x') (h1 : R x (.inl u) (.inl u')) :
    Own (S x) (S (x+1)) u ∧ Own (S' x') (S' (x'+1)) u' :=
  have := (hR x x' hx).mem h1; ⟨⟨this.1, this.2.2.1⟩, this.2.1, this.2.2.2⟩

theorem ret_in {x x' u u'} (hx : Ret a a' n₁ c n₂ x x') (h1 : R x (.inl u) (.inl u')) :
    .inl u ∈ range (S 0).dart ∧ .inl u' ∈ range (S' 0).dart :=
  ⟨w.nest (Nat.zero_le x) (H.ret_lt hx).1.le (mem_ret hR hx h1).1.1, w'.nest (Nat.zero_le x') (H.ret_lt hx).2.le (mem_ret hR hx h1).2.1⟩

theorem cap_link (cd : CapGeo (S 0)) (cd' : CapGeo (S' 0)) {u u'} (h1 : CapRel S S' h' Win δ h u u') {p : Triangle}
    (hc : flagInclusion M'.1.val u' p ∈ (S' 0).cell) : CapRel S S' h' Win δ h (across M.1.val 1 u) (across M'.1.val 1 u') ∨
    (flagInclusion M.1.val (across M.1.val 1 u) p ∈ far ∧ ¬ GapF S' a' n₁ c (across M'.1.val 1 u') ∧
      ∀ v, ¬ Rel S S' h' a a' n₁ c n₂ Win δ h R v (across M'.1.val 1 u')) := by
  obtain ⟨o1, o2, hs, L, hL, e1, e2⟩ := h1
  have g1 := w.geo 0 (Nat.zero_le _)
  have g2 := w'.geo 0 (Nat.zero_le _)
  have p1 := w.per 0 (Nat.zero_le _)
  have p2 := w'.per 0 (Nat.zero_le _)
  have c1 := H.cap_index hL
  obtain ⟨i, hi, e3, e4⟩ := cd.link u o1
  obtain ⟨i', hi', e3', e4'⟩ := cd'.link u' o2
  cases sd_inj g1 c1.2.1 hi e1 e3
  cases sd_inj g2 c1.2.2.2.2.1 hi' e2 e3'
  rw [← hs.1, ← H.blue] at e4'
  have hbit : (across M.1.val 1 u).2 = (across M'.1.val 1 u').2 := by
    have : ∀ {n : ℕ+} (M : ST1.Decorated n) (u : Flag n), (across M.1.val 1 u).2 = !u.2 := fun M u => P70.across_bit _ _ _
    rw [this, this, hs.1]
  have o2' : .inl (across M'.1.val 1 u') ∉ range (S' 0).dart := fun h => o2 (by have : .inl (across M'.1.val 1 (across M'.1.val 1 u')) ∈ range (S' 0).dart := mem_flip g2 h; rwa [P70.across_involutive] at this)
  -- the next slot in both maps
  obtain ⟨k, k', L₂, hk, hk', e5, e5', e6⟩ : ∃ (k k' : ℕ) (L₂ : ℤ), k < (S 0).filling.1 ∧ k' < (S' 0).filling.1 ∧
      sd (S 0) k = some (bs M (across M.1.val 1 u)) ∧ sd (S' 0) k' = some (bs M' (across M'.1.val 1 u')) ∧
      (h 0 - k = L₂ ∨ k = 0 ∧ L₂ < f 0) ∧ (h' 0 - k' = L₂ + δ ∨ k' = 0 ∧ L₂ + δ < f' 0) := by
    by_cases hb : u.2 = !(S 0).blue
    · rw [ite_eq_left hb] at e4 e4'
      refine ⟨_, _, L - 1, Nat.mod_lt _ (by omega), Nat.mod_lt _ (by omega), e4, e4', ?_, ?_⟩
      · rcases Nat.lt_or_ge ((h 0 - L).toNat + 1) (S 0).filling.1 with h3 | h3
        · rw [Nat.mod_eq_of_lt h3]; left; push_cast; omega
        · right; rw [show (h 0 - L).toNat + 1 = (S 0).filling.1 by omega, Nat.mod_self]; exact ⟨rfl, by omega⟩
      · rcases Nat.lt_or_ge ((h' 0 - (L+δ)).toNat + 1) (S' 0).filling.1 with h3 | h3
        · rw [Nat.mod_eq_of_lt h3]; left; push_cast; omega
        · right; rw [show (h' 0 - (L+δ)).toNat + 1 = (S' 0).filling.1 by omega, Nat.mod_self]; exact ⟨rfl, by omega⟩
    · rw [ite_eq_right hb] at e4 e4'
      refine ⟨_, _, L + 1, Nat.mod_lt _ (by omega), Nat.mod_lt _ (by omega), e4, e4', ?_, ?_⟩
      · rw [show (h 0 - L).toNat + (S 0).filling.1 - 1 = ((h 0 - L).toNat - 1) + (S 0).filling.1 by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        left; omega
      · rw [show (h' 0 - (L+δ)).toNat + (S' 0).filling.1 - 1 = ((h' 0 - (L+δ)).toNat - 1) + (S' 0).filling.1 by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        left; omega
  have hWk : ∀ {L}, Win L → (f 0 ≤ L ∧ L < h 0) ∧ f' 0 ≤ L + δ ∧ L + δ < h' 0 := fun hL =>
    ⟨(H.win _ hL).1 0 (Nat.zero_le _), (H.win _ hL).2.1 0 (Nat.zero_le _)⟩
  by_cases hw : Win L₂
  · left
    have b := hWk hw
    refine H.cap_rel hw hbit ?_ ?_
    · rw [show (h 0 - L₂).toNat = k by omega]; exact e5
    · rw [show (h' 0 - (L₂+δ)).toNat = k' by omega]; exact e5'
  · right
    have hwin2 : ¬ Win (h 0 - k) := fun h3 => by
      have b := hWk h3
      exact hw (by rwa [show L₂ = h 0 - k by omega])
    refine ⟨?_, H.not_gap_cap o2', ?_⟩
    · refine H.rimFar k hk hwin2 ?_
      rw [sd_trace e5]
      refine on_base ?_
      have h7 := cd'.cell u' o2 p hc
      rw [← bi_sim hs] at h7
      have h8 : bi M (across M.1.val 1 u) = bi M u := by
        have h9 := (slot_occ g1 e5).trans (slot_occ g1 e1).symm
        rw [decide_eq_decide] at h9
        unfold bi; simp only [h9]
      rw [h8]; exact h7
    · rintro v (⟨x, x', hx, h2⟩ | ⟨-, -, -, L₃, h3, h4, h5⟩)
      · exact o2' (H.ret_in hR hx h2).2
      · have h6 := H.cap_index h3
        have h7 := sd_inj g2 h6.2.2.2.2.1 hk' h5 e5'
        have b := hWk h3
        exact hw (by rwa [show L₂ = L₃ by omega])

theorem fit (cd : CapGeo (S 0)) (cd' : CapGeo (S' 0)) :
    Fit (S 0) (S' 0) near far (Rel S S' h' a a' n₁ c n₂ Win δ h R) (GapF S' a' n₁ c) (OutF W' S' h' a' n₁ c n₂ Win δ) := by
  have g1 := w.geo 0 (Nat.zero_le _)
  have g2 := w'.geo 0 (Nat.zero_le _)
  have l1 := H.len
  have l2 := H.len'
  have base1 : ∀ {n : ℕ+} {M : ST1.Decorated n} {T : EmbeddedDisk M} {u : Flag n}, CapGeo T → .inl u ∉ range T.dart → bs M u ∈ range T.dart :=
    fun cd hu => let ⟨i, _, h1, _⟩ := cd.link _ hu; sd_mem h1
  have sim : ∀ {u u'}, Rel S S' h' a a' n₁ c n₂ Win δ h R u u' → Sim M M' u u' := by
    rintro u u' (⟨x, x', hx, h1⟩ | h1)
    exacts [(hR x x' hx).sim h1, h1.2.2.1]
  have own' : ∀ {x}, x < W' → ∀ {u'}, Own (S' x) (S' (x+1)) u' → .inl u' ∈ range (S' 0).dart := fun hx _ h1 =>
    w'.nest (Nat.zero_le _) hx.le h1.1
  have rgap : ∀ {u u'}, Rel S S' h' a a' n₁ c n₂ Win δ h R u u' → ¬ GapF S' a' n₁ c u' := by
    rintro u u' (⟨x, x', hx, h1⟩ | h1) h2
    · obtain ⟨y, hy, hy2, h2⟩ := h2
      have := w'.own_unique (H.ret_lt hx).2 (by omega) (mem_ret hR hx h1).2 h2
      rcases hx with ⟨i, hi, rfl, rfl⟩ | ⟨i, hi, rfl, rfl⟩ <;> omega
    · exact H.not_gap_cap h1.2.1 h2
  have rout : ∀ {u u'}, Rel S S' h' a a' n₁ c n₂ Win δ h R u u' → ¬ OutF W' S' h' a' n₁ c n₂ Win δ u' := by
    rintro u u' (⟨x, x', hx, h1⟩ | ⟨-, h1, -, L, hL, -, h3⟩) h2
    · have m := (mem_ret hR hx h1).2
      rcases h2 with ⟨y, hy, h2⟩ | h2 | h2
      · have := w'.own_unique (H.ret_lt hx).2 (by omega) m h2
        rcases hx with ⟨i, hi, rfl, rfl⟩ | ⟨i, hi, rfl, rfl⟩ <;> omega
      · exact m.2 (w'.nest (H.ret_lt hx).2 le_rfl h2)
      · exact h2.1 (H.ret_in hR hx h1).2
    · rcases h2 with ⟨y, hy, h2⟩ | h2 | ⟨-, i, hi, h4, h5⟩
      · exact h1 (own' (by omega) h2)
      · exact h1 (w'.nest (Nat.zero_le _) le_rfl h2)
      · have c1 := H.cap_index hL
        have := sd_inj g2 c1.2.2.2.2.1 hi h3 h4
        exact h5 L hL (by omega)
  refine ⟨?_, ?_, sim, ?_, ?_, ?_, ?_, ?_, ?_, rgap, rout, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro u u' v' (⟨x, x', hx, h1⟩ | h1) (⟨y, y', hy, h2⟩ | h2)
    · have e := w.own_unique (H.ret_lt hx).1 (H.ret_lt hy).1 (mem_ret hR hx h1).1 (mem_ret hR hy h2).1
      subst e
      exact Sum.inl.inj ((hR x x' hx).right h1 h2)
    · exact (h2.1 (H.ret_in hR hx h1).1).elim
    · exact (h1.1 (H.ret_in hR hy h2).1).elim
    · obtain ⟨-, -, s1, L, hL, e1, e2⟩ := h1
      obtain ⟨-, -, s2, L₂, hL₂, e3, e4⟩ := h2
      have c1 := H.cap_index hL
      have c2 := H.cap_index hL₂
      have := sd_inj g1 c1.2.1 c2.2.1 e1 e3
      obtain rfl : L = L₂ := by omega
      exact tri_bit (sd_eq e2 e4) (s1.1.symm.trans s2.1)
  · rintro u v u' (⟨x, x', hx, h1⟩ | h1) (⟨y, y', hy, h2⟩ | h2)
    · have e := w'.own_unique (H.ret_lt hx).2 (H.ret_lt hy).2 (mem_ret hR hx h1).2 (mem_ret hR hy h2).2
      obtain rfl := (ret_iff hx hy).2 e
      exact Sum.inl.inj ((hR x x' hx).left h1 h2)
    · exact (h2.2.1 (H.ret_in hR hx h1).2).elim
    · exact (h1.2.1 (H.ret_in hR hy h2).2).elim
    · obtain ⟨-, -, s1, L, hL, e1, e2⟩ := h1
      obtain ⟨-, -, s2, L₂, hL₂, e3, e4⟩ := h2
      have c1 := H.cap_index hL
      have c2 := H.cap_index hL₂
      have := sd_inj g2 c1.2.2.2.2.1 c2.2.2.2.2.1 e2 e4
      obtain rfl : L = L₂ := by omega
      exact tri_bit (sd_eq e1 e3) (s1.1.trans s2.1.symm)
  · rintro u u' (⟨x, x', hx, h1⟩ | ⟨-, -, s1, L, hL, e1, e2⟩)
    · exact .inl ⟨x, x', hx, (hR x x' hx).seam h1⟩
    · refine .inr (H.cap_rel hL (sim_seam s1).1 ?_ ?_)
      · rw [e1]; exact congrArg some (congrArg Sum.inr (P70.triangleOf_seam M u).symm)
      · rw [e2]; exact congrArg some (congrArg Sum.inr (P70.triangleOf_seam M' u').symm)
  · rintro u' ⟨x, hx, hx2, h1⟩
    exact ⟨x, hx, hx2, own_seam (w'.geo x (by omega)) (w'.geo (x+1) (by omega)) h1⟩
  · rintro u' (⟨x, hx, h1⟩ | h1 | ⟨h1, i, hi, h2, h3⟩)
    · exact .inl ⟨x, hx, own_seam (w'.geo x (by omega)) (w'.geo (x+1) (by omega)) h1⟩
    · exact .inr (.inl (has_seam (w'.geo W' le_rfl) h1).1)
    · refine .inr (.inr ⟨fun h4 => h1 (by have := (has_seam g2 h4).1; rwa [P70.seam_involutive] at this), i, hi, ?_, h3⟩)
      rw [h2]; exact congrArg some (congrArg Sum.inr (P70.triangleOf_seam M' u').symm)
  · rintro u' ⟨x, hx, hx2, h1⟩
    exact ⟨x, hx, hx2, own_link (w'.geo x (by omega)) (w'.geo (x+1) (by omega)) h1⟩
  · rintro u' h1 ⟨y, hy, hy2, h2⟩
    have h3 := own_link (w'.geo y (by omega)) (w'.geo (y+1) (by omega)) h2
    rw [P70.across_involutive] at h3
    rcases h1 with ⟨x, hx, h1⟩ | h1 | h1
    · have := w'.own_unique (by omega) (by omega) h1 h3; omega
    · exact h3.2 (w'.nest (by omega) le_rfl h1)
    · exact h1.1 (own' (by omega) h3)
  · intro u'
    by_cases h1 : .inl u' ∈ range (S' 0).dart
    · rcases Walk.owner (S := S') (Nat.zero_le W') le_rfl h1 with ⟨x, -, hx, h2⟩ | h2
      · by_cases hr : ∃ y, Ret a a' n₁ c n₂ y x
        · obtain ⟨y, hy⟩ := hr
          obtain ⟨s, hs⟩ := (hR y x hy).total' h2.1 h2.2
          rcases (hR y x hy).kind hs with ⟨t, v, rfl, -⟩ | ⟨_, _, -, e⟩
          · exact .inr (.inr ⟨t, .inl ⟨y, x, hy, hs⟩⟩)
          · cases e
        · by_cases hg : a' + n₁ ≤ x ∧ x < a' + n₁ + c
          · exact .inl ⟨x, hg.1, hg.2, h2⟩
          · refine .inr (.inl (.inl ⟨x, ?_, h2⟩))
            by_contra h3
            rcases lt_or_ge x (a'+n₁) with h4 | h4
            · exact hr ⟨a + (x - a'), .inl ⟨x - a', by omega, rfl, by omega⟩⟩
            · exact hr ⟨a + n₁ + c + (x - (a'+n₁+c)), .inr ⟨x - (a'+n₁+c), by omega, rfl, by omega⟩⟩
      · exact .inr (.inl (.inr (.inl h2)))
    · obtain ⟨i, hi, h2, -⟩ := cd'.link u' h1
      by_cases hw : ∃ L, Win L ∧ h' 0 - i = L + δ
      · obtain ⟨L, hL, e⟩ := hw
        have c1 := H.cap_index hL
        obtain ⟨s, hs⟩ := sd_exists (S 0) c1.2.1
        obtain ⟨u, rfl, hb⟩ := bit_exists s (sd_inr g1 hs) u'.2
        refine .inr (.inr ⟨u, .inr (H.cap_rel hL hb hs ?_)⟩)
        rw [show (h' 0 - (L+δ)).toNat = i by omega]; exact h2
      · exact .inr (.inl (.inr (.inr ⟨h1, i, hi, h2, fun L hL e => hw ⟨L, hL, e⟩⟩)))
  · rintro u' ⟨y, hy, hy2, h2⟩ (⟨x, hx, h1⟩ | h1 | h1)
    · have := w'.own_unique (by omega) (by omega) h1 h2; omega
    · exact h2.2 (w'.nest (by omega) le_rfl h1)
    · exact h1.1 (own' (by omega) h2)
  · intro u
    by_cases h1 : .inl u ∈ range (S 0).dart
    · rcases Walk.owner (S := S) (Nat.zero_le W) le_rfl h1 with ⟨x, -, hx, h2⟩ | h2
      · by_cases hr : ∃ y, Ret a a' n₁ c n₂ x y
        · obtain ⟨y, hy⟩ := hr
          obtain ⟨s, hs⟩ := (hR x y hy).total h2.1 h2.2
          rcases (hR x y hy).kind hs with ⟨v, t, -, rfl⟩ | ⟨_, _, e, -⟩
          · exact .inr (.inr ⟨t, .inl ⟨x, y, hy, hs⟩⟩)
          · cases e
        · by_cases hg : a + n₁ ≤ x ∧ x < a + n₁ + c
          · exact .inl (inter_subset_left.trans (H.gapNear x hg.1 hg.2 u h2))
          · refine .inr (.inl (inter_subset_left.trans (H.outFar x ?_ u h2)))
            by_contra h3
            rcases lt_or_ge x (a+n₁) with h4 | h4
            · exact hr ⟨a' + (x - a), .inl ⟨x - a, by omega, by omega, rfl⟩⟩
            · exact hr ⟨a' + n₁ + c + (x - (a+n₁+c)), .inr ⟨x - (a+n₁+c), by omega, by omega, rfl⟩⟩
      · exact .inr (.inl (inter_subset_left.trans (H.lastFar u h2)))
    · obtain ⟨i, hi, h2, -⟩ := cd.link u h1
      right
      by_cases hw : Win (h 0 - i)
      · right
        have c1 := H.cap_index hw
        obtain ⟨s, hs⟩ := sd_exists (S' 0) c1.2.2.2.2.1
        obtain ⟨u', rfl, hb⟩ := bit_exists s (sd_inr g2 hs) u.2
        refine ⟨u', .inr (H.cap_rel hw hb.symm ?_ hs)⟩
        rw [show (h 0 - (h 0 - i)).toNat = i by omega]; exact h2
      · left
        rintro _ ⟨⟨p, rfl⟩, hp⟩
        exact H.rimFar i hi hw (by rw [sd_trace h2]; exact on_base (cd.cell u h1 p hp))
  · rintro u u' (⟨x, x', hx, h1⟩ | ⟨o1, o2, s1, L, hL, e1, e2⟩) p
    · have m := H.ret_in hR hx h1
      exact iff_of_true (flag_cell ((inl_flags g1).2 m.1) ⟨p, rfl⟩) (flag_cell ((inl_flags g2).2 m.2) ⟨p, rfl⟩)
    · constructor
      · intro h1
        have h2 := cd.cell u o1 p h1
        rw [bi_sim s1] at h2
        have h3 := on_base h2
        rw [← sd_trace e2] at h3
        exact slotTrace_cell _ _ h3
      · intro h1
        have h2 := cd'.cell u' o2 p h1
        rw [← bi_sim s1] at h2
        have h3 := on_base h2
        rw [← sd_trace e1] at h3
        exact slotTrace_cell _ _ h3
  · rintro u u' (⟨x, x', hx, h1⟩ | h1) hu
    · exact (inl_flags g2).2 (H.ret_in hR hx h1).2
    · exact (h1.1 ((inl_flags g1).1 hu)).elim
  · rintro u u' p (⟨x, x', hx, h1⟩ | h1) hp hc
    · exact .inl (.inl ⟨x, x', hx, (hR x x' hx).flip h1⟩)
    · rcases H.cap_link hR cd cd' h1 hc with h2 | ⟨h2, h3, h4⟩
      · exact .inl (.inr h2)
      · exact .inr ⟨mem_of_eq_of_mem (glue_eq M u 1 hp).symm h2, h3, h4⟩
  · intro u'
    refine H.edge hR _ ?_
    by_cases h1 : .inl u' ∈ range (S' 0).dart
    · exact (has_seam g2 h1).2
    · exact base1 cd' h1

end Two

end CriticalFK.P1492
