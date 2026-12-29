import CriticalFK.P2279Cut
import CriticalFK.P2246Plan

/-! P2279: **the door of a sweep** (`Gap4_of`). The rims before and after the sweep are U ++ C and N ++ C (`Cut`). A pair which is new after the sweep has a new label or stands where C closes up. New labels are compared by
their positions, old ones by the slot at the end of U beside them, which has the same corner P. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2279
open I01 S03 P1856 P2051 P2052 P2129 P2246

/-! ### Neighbours in M ++ C -/
section lists
variable {M C : List ℕ} {v w : ℕ}

theorem cyc_join (hv : M[M.length - 1]? = some v) (hw : C[0]? = some w) : Cyc (M ++ C) v w := by
  have h := (List.getElem?_eq_some_iff.1 hv).1
  refine cyc_step (i := M.length - 1) (by rw [List.getElem?_append_left h]; exact hv) ?_
  rw [List.getElem?_append_right (by omega), show M.length - 1 + 1 - M.length = 0 by omega]; exact hw

theorem cyc_wrap (hv : C[C.length - 1]? = some v) (hw : (M ++ C)[0]? = some w) : Cyc (M ++ C) v w := by
  have h := (List.getElem?_eq_some_iff.1 hv).1
  refine ⟨M.length + (C.length - 1), by rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]; exact hv, ?_⟩
  rw [show M.length + (C.length - 1) + 1 = (M ++ C).length by rw [List.length_append]; omega, Nat.mod_self]; exact hw

theorem cyc_cases (hC : C ≠ []) (h : Cyc (M ++ C) v w) : (∃ i, M[i]? = some v ∧ M[i+1]? = some w) ∨ (M[M.length - 1]? = some v ∧ C[0]? = some w) ∨
    (∃ i, C[i]? = some v ∧ C[i+1]? = some w) ∨ (C[C.length - 1]? = some v ∧ (M ++ C)[0]? = some w) := by
  have hC := List.length_pos_iff.2 hC
  obtain ⟨i, h1, h2⟩ := h
  have hi := (List.getElem?_eq_some_iff.1 h1).1
  rcases (Nat.succ_le_of_lt hi).eq_or_lt with h3 | h3
  · rw [show i + 1 = (M ++ C).length from h3, Nat.mod_self] at h2
    rw [List.length_append] at h3
    rw [List.getElem?_append_right (by omega), show i - M.length = C.length - 1 by omega] at h1
    exact .inr (.inr (.inr ⟨h1, h2⟩))
  · rw [Nat.mod_eq_of_lt h3] at h2
    by_cases h4 : i + 1 < M.length
    · rw [List.getElem?_append_left (by omega)] at h1 h2; exact .inl ⟨i, h1, h2⟩
    · rw [List.getElem?_append_right (by omega)] at h2
      by_cases h5 : i < M.length
      · rw [List.getElem?_append_left h5] at h1
        rw [show i + 1 - M.length = 0 by omega] at h2
        exact .inr (.inl ⟨by rwa [show M.length - 1 = i by omega], h2⟩)
      · rw [List.getElem?_append_right (by omega)] at h1
        exact .inr (.inr (.inl ⟨_, h1, by rwa [show i - M.length + 1 = i + 1 - M.length by omega]⟩))

theorem cyc_left' {i : ℕ} (hv : M[i]? = some v) (hw : M[i+1]? = some w) : Cyc (M ++ C) v w :=
  cyc_step (i := i) (by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 hv).1]; exact hv) (by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 hw).1]; exact hw)

theorem cyc_right' {i : ℕ} (hv : C[i]? = some v) (hw : C[i+1]? = some w) : Cyc (M ++ C) v w :=
  cyc_step (i := M.length + i) (by rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]; exact hv)
    (by rw [List.getElem?_append_right (by omega), show M.length + i + 1 - M.length = i + 1 by omega]; exact hw)

theorem at_some {l : List ℕ} {i : ℕ} (h : i < l.length) : ∃ v, l[i]? = some v := ⟨_, List.getElem?_eq_getElem h⟩
theorem at_lt {l : List ℕ} {i v : ℕ} (h : l[i]? = some v) : i < l.length := (List.getElem?_eq_some_iff.1 h).1
end lists

/-! ### Corners in one scene -/
section one
variable {S : Scene}

/-- In a rim the second one of two neighbours begins where the first one ends; this point depends only on the first one. -/
theorem org_next {D : EmbeddedDisk S.map} (hD : P659.Located D) {t u : Fl S} (h : Cyc D.boundary (label S t) (label S u)) :
    org S u = S.real.placement (sideOrigin S.map (tutteFlip S.map (.inr (triangleOf S.map t)))) := by
  obtain ⟨i, h, h'⟩ := h
  have hx' := P1118.located_exact hD
  have hi : i < D.filling.1 := by rw [← P656.boundary_length]; exact at_lt h
  obtain ⟨a, ha⟩ := P487.bd_exists D.filling.2 (by omega) i
  have hb := P487.bd_next D.filling.2 ha
  rw [← P160.boundary_mod] at hb
  rw [P656.boundary_length] at h'
  have e1 := Option.some.inj (h.symm.trans (P656.boundary_get_eq D hi ha))
  have e2 := Option.some.inj (h'.symm.trans (P656.boundary_get_eq D (Nat.mod_lt _ (by omega)) hb))
  have hv := hD.vertex.next a
  rw [hx'.1] at hv
  rw [← P656.sideNumber_injective e1, ← P656.sideNumber_injective e2] at hv
  exact congrArg S.real.placement hv

theorem near_two {D : EmbeddedDisk S.map} (hD : P659.Located D) {η : ℝ} (hf : S.Fine η) {t u : Fl S} (h : Cyc D.boundary (label S t) (label S u)) {x y} (hx : x ∈ S.tile t) (hy : y ∈ S.tile u) :
    dist x y ≤ 4 * η := by
  linarith [dist_triangle x (org S u) y, near_end hD hf h hx, near_org hf u hy, dist_comm y (org S u)]
end one

/-! ### Two scenes -/
section two
variable {S S' : Scene} {η : ℝ} {Z : Set ℂ} {N : ℕ} {E : ℕ}

/-- A place with a new label has a new label at the same position in the other scene. -/
theorem new_move (hF : S.Fit) (hE : Sweep S E) (hE' : Sweep S' E) (hR : ∀ a y p, Rim S a y p → Rim S' a y p) (K : Cut S E) (K' : Cut S' E) {a : Spot} {t : Fl S} {t' : Fl S'}
    (h : S.flag a = some t) (h' : S'.flag a = some t') {i : ℕ} (hi : K.N[i]? = some (label S t)) : ∃ j : ℕ, K'.N[j]? = some (label S' t') ∧ (j : ℤ) - K'.n = i - K.n := by
  obtain ⟨y, p, h1, h2⟩ := (K.made _ _).2 ⟨i, hi, rfl⟩
  have ha := made_place hF hE h1 h
  obtain ⟨t₁, h3, h4⟩ := hR a y p ⟨t, h, by rw [ha, rim_port hE]; exact h1⟩
  obtain rfl := Option.some.inj (h'.symm.trans h3)
  rw [ha, rim_port hE'] at h4
  obtain ⟨j, h5, h6⟩ := (K'.made _ _).1 ⟨y, p, h4, h2⟩
  exact ⟨j, h5, h6.symm⟩

/-- The slots of a sweep are at the same positions in both scenes. -/
theorem slot_move (hs : ∀ y n, (∃ v, Slot S E y n v) → ∃ v, Slot S' E y n v) (K : Cut S E) (K' : Cut S' E) {i : ℕ} (hi : i < K.U.length) : ∃ j : ℕ, j < K'.U.length ∧ (j : ℤ) - K'.u = i - K.u := by
  obtain ⟨v, hv⟩ := at_some hi
  obtain ⟨y, e, h1, h2⟩ := (K.used _ _).2 ⟨i, hv, rfl⟩
  obtain ⟨v', h3⟩ := hs y e ⟨v, h1⟩
  obtain ⟨j, h5, h6⟩ := (K'.used _ _).1 ⟨y, e, h3, h2⟩
  exact ⟨j, at_lt h5, h6.symm⟩

variable {P : ST1.Sphere}

/-- **The slot beside an old label.** It is filled by the place b, near P, and at the same slot in S' if E is filled alike there. -/
theorem slot_near (hη : 0 ≤ η) (H : Pair S S' η Z N) (hZ : Room Z P (20 * η)) (K : Cut S E) (K' : Cut S' E) {i l : ℕ} (hi : K.U[i]? = some l)
    (hn : ∀ q : Fl S, label S q = l → ∀ x ∈ S.tile q, dist x P ≤ 2 * η) :
    BadAt S S' η P E ∨ ∃ (b : Spot) (q : Fl S) (q' : Fl S') (j : ℕ), S.flag b = some q ∧ S'.flag b = some q' ∧ label S q = l ∧ K'.U[j]? = some (label S' q') ∧ (j : ℤ) - K'.u = i - K.u := by
  have T := H.twins
  obtain ⟨y, e, h1, h2⟩ := (K.used _ _).2 ⟨i, hi, rfl⟩
  obtain ⟨q, rfl⟩ := T.facts.slotBase _ _ _ _ h1
  obtain ⟨x, hx⟩ := tile_nonempty S q
  obtain ⟨b, -, -, hb, -⟩ := T.cover.openSlot Z T.covers E y e q h1 (H.live _ _ _ _ h1) ⟨x, hx, hZ x (by linarith [hn q rfl x hx])⟩
  obtain ⟨q', hb', -⟩ := T.shape b hb
  by_cases hs : Same S S' E y e
  · obtain ⟨j, h3, h4⟩ := (K'.used _ _).1 ⟨y, e, (hs b q q' hb hb').1 h1, h2⟩
    exact .inr ⟨b, q, q', j, hb, hb', rfl, h3, h4.symm⟩
  · exact .inl ⟨y, e, b, .inl ⟨q, hb, h1⟩, fun x hx => by rw [spot_eq hb] at hx; linarith [hn q rfl x hx], hs⟩

/-- **A new label beside a place near P is seen**, so it is new in S too, at the same position. -/
theorem seen_back (hη : 0 ≤ η) (H : Pair S S' η Z N) (hZ : Room Z P (20 * η)) (hE : Sweep S E) (hE' : Sweep S' E) (K : Cut S E) (K' : Cut S' E) {t' : Fl S'} (ht : ∀ x ∈ S'.tile t', dist x P ≤ 4 * η)
    {j w : ℕ} (hj : K'.N[j]? = some w) (hc : Cyc (K'.N ++ K'.C) (label S' t') w ∨ Cyc (K'.N ++ K'.C) w (label S' t')) : ∃ i : ℕ, i < K.N.length ∧ (i : ℤ) - K.n = j - K'.n := by
  have T := H.twins
  obtain ⟨D, hD, e⟩ := K'.disk
  rw [← K'.wrim, ← K'.wrim, e] at hc
  obtain ⟨s, rfl⟩ : ∃ s : Fl S', label S' s = w := rim_base (P1118.located_exact hD) (hc.elim Cyc.mem' Cyc.mem)
  obtain ⟨x, hx⟩ := tile_nonempty S' s
  obtain ⟨x', hx'⟩ := tile_nonempty S' t'
  have h1 : dist x x' ≤ 4 * η := by
    rcases hc with hc | hc
    · rw [dist_comm]; exact near_two hD T.drawn.fine hc hx' hx
    · exact near_two hD T.drawn.fine hc hx hx'
  obtain ⟨b, hb'⟩ := T.cover'.seen Z T.drawn.covers s ⟨x, hx, hZ x (by linarith [dist_triangle x x' P, ht x' hx'])⟩
  obtain ⟨s₀, hb⟩ := Option.isSome_iff_exists.1 ((T.isSome b).trans (by rw [hb']; rfl))
  obtain ⟨i, h2, h3⟩ := new_move H.fits.2 hE' hE (fun a y p => (T.drawn.rim a y p).1) K' K hb' hb hj
  exact ⟨i, at_lt h2, h3⟩

/-- **The door of a sweep**, for a pair in the order of the rim. -/
theorem door (hη : 0 ≤ η) (H : Pair S S' η Z N) (hZ : Room Z P (20 * η)) (hE : Sweep S E) (hE' : Sweep S' E) (K : Cut S E) (K' : Cut S' E) (hK : Corners S S' η P E) {a a' : Spot} {t u : Fl S} {t' u' : Fl S'}
    (W : Two S S' a a' t u t' u') (hP : org S u = P) (h : Cyc (K.N ++ K.C) (label S t) (label S u)) (hnew : ¬ Cyc (K.U ++ K.C) (label S t) (label S u)) :
    Cyc (K'.N ++ K'.C) (label S' t') (label S' u') ∨ BadAt S S' η P E ∨ Worse S S' η P E := by
  have T := H.twins
  obtain ⟨D, hD, e⟩ := K.disk
  have h0 : Cyc D.boundary (label S t) (label S u) := by rw [← e, K.wrim]; exact h
  have hend := org_next hD h0
  rw [hP] at hend
  -- the two places are near P in both scenes
  have far : ∀ {a : Spot} {t : Fl S} {t' : Fl S'}, S.flag a = some t → S'.flag a = some t' → (∀ x ∈ S.tile t, dist x P ≤ 2 * η) → ∀ x ∈ S'.tile t', dist x P ≤ 4 * η := fun {a t t'} h1 h2 hn x' hx' => by
    obtain ⟨x, hx⟩ := tile_nonempty S t
    have := T.drawn.close a t t' h1 h2 (.inl ⟨x, hx, hZ x (by linarith [hn x hx])⟩) x hx x' hx'
    linarith [dist_triangle x' x P, hn x hx, dist_comm x x']
  have nt := far W.one W.one' fun x hx => hP ▸ near_end hD T.fine h0 hx
  have nu := far W.two W.two' fun x hx => hP ▸ near_org T.fine u hx
  have lU := List.length_pos_iff.2 K.hU
  have lU' := List.length_pos_iff.2 K'.hU
  have lC' := List.length_pos_iff.2 K'.hC
  obtain ⟨c₀, hc₀⟩ := at_some lC'
  obtain ⟨c₁, hc₁⟩ := at_some (show K'.C.length - 1 < K'.C.length by omega)
  -- an old label behind the last slot
  have next : K.C[0]? = some (label S u) → K'.C[0]? = some (label S' u') ∨ BadAt S S' η P E ∨ Worse S S' η P E := fun hu => by
    obtain ⟨l, hl⟩ := at_some (show K.U.length - 1 < K.U.length by omega)
    have h1 := (K.zrim _ _).2 (cyc_join hl hu)
    obtain ⟨D₀, hD₀, e₀⟩ := front_located H.fits.1 h1.mem
    rcases slot_near hη H hZ K K' hl fun q hq x hx => hP ▸ near_end hD₀ T.fine (by rw [hq, ← e₀]; exact h1) hx with h2 | ⟨b, q, q', j, hb, hb', rfl, hj, hj'⟩
    · exact .inr (.inl h2)
    have hlast : j = K'.U.length - 1 := by
      by_contra hne
      obtain ⟨i, h3, h4⟩ := slot_move (fun y n => ((T.rigid E).slots y n).2) K' K (i := j + 1) (by have := at_lt hj; omega)
      omega
    rw [hlast] at hj
    have h3 := cyc_join hj hc₀
    rcases hK true b a' q u q' u' ⟨hb, W.two, hb', W.two'⟩ hP h1 ((K'.zrim _ _).2 h3).mem with h4 | h4
    · rw [cyc_right K'.znd h3 ((K'.zrim _ _).1 h4)] at hc₀; exact .inl hc₀
    · exact .inr (.inr h4)
  -- an old label before the first slot
  have prev : K.C[K.C.length - 1]? = some (label S t) → K'.C[K'.C.length - 1]? = some (label S' t') ∨ BadAt S S' η P E ∨ Worse S S' η P E := fun ht => by
    obtain ⟨l, hl⟩ := at_some lU
    have h1 := (K.zrim _ _).2 (cyc_wrap (M := K.U) ht (by rw [List.getElem?_append_left lU]; exact hl))
    obtain ⟨D₀, hD₀, e₀⟩ := front_located H.fits.1 h1.mem
    have ho : ∀ q : Fl S, label S q = l → org S q = P := fun q hq => by
      rw [hend]; exact org_next hD₀ (by rw [hq, ← e₀]; exact h1)
    rcases slot_near hη H hZ K K' hl fun q hq x hx => ho q hq ▸ near_org T.fine q hx with h2 | ⟨b, q, q', j, hb, hb', rfl, hj, hj'⟩
    · exact .inr (.inl h2)
    have hfirst : j = 0 := by
      by_contra hne
      obtain ⟨i, h3, h4⟩ := slot_move (fun y n => ((T.rigid E).slots y n).2) K' K (i := j - 1) (by have := at_lt hj; omega)
      omega
    rw [hfirst] at hj
    have h3 := cyc_wrap (M := K'.U) hc₁ (by rw [List.getElem?_append_left lU']; exact hj)
    rcases hK false b a q t q' t' ⟨hb, W.one, hb', W.one'⟩ (ho q rfl) h1 ((K'.zrim _ _).2 h3).mem' with h4 | h4
    · rw [cyc_left K'.znd h3 ((K'.zrim _ _).1 h4)] at hc₁; exact .inl hc₁
    · exact .inr (.inr h4)
  have move {a : Spot} {t : Fl S} {t' : Fl S'} := new_move (a := a) (t := t) (t' := t') H.fits.1 hE hE' (fun a y p => (T.drawn.rim a y p).2) K K'
  rcases cyc_cases K.hC h with ⟨i, h1, h2⟩ | ⟨h1, h2⟩ | ⟨i, h1, h2⟩ | ⟨h1, h2⟩
  · -- two new labels
    obtain ⟨j, h3, h4⟩ := move W.one W.one' h1
    obtain ⟨j', h5, h6⟩ := move W.two W.two' h2
    obtain rfl : j' = j + 1 := by push_cast at h6; omega
    exact .inl (cyc_left' h3 h5)
  · -- the last new label and an old one
    refine (next h2).imp_left fun h3 => ?_
    obtain ⟨j, h4, h5⟩ := move W.one W.one' h1
    have hlast : j = K'.N.length - 1 := by
      by_contra hne
      have hj := at_lt h4
      obtain ⟨w, hw⟩ := at_some (show j + 1 < K'.N.length by omega)
      obtain ⟨i, h6, h7⟩ := seen_back hη H hZ hE hE' K K' nt hw (.inl (cyc_left' h4 hw))
      have := at_lt h1
      omega
    exact cyc_join (hlast ▸ h4) h3
  · exact absurd (cyc_right' h1 h2) hnew
  · by_cases hN : K.N = []
    · -- two old labels
      rw [hN, List.nil_append] at h2
      rcases prev h1 with h3 | h3
      swap; · exact .inr h3
      refine (next h2).imp_left fun h4 => ?_
      have hN' : K'.N = [] := by
        by_contra hne
        have hl := List.length_pos_iff.2 hne
        obtain ⟨w, hw⟩ := at_some hl
        obtain ⟨i, h6, -⟩ := seen_back hη H hZ hE hE' K K' nt hw (.inl (cyc_wrap h3 (by rw [List.getElem?_append_left hl]; exact hw)))
        rw [hN] at h6; simp at h6
      exact cyc_wrap h3 (by rw [hN', List.nil_append]; exact h4)
    · -- an old label and the first new one
      rw [List.getElem?_append_left (List.length_pos_iff.2 hN)] at h2
      refine (prev h1).imp_left fun h3 => ?_
      obtain ⟨j, h4, h5⟩ := move W.two W.two' h2
      have hj := at_lt h4
      have hfirst : j = 0 := by
        by_contra hne
        obtain ⟨w, hw⟩ := at_some (show j - 1 < K'.N.length by omega)
        obtain ⟨i, h6, h7⟩ := seen_back hη H hZ hE hE' K K' nu hw (.inr (cyc_left' hw (by rwa [show j - 1 + 1 = j by omega])))
        omega
      rw [hfirst] at h4
      exact cyc_wrap h3 (by rw [List.getElem?_append_left (by omega)]; exact h4)
end two

/-- **The door of a sweep.** -/
theorem Gap4_of : CriticalFK.P2246.Gap4 := by
  intro B S S' η Z N hη H C C' P E c hZ hE hd hK d a a' t u t' u' W hP hn hnew hh
  have hc : ¬ Central S E := by
    rintro ⟨_, _, h1⟩; obtain ⟨_, _, _, h2⟩ := hE; rw [h1] at h2; simp at h2
  obtain rfl : c = false := by
    obtain ⟨_, _, _, h2⟩ := hE
    rcases hd with ⟨-, h⟩ | ⟨_, _, h⟩ | (⟨_, _, h⟩ | ⟨_, _, _, _, h⟩) | h
    · exact h
    · rw [h] at h2; simp at h2
    · rw [h] at h2; simp at h2
    · rw [h] at h2; simp at h2
    · exact absurd h hc
  have hE' := sweep_iff H.data hE
  obtain ⟨K⟩ := cut_of H.fits.1 hE
  obtain ⟨K'⟩ := cut_of H.fits.2 hE'
  have hnew := hnew hc
  have hK := hK hc
  cases d with
  | true => exact (door hη H hZ hE hE' K K' hK W hP ((K.wrim _ _).1 hn) fun h => hnew ((K.zrim _ _).2 h)).imp_left (K'.wrim _ _).2
  | false => exact (door hη H hZ hE hE' K K' hK ⟨W.two, W.one, W.two', W.one'⟩ hP ((K.wrim _ _).1 hn) fun h => hnew ((K.zrim _ _).2 h)).imp_left (K'.wrim _ _).2
end CriticalFK.P2279
#print axioms CriticalFK.P2279.Gap4_of
