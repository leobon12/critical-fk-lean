import CriticalFK.P1884Start

/-! P1884: a rim which consists of the inner sides of slices (`Sl`, `rim_of_sl`). The slices lie in the same order in both realizations; a rim may be read backward
from its place 0. Then the localization: which source ports show a slot of such a rim. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1884
open I01 S08 P1649 P872 P873 P1514 P1801
open P866 hiding sideLen sourceAt
open P965 (allEnds endOf sideLen)
open P1800 (labels labels_mem port_mem)
open P865 (firstAt firstAt_eq request_eq adm_of isRing ring_jump)

variable {c : FiniteChartCode} {A B : Smp c} {v v' w w' e e' δ k : ℕ} {n a : S12.Address} {i j : ℕ} {r r' : MosaicRequest} {s : BoundaryPort} {x : PalmSample}

/-- The rim of `a` in both realizations is made of the ports `M`, each a piece between `o` and `h`. -/
structure Sl (A B : Smp c) (a : S12.Address) (rev : Bool) (M : BoundaryPort → Prop) (o h o' h' : BoundaryPort → ℕ) : Prop where
  loc : ∀ s ∈ prts c, s.2.1 = true → ∀ v ∈ A.L s, v ∈ rim A.x a → M s
  loc' : ∀ s ∈ prts c, s.2.1 = true → ∀ v ∈ B.L s, v ∈ rim B.x a → M s
  read : ∀ s, s.2.1 = true → M s → ∀ v δ, (v, δ) ∈ A.I s → Spot (rim A.x a) rev (o s) (h s) v δ
  read' : ∀ s, s.2.1 = true → M s → ∀ v δ, (v, δ) ∈ B.I s → Spot (rim B.x a) rev (o' s) (h' s) v δ
  sep : ∀ s t, s.2.1 = true → t.2.1 = true → M s → M t → s ≠ t → h s ≤ o t ∧ h' s ≤ o' t ∨ h t ≤ o s ∧ h' t ≤ o' s

variable {rev : Bool} {M : BoundaryPort → Prop} {o h o' h' : BoundaryPort → ℕ}

theorem Sl.symm (H : Sl A B a rev M o h o' h') : Sl B A a rev M o' h' o h :=
  ⟨H.loc', H.loc, H.read', H.read, fun s t h1 h2 h3 h4 h5 => (H.sep s t h1 h2 h3 h4 h5).imp And.symm And.symm⟩

theorem spot_pos {o h : ℕ} (H : Spot (rim x a) rev o h v δ) :
    rimPos x a v = ((if rev then ((rim x a).length - (o + δ)) % (rim x a).length else o + δ : ℕ) : ℤ) := by
  obtain ⟨d, hd, -⟩ := P1804.caller_of_rim H.mem
  refine P1804.rimPos_eq ⟨d, hd, ?_⟩
  rw [← P1804.rim_eq hd]; exact H.2.2

/-- The order of the reading. -/
theorem Sl.key (H : Sl A B a rev M o h o' h') {s t : BoundaryPort} {δ δ' ε ε' : ℕ} (hs : s ∈ prts c) (ho : s.2.1 = true) (ht : t.2.1 = true) (Ms : M s) (Mt : M t)
    (he : End A e) (te : Tw A B e e') (hN : Near c s A.x A.P A.m δ B.x B.P B.m δ')
    (h1 : (v, δ) ∈ A.I s) (h2 : (v', δ') ∈ B.I s) (h3 : (e, ε) ∈ A.I t) (h4 : (e', ε') ∈ B.I t) :
    (o t + ε < o s + δ ↔ o' t + ε' < o' s + δ') ∧ (o s + δ < o t + ε ↔ o' s + δ' < o' t + ε') := by
  by_cases hst : s = t
  · subst hst
    have := near_lt hs he h3 h4 te hN
    omega
  · have a1 := (H.read s ho Ms _ _ h1).1
    have a2 := (H.read' s ho Ms _ _ h2).1
    have a3 := (H.read t ht Mt _ _ h3).1
    have a4 := (H.read' t ht Mt _ _ h4).1
    have := H.sep s t ho ht Ms Mt hst
    omega

/-- The slot at the place 0 passes over. -/
theorem Sl.zero (H : Sl A B a rev M o h o' h') (hC : Cover c) (hK : Known c a) {δ δ' : ℕ} (hs : s ∈ prts c) (ho : s.2.1 = true) (Ms : M s)
    (hN : Near c s A.x A.P A.m δ B.x B.P B.m δ') (h1 : (v, δ) ∈ A.I s) (h2 : (v', δ') ∈ B.I s) (h0 : o s + δ = 0) : o' s + δ' = 0 := by
  by_contra hne
  have b1 := H.read' s ho Ms _ _ h2
  have hl : 0 < (rim B.x a).length := by have := b1.1; have := b1.2.1; omega
  obtain ⟨t, ht, hto, hw⟩ := hC.rims _ _ _ B.hx a hK _ (List.getElem_mem hl)
  have Mt := H.loc' t ht hto _ hw (List.getElem_mem hl)
  obtain ⟨ε, hε⟩ := unlab hw
  have b2 := H.read' t hto Mt _ _ hε
  have b3 := spot_pos b2
  have b4 : rimPos B.x a ((rim B.x a)[0]) = 0 := by
    obtain ⟨d, hd, -⟩ := P1804.caller_of_rim b2.mem
    exact P1804.rimPos_eq (p := 0) ⟨d, hd, by rw [← P1804.rim_eq hd]; exact List.getElem?_eq_getElem hl⟩
  rw [b4] at b3
  have b5 : o' t + ε = 0 := by
    have b3 : 0 = (if rev = true then ((rim B.x a).length - (o' t + ε)) % (rim B.x a).length else o' t + ε) := by exact_mod_cast b3
    have := b2.1; have := b2.2.1
    split_ifs at b3
    · by_contra h
      rw [Nat.mod_eq_of_lt (by omega)] at b3; omega
    · exact b3.symm
  obtain ⟨t1, t2, t3⟩ := t
  obtain rfl : t2 = true := hto
  obtain rfl : ε = 0 := by omega
  have hE : End B ((rim B.x a)[0]) := ⟨_, ht, _, first_end hε⟩
  obtain ⟨u, tu⟩ := ex_tw A hE ⟨_, ht, rfl, hw⟩
  have hu := twin_end B.once A.once tu (first_end hε)
  obtain ⟨ε1, hu⟩ := unlab (ends_mem ht hu).2
  have := (H.symm.key hs ho rfl Ms Mt hE tu hN.symm h2 h1 hε hu).1.1 (by omega)
  omega

/-- **A rim made of slices.** -/
theorem rim_of_sl (H : Sl A B a rev M o h o' h') (hC : Cover c) (hK : Known c a) : RimS A B a := by
  intro v v' tv hv
  obtain ⟨s, hs, ho, δ, δ', d1, d2, hN⟩ := id tv
  have Ms := H.loc s hs ho v (lab d1) hv
  have p1 := H.read s ho Ms _ _ d1
  have p2 := H.read' s ho Ms _ _ d2
  refine ⟨p2.mem, fun e e' he te hr hlt => ?_⟩
  obtain ⟨t, ht, hto, ε, ε', f1, f2, hN'⟩ := id te
  have Mt := H.loc t ht hto e (lab f1) hr
  have q1 := H.read t hto Mt _ _ f1
  have q2 := H.read' t hto Mt _ _ f2
  rw [spot_pos p1, spot_pos q1] at hlt
  rw [spot_pos p2, spot_pos q2]
  have k := H.key hs ho hto Ms Mt he te hN d1 d2 f1 f2
  have z1 := H.zero hC hK hs ho Ms hN d1 d2
  have z2 := H.symm.zero hC hK hs ho Ms hN.symm d2 d1
  have z3 := H.zero hC hK ht hto Mt hN' f1 f2
  have z4 := H.symm.zero hC hK ht hto Mt hN'.symm f2 f1
  have hlt := Int.ofNat_lt.1 hlt
  refine Int.ofNat_lt.2 ?_
  have g1 := p1.1; have g2 := p1.2.1; have g3 := p2.1; have g4 := p2.2.1
  have g5 := q1.1; have g6 := q1.2.1; have g7 := q2.1; have g8 := q2.2.1
  have md : ∀ {R r : ℕ}, r < R → (R - r) % R = if r = 0 then 0 else R - r := fun {R r} h => by
    split_ifs with h0
    · subst h0; simp
    · exact Nat.mod_eq_of_lt (by omega)
  cases rev
  · simp only [Bool.false_eq_true, ite_false] at hlt ⊢; omega
  · simp only [ite_true] at hlt ⊢
    rw [md (by omega), md (by omega)] at hlt
    rw [md (by omega), md (by omega)]
    split_ifs at hlt ⊢ <;> omega

/-! ### Which ports show a slot -/

/-- A slot inside the unexplored disk of `n`, not on its boundary, is on no rim at or above `n`, and on no root. -/
theorem off_dart (H : Alive x n) {T : ℕ} {z} (hz : mosaicState x n T = some z) {d} (hd : d ∈ range z.disk.dart) (h2 : I01.sideNumber d = v) (hn : v ∉ z.disk.boundary) :
    (∀ a, a <+: n → v ∉ rim x a) ∧ v ∉ rim x [] ∧ v ∉ rim x [0] := by
  obtain ⟨c', hc'⟩ := H.1
  have hr := P1804.roots_disjoint hc'
  have hst := st_sub hc' _ ⟨z, hz, hd⟩
  have h1 : ∀ a, a <+: n → v ∉ rim x a := by
    intro a ha hr'
    by_cases h0 : a = []
    · subst h0
      rcases P865.under_root n with h | h
      · exact P1804.not_above hz hd h2 hn hr' h hc'
      · exact Set.disjoint_left.1 hr (P1804.dart_of_rim hr' h2) ((P865.under_some h hc').choose_spec.2 hst)
    · exact P1804.not_above hz hd h2 hn hr' (P1804.under_of_prefix ha h0) hc'
  refine ⟨h1, h1 _ List.nil_prefix, fun h' => ?_⟩
  rcases P865.under_root n with h | h
  · exact Set.disjoint_left.1 hr ((P865.under_some h hc').choose_spec.2 hst) (P1804.dart_of_rim h' h2)
  · exact h1 _ (P1804.prefix_of_under h) h'

theorem inner_off {l : ℕ} {z e} (hz : mosaicState x n l = some z) (he : (mosaicTrace x n)[l]? = some e) (hv : v ∈ e.child.boundary) (hn : v ∉ z.disk.boundary) :
    (∀ a, a <+: n → v ∉ rim x a) ∧ v ∉ rim x [] ∧ v ∉ rim x [0] := by
  have H := P1793.alive_step he
  obtain ⟨c', hc'⟩ := H.1
  obtain ⟨d, h1, h2⟩ := P1647.slot_of hv
  obtain ⟨z', e', k1, k2, k3, -⟩ := child_at hc' he h1
  cases hz.symm.trans k1
  exact off_dart H hz k3 h2 hn

/-- An inner slot of a ring of `n` does not come to the inside of another ring. -/
theorem inner_half {n' : S12.Address} {l l' u : ℕ} {z z' e e'} (hz : mosaicState x n l = some z) (he : (mosaicTrace x n)[l]? = some e) (hv : v ∈ e.child.boundary)
    (hz' : mosaicState x n' l' = some z') (he' : (mosaicTrace x n')[l']? = some e') (hv' : v ∈ e'.child.boundary) (hn' : v ∉ z'.disk.boundary)
    (hu : P865.Under (child n u) n') : False := by
  obtain ⟨c1, hc1⟩ := (P1793.alive_step he).1
  obtain ⟨c2, hc2⟩ := (P1793.alive_step he').1
  obtain ⟨d, h1, h2⟩ := P1647.slot_of hv
  obtain ⟨d', h3, h4⟩ := P1647.slot_of hv'
  obtain rfl := P656.sideNumber_injective (h2.trans h4.symm)
  obtain ⟨d', hd', hsub⟩ := P865.under_some hu hc2
  obtain ⟨e2, c3, hc3, he2, hdisk, h5, h6, -⟩ := birth_data hd'
  have hl : birthStep x n u = l := by
    by_contra hne
    exact Set.disjoint_left.1 (at_disj hc1 hne) (h6 (h5 ▸ hsub (st_sub hc2 _ (at_sub _ (child_at hc2 he' h3))))) (child_at hc1 he h1)
  rw [hl, he] at he2
  cases he2
  exact (inner_off hz' he' hv' hn').1 _ (P1804.prefix_of_under hu) (by rw [P1804.rim_eq hd', hdisk]; exact hv)

theorem inner_only {P : ℝ} {m : MosaicMarks} {q : MosaicRequests} (A : P865.Adm x P q m) {n' : S12.Address} (hn : P865.Occurs q n) (hn' : P865.Occurs q n') {l l' : ℕ} {z z' e e'}
    (hz : mosaicState x n l = some z) (he : (mosaicTrace x n)[l]? = some e) (hv : v ∈ e.child.boundary) (ho : v ∉ z.disk.boundary)
    (hz' : mosaicState x n' l' = some z') (he' : (mosaicTrace x n')[l']? = some e') (hv' : v ∈ e'.child.boundary) (ho' : v ∉ z'.disk.boundary) : n' = n ∧ l' = l := by
  obtain ⟨c1, hc1⟩ := (P1793.alive_step he).1
  obtain ⟨c2, hc2⟩ := (P1793.alive_step he').1
  obtain ⟨d, h1, h2⟩ := P1647.slot_of hv
  obtain ⟨d', h3, h4⟩ := P1647.slot_of hv'
  obtain rfl := P656.sideNumber_injective (h2.trans h4.symm)
  have a1 := child_at hc1 he h1
  have a2 := child_at hc2 he' h3
  have same : n = n' → n' = n ∧ l' = l := by
    rintro rfl
    refine ⟨rfl, ?_⟩
    by_contra hne
    exact Set.disjoint_left.1 (at_disj hc1 hne) a2 a1
  rcases P865.nest A.unique hn hn' hc1 hc2 with h | h | h
  · rcases under_strict h with h | ⟨u, h⟩
    · exact same h
    · exact (inner_half hz he hv hz' he' hv' ho' h).elim
  · rcases under_strict h with h | ⟨u, h⟩
    · exact same h.symm
    · exact (inner_half hz' he' hv' hz he hv ho h).elim
  · exact (Set.disjoint_left.1 h (st_sub hc1 _ (at_sub _ a1)) (st_sub hc2 _ (at_sub _ a2))).elim

end CriticalFK.P1884
