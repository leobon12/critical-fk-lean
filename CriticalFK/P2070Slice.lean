import CriticalFK.P2070Step

/-! P2070: a rim made of slices in both codes (`Sl2`, `rim_of_sl2`), and the rims of the two roots (`rim_blue2`, `rim_red2`). After P1884Slice, P1884Rims. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2070
open I01 S08 P1649 P872 P873 P1514
open P866 hiding sideLen sourceAt
open P1801 (prts Work IsEnd Cover port_shape first_end ends_mem)
open P1884 (Smp End Spot spot_pos lab unlab Mc root_loc central_slot Smp.st Smp.sp)
open P965 (endOf sideLen innerBefore)
open P1804 (st sp st_eq sp_eq)
open P865 (firstAt firstAt_eq request_eq isRing ring_jump)

variable {c c' : FiniteChartCode} {A : Smp c} {B : Smp c'} {v v' w w' e e' δ k : ℕ} {n n' a a' : S12.Address} {i j : ℕ} {r r' : MosaicRequest} {s : BoundaryPort}

/-- The rims of a and a' are made of the ports `M`, each a piece between `o` and `h`. -/
structure Sl2 (A : Smp c) (B : Smp c') (a a' : S12.Address) (rev : Bool) (M : BoundaryPort → Prop) (o h o' h' : BoundaryPort → ℕ) : Prop where
  loc : ∀ s ∈ prts c, s.2.1 = true → ∀ v ∈ A.L s, v ∈ rim A.x a → M s
  loc' : ∀ s ∈ prts c', s.2.1 = true → ∀ v ∈ B.L s, v ∈ rim B.x a' → M s
  read : ∀ s, s.2.1 = true → M s → ∀ v δ, (v, δ) ∈ A.I s → Spot (rim A.x a) rev (o s) (h s) v δ
  read' : ∀ s, s.2.1 = true → M s → ∀ v δ, (v, δ) ∈ B.I s → Spot (rim B.x a') rev (o' s) (h' s) v δ
  sep : ∀ s t, s.2.1 = true → t.2.1 = true → M s → M t → s ≠ t → h s ≤ o t ∧ h' s ≤ o' t ∨ h t ≤ o s ∧ h' t ≤ o' s

variable {rev : Bool} {M : BoundaryPort → Prop} {o h o' h' : BoundaryPort → ℕ}

theorem Sl2.symm (H : Sl2 A B a a' rev M o h o' h') : Sl2 B A a' a rev M o' h' o h :=
  ⟨H.loc', H.loc, H.read', H.read, fun s t h1 h2 h3 h4 h5 => (H.sep s t h1 h2 h3 h4 h5).imp And.symm And.symm⟩

/-- The order of the reading. -/
theorem Sl2.key (K : Kin c c') (H : Sl2 A B a a' rev M o h o' h') {s t : BoundaryPort} {δ δ' ε ε' : ℕ} (hs : s ∈ prts c) (ho : s.2.1 = true) (ht : t.2.1 = true) (Ms : M s) (Mt : M t)
    (he : End A e) (te : Tw2 A B e e') (hN : Near2 c A.x A.P A.m c' B.x B.P B.m s δ δ')
    (h1 : (v, δ) ∈ A.I s) (h2 : (v', δ') ∈ B.I s) (h3 : (e, ε) ∈ A.I t) (h4 : (e', ε') ∈ B.I t) :
    (o t + ε < o s + δ ↔ o' t + ε' < o' s + δ') ∧ (o s + δ < o t + ε ↔ o' s + δ' < o' t + ε') := by
  by_cases hst : s = t
  · subst hst
    have := near_lt2 K hs he h3 h4 te hN
    omega
  · have a1 := (H.read s ho Ms _ _ h1).1
    have a2 := (H.read' s ho Ms _ _ h2).1
    have a3 := (H.read t ht Mt _ _ h3).1
    have a4 := (H.read' t ht Mt _ _ h4).1
    have := H.sep s t ho ht Ms Mt hst
    omega

/-- The slot at the place 0 passes over. -/
theorem Sl2.zero (K : Kin c c') (H : Sl2 A B a a' rev M o h o' h') (hC : Cover c') (hK : Known c' a') {δ δ' : ℕ} (hs : s ∈ prts c) (ho : s.2.1 = true) (Ms : M s)
    (hN : Near2 c A.x A.P A.m c' B.x B.P B.m s δ δ') (h1 : (v, δ) ∈ A.I s) (h2 : (v', δ') ∈ B.I s) (h0 : o s + δ = 0) : o' s + δ' = 0 := by
  by_contra hne
  have b1 := H.read' s ho Ms _ _ h2
  have hl : 0 < (rim B.x a').length := by have := b1.1; have := b1.2.1; omega
  obtain ⟨t, ht, hto, hw⟩ := hC.rims _ _ _ B.hx a' hK _ (List.getElem_mem hl)
  have Mt := H.loc' t ht hto _ hw (List.getElem_mem hl)
  obtain ⟨ε, hε⟩ := unlab hw
  have b2 := H.read' t hto Mt _ _ hε
  have b3 := spot_pos b2
  have b4 : rimPos B.x a' ((rim B.x a')[0]) = 0 := by
    obtain ⟨d, hd, -⟩ := P1804.caller_of_rim b2.mem
    exact P1804.rimPos_eq (p := 0) ⟨d, hd, by rw [← P1804.rim_eq hd]; exact List.getElem?_eq_getElem hl⟩
  rw [b4] at b3
  have b5 : o' t + ε = 0 := by
    have b3 : 0 = (if rev = true then ((rim B.x a').length - (o' t + ε)) % (rim B.x a').length else o' t + ε) := by exact_mod_cast b3
    have := b2.1; have := b2.2.1
    split_ifs at b3
    · by_contra h
      rw [Nat.mod_eq_of_lt (by omega)] at b3; omega
    · exact b3.symm
  obtain ⟨t1, t2, t3⟩ := t
  obtain rfl : t2 = true := hto
  obtain rfl : ε = 0 := by omega
  have hE : End B ((rim B.x a')[0]) := ⟨_, ht, _, first_end hε⟩
  obtain ⟨u, tu⟩ := ex_tw2 K.symm A hE ⟨_, ht, rfl, hw⟩
  have hu := twin_end2 K.symm B.hx A.hx tu (first_end hε)
  obtain ⟨ε1, hu⟩ := unlab (ends_mem (K_mem K.symm ht) hu).2
  have := (H.symm.key K.symm (K_mem K hs) ho rfl Ms Mt hE tu hN.symm h2 h1 hε hu).1.1 (by omega)
  omega

/-- **A rim made of slices.** -/
theorem rim_of_sl2 (K : Kin c c') (H : Sl2 A B a a' rev M o h o' h') (hC : Cover c) (hC' : Cover c') (hK : Known c a) (hK' : Known c' a') : Rm2 A B a a' := by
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
  have k := H.key K hs ho hto Ms Mt he te hN d1 d2 f1 f2
  have z1 := H.zero K hC' hK' hs ho Ms hN d1 d2
  have z2 := H.symm.zero K.symm hC hK (K_mem K hs) ho Ms hN.symm d2 d1
  have z3 := H.zero K hC' hK' ht hto Mt hN' f1 f2
  have z4 := H.symm.zero K.symm hC hK (K_mem K ht) hto Mt hN'.symm f2 f1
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

/-! ### Roots -/

theorem mc_two (K : Kin c c') (h : Mc c k s) : Mc c' k s := by
  obtain ⟨⟨t, u, hj⟩, h2⟩ := h
  obtain ⟨r', k1, k2, -⟩ := form_get K.form hj
  cases r' <;> first | exact k2.elim | exact ⟨⟨_, _, k1⟩, h2⟩

/-- Two slices of the central ring lie apart. -/
theorem central_apart (hN : P1629.Normal c) (A : Smp c) {t u t' u'} (hj : (P865.reqs c)[j]? = some (.central t u)) (hj' : (P865.reqs c)[i]? = some (.central t' u')) (hne : j ≠ i) :
    (A.sp j ≤ A.st i ∨ A.sp i ≤ A.st j) ∧ A.st j < A.sp j ∧ A.st i < A.sp i := by
  have hs := A.adm.separate j _ i _ hj hj' hne
  unfold MosaicPiece.Separate at hs
  rw [request_eq, request_eq] at hs
  unfold Smp.st Smp.sp
  obtain ⟨pair, hp⟩ := P1801.cut_ex hN A.hx
  refine ⟨by rw [st_eq hj, st_eq hj', sp_eq hj, sp_eq hj']; exact hs, ?_, ?_⟩
  · rw [st_eq hj, sp_eq hj]; exact (P1648.central_read hj (A.valid hj) hp).1
  · rw [st_eq hj', sp_eq hj']; exact (P1648.central_read hj' (A.valid hj') hp).1

theorem root_sep2 (K : Kin c c') (A : Smp c) (B : Smp c') {s t : BoundaryPort} (hs : s.2.1 = true) (ht : t.2.1 = true) (Ms : Mc c k s) (Mt : Mc c k t) (hne : s ≠ t) :
    A.sp s.1 ≤ A.st t.1 ∧ B.sp s.1 ≤ B.st t.1 ∨ A.sp t.1 ≤ A.st s.1 ∧ B.sp t.1 ≤ B.st s.1 := by
  obtain ⟨⟨_, _, lj⟩, -⟩ := mc_two K Ms
  obtain ⟨⟨_, _, lj'⟩, -⟩ := mc_two K Mt
  obtain ⟨j, o, k1⟩ := s
  obtain ⟨j', o', k2⟩ := t
  obtain ⟨⟨t, u, hj⟩, h1⟩ := Ms
  obtain ⟨⟨t', u', hj'⟩, h2⟩ := Mt
  dsimp only at hs ht h1 h2 hj hj' lj lj' ⊢
  subst hs; subst ht; subst h1; subst h2
  have hjj : j ≠ j' := by rintro rfl; exact hne rfl
  have f0 : ∀ {i t u}, (P865.reqs c)[i]? = some (.central t u) → firstStep c A.x A.P A.m i = 0 := fun h => by rw [P1803.firstStep_eq h, firstAt_eq h]; rfl
  have a1 := ((walk_two K A B).ring j j' _ _ hj hj' rfl rfl rfl rfl (by rw [f0 hj, f0 hj'])).2
  simp only [← P1804.st_slice] at a1
  have a1 : A.st j ≤ A.st j' ↔ B.st j ≤ B.st j' := a1
  have := central_apart K.normal A hj hj' hjj; have := central_apart K.normal' B lj lj' hjj
  omega

theorem rim_blue2 (K : Kin c c') (hC : Cover c) (hC' : Cover c') (hK : Known c []) (hK' : Known c' []) (A : Smp c) (B : Smp c') : Rm2 A B [] [] := by
  refine rim_of_sl2 K (rev := false) (M := Mc c 0) (o := fun s => A.st s.1) (h := fun s => A.sp s.1) (o' := fun s => B.st s.1) (h' := fun s => B.sp s.1)
    ⟨fun s hs ho v hv => (root_loc K.normal A hs ho hv).1, fun s hs ho v hv h => mc_two K.symm ((root_loc K.normal' B hs ho hv).1 h), ?_, ?_, fun s t h1 h2 h3 h4 h5 => root_sep2 K A B h1 h2 h3 h4 h5⟩ hC hC' hK hK'
  · rintro ⟨j, o, k⟩ ho ⟨⟨t, u, hj⟩, hk⟩
    dsimp only at ho hk hj; subst ho; subst hk
    exact (central_slot A (P1801.cut_ex K.normal A.hx) hj).1
  · intro s ho Ms
    obtain ⟨⟨t, u, hj⟩, hk⟩ := mc_two K Ms
    obtain ⟨j, o, k⟩ := s
    dsimp only at ho hk hj; subst ho; subst hk
    exact (central_slot B (P1801.cut_ex K.normal' B.hx) hj).1

theorem rim_red2 (K : Kin c c') (hC : Cover c) (hC' : Cover c') (hK : Known c [0]) (hK' : Known c' [0]) (A : Smp c) (B : Smp c') : Rm2 A B [0] [0] := by
  refine rim_of_sl2 K (rev := true) (M := Mc c 1) (o := fun s => innerBefore (centralPanel A.x) (A.st s.1)) (h := fun s => innerBefore (centralPanel A.x) (A.sp s.1))
    (o' := fun s => innerBefore (centralPanel B.x) (B.st s.1)) (h' := fun s => innerBefore (centralPanel B.x) (B.sp s.1))
    ⟨fun s hs ho v hv => (root_loc K.normal A hs ho hv).2, fun s hs ho v hv h => mc_two K.symm ((root_loc K.normal' B hs ho hv).2 h), ?_, ?_, fun s t h1 h2 h3 h4 h5 =>
      (root_sep2 K A B h1 h2 h3 h4 h5).imp (fun h => ⟨P1648.inner_mono _ h.1, P1648.inner_mono _ h.2⟩) fun h => ⟨P1648.inner_mono _ h.1, P1648.inner_mono _ h.2⟩⟩ hC hC' hK hK'
  · rintro ⟨j, o, k⟩ ho ⟨⟨t, u, hj⟩, hk⟩
    dsimp only at ho hk hj; subst ho; subst hk
    exact (central_slot A (P1801.cut_ex K.normal A.hx) hj).2
  · intro s ho Ms
    obtain ⟨⟨t, u, hj⟩, hk⟩ := mc_two K Ms
    obtain ⟨j, o, k⟩ := s
    dsimp only at ho hk hj; subst ho; subst hk
    exact (central_slot B (P1801.cut_ex K.normal' B.hx) hj).2

end CriticalFK.P2070
#print axioms CriticalFK.P2070.rim_red2
