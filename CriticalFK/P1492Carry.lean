import CriticalFK.P1492Runs
import CriticalFK.P1492Sample

/-! P1492: one ordinary sample without helper and one completion of its record: all clauses of `H19.Carried`. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1492
open I01 S03 ST1 P490 P506 P579 P1487

theorem comp_exact {red : Bool} {d : ℕ} (z : BalancedCompletion red d) : Coloured.ExactAt red z.joined := z.2.choose_spec.2.1

theorem comp_curve {red : Bool} {d : ℕ} (z : BalancedCompletion red d) :
    (finiteBalancedGeometry red z.1.1.main).trajectory = Coloured.curveAt red z.joined z.1.1.main.disk.2 := by
  have h : Coloured.joinedAt red z.1.1.main.disk.1 = some z.joined := z.2.choose_spec.1
  unfold finiteBalancedGeometry Coloured.drawing
  rw [h]; rfl

theorem exact_pos {red : Bool} {p : ℕ} {D : S03.Disk p} {J : JoinedDisk p D} (h : Coloured.ExactAt red J) : 0 < p := by
  obtain ⟨-, -, -, -, i, -, -⟩ := h
  exact (Nat.zero_le _).trans_lt i.2

/-- The completion is a walk along its trace. -/
theorem comp_walk {red : Bool} {d : ℕ} (z : BalancedCompletion red d) :
    ∃ S' C' : ℕ → EmbeddedDisk (JMap z.joined), S' 0 = Coloured.interiorAt red z.joined ∧
      Walk (JMap z.joined) z.1.1.trace.steps.length S' C' (stp z.1.1.trace) z.1.1.trace.height z.1.1.trace.floor ∧
      (∀ u x, z.1.1.trace.steps[u]? = some x → (C' u).filling = x.2) ∧
      (∀ u < z.1.1.trace.steps.length, ∀ v ∈ Icc (u : ℝ) (u+1), (finiteBalancedGeometry red z.1.1.main).trajectory v ∈
        z.joined.place '' expoE (S' u) (C' u) (S' (u+1))) ∧
      ∀ u ≤ z.1.1.trace.steps.length, (finiteBalancedGeometry red z.1.1.main).trajectory u = z.joined.place (S' u).tip := by
  have henc : Encodes z.1.1.main.disk.1 z.1.1.main.disk.2 (diskCode z.1.1.main.disk.1 z.1.1.main.disk.2) := z.2.choose_spec.2.2.1
  obtain ⟨C, h1, h2, h3, h4, -, h5⟩ := segment_walk (J := z.joined) (coins := z.1.1.main.disk.2) (exact_pos (comp_exact z)) (comp_exact z)
    (P503.represents_perimeter henc.2.1)
  rw [comp_curve]
  exact ⟨_, C, h1, h2, h3, h4, h5⟩

theorem half_sub {n : ℕ+} {M : ST1.Decorated n} {T : EmbeddedDisk M} (hT : DiskGeometry T) {k : ℕ} (hk : k < T.filling.1) (b : Bool) : H19.slotHalf T k b ⊆ T.slotTrace k := by
  obtain ⟨s, hs⟩ := sd_exists T hk
  obtain ⟨u, hu, -⟩ := Two.bit_exists s (sd_inr hT hs) true
  rw [half_sd hs, sd_trace hs]; exact (trace_sides s ⟨u, hu⟩ b).1

section Main
variable {red : Bool} {e : PassageCase} {r P : ℝ} {y : TargetedSample} {J : JoinedDisk y.main.1 y.main.2}
  {d : ℕ} {a : Fin d} {z : BalancedCompletion red d}

/-- The window is inside of the rims, and away from both tips before the outer cut. -/
theorem wall_win {w w' : PassageView} (hR : RegularRecord e r P (passageRecord e r P w)) (hv : e.regime.Valid) (hP : 0 < P) (h : Room e r P w) (h' : Room e r P w')
    {L : ℤ} (hL : WinY e P (w.label e) L) :
    (∀ x ≤ w.base - outerCut e r false, w.trace.floor x ≤ L ∧ L < w.trace.height x) ∧
    (∀ x ≤ w'.base - outerCut e r false, w'.trace.floor x ≤ L + (w'.label e - w.label e) ∧ L + (w'.label e - w.label e) < w'.trace.height x) ∧
      (w.trace.height w.base - recordBound e P ≤ L ∧ w'.label e - w.label e = w'.trace.height w'.base - w.trace.height w.base ∨
        L < w.trace.floor w.base + recordBound e P ∧ w'.label e - w.label e = w'.trace.floor w'.base - w.trace.floor w.base) := by
  obtain ⟨hk, h1, h2⟩ := hL
  have D0 : (0:ℝ) < e.regime.D := by
    have h3 := hv.2.2.2.2.1; have h4 := hv.2.2.2.2.2.1
    have : 0 < e.regime.D := by linarith
    exact_mod_cast this
  have hDP := mul_pos D0 hP
  have hc : ((⌈(e.regime.D : ℝ)*P⌉ : ℤ) : ℝ) < e.regime.D*P + 1 := Int.ceil_lt_add_one _
  have key : ∀ {m : ℤ}, 10 * (e.regime.D : ℝ)*P < (m : ℝ) → ⌈(e.regime.D : ℝ)*P⌉ - 1 < m := fun {m} hm => by
    have : ((⌈(e.regime.D : ℝ)*P⌉ - 1 : ℤ) : ℝ) < (m : ℝ) := by push_cast; linarith
    exact_mod_cast this
  have hb : ⌈(e.regime.D : ℝ)*P⌉ - 1 < recordBound e P := key (by
    have h3 : (e.bound:ℝ) * P ≤ (recordBound e P : ℝ) := Nat.le_ceil _
    have := bound_large hR
    push_cast; linarith)
  refine ⟨fun x hx => ?_, fun x hx => ?_, ?_⟩
  · obtain ⟨k1, k2⟩ := h.wall hk x hx
    have := key k1; have := key k2; omega
  · obtain ⟨k1, k2⟩ := h'.wall hk x hx
    have := key k1; have := key k2; omega
  · unfold PassageView.label SegmentTrace.label at *
    split_ifs at h1 h2 ⊢ <;> omega

theorem wall_room {w : PassageView} (hv : e.regime.Valid) (hP : 0 < P) (hk : e.kind = .initialWall) (h : Room e r P w) :
    0 ≤ ⌈(e.regime.D : ℝ)*P⌉ - 1 ∧ ⌈(e.regime.D : ℝ)*P⌉ - 1 < w.trace.height 0 - w.label e ∧ ⌈(e.regime.D : ℝ)*P⌉ - 1 < w.label e - w.trace.floor 0 := by
  have D0 : (0:ℝ) < e.regime.D := by
    have h3 := hv.2.2.2.2.1; have h4 := hv.2.2.2.2.2.1
    have : 0 < e.regime.D := by linarith
    exact_mod_cast this
  have hDP := mul_pos D0 hP
  have hc : ((⌈(e.regime.D : ℝ)*P⌉ : ℤ) : ℝ) < e.regime.D*P + 1 := Int.ceil_lt_add_one _
  have key : ∀ {m : ℤ}, 10 * (e.regime.D : ℝ)*P < (m : ℝ) → ⌈(e.regime.D : ℝ)*P⌉ - 1 < m := fun {m} hm => by
    have : ((⌈(e.regime.D : ℝ)*P⌉ - 1 : ℤ) : ℝ) < (m : ℝ) := by push_cast; linarith
    exact_mod_cast this
  obtain ⟨k1, k2⟩ := h.wall hk 0 (Nat.zero_le _)
  exact ⟨by have := Int.ceil_pos.2 hDP; omega, key k1, key k2⟩

theorem carried_plain (he : e.Valid d) (hh : e.hasHelper = false) (hJ : Coloured.joinedAt red y.main.2 = some J) (hi : 1 ≤ innerCut e r)
    (hd : Disjoint ((starHull (Coloured.interiorAt red J))^[3] (nearY red e r P y J)) (farY red e r P y J)) (hP : 0 < P) (hr : 0 < r)
    (h : Room e r P (targetedView e r y)) (h' : Room e r P (actualView e r a z.1))
    (hR : RegularRecord e r P (passageRecord e r P (targetedView e r y)))
    (hE : passageRecord e r P (actualView e r a z.1) = passageRecord e r P (targetedView e r y)) :
    ∃ φ σ N F, H19.Carried red e r P y J a z φ σ N F := by
  have hx := exact_of hJ
  obtain ⟨w, w0, wl, wc, wD⟩ := sample_walk (y := y) hx
  obtain ⟨S', C', z0, w', wc', hcv, hct⟩ := comp_walk z
  have N := nums_of he hr hP h h' hR hE
  have F := sample_nf (red := red) (P := P) hh hx hi hd
  have hw := fun L hL => wall_win hR he.1 hP h h' (L := L) hL
  have hlen : z.1.1.trace.steps.length = z.1.1.main.word.length := P580.main_length _
  change Nums y.trace z.1.1.trace y.base (completionBase a z) _ _ _ _ _ at N
  change ∀ L, WinY e P (y.trace.label y.base e.half.coordinate) L → _ at hw
  simp only [show (targetedView e r y).trace = y.trace from rfl, show (targetedView e r y).base = y.base from rfl,
    show (actualView e r a z.1).trace = z.1.1.trace from rfl, show (actualView e r a z.1).base = completionBase a z from rfl] at hw
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = (actualView e r a z.1).label e - (targetedView e r y).label e := ⟨_, rfl⟩
  rw [← hδ] at hw
  have hcut := N.cut
  have hcut' := N.cut'
  have io₁ := N.io₁
  have io₂ := N.io₂
  have cd := capGeo hx
  have cd' := capGeo (comp_exact z)
  have hp : 0 < (Coloured.interiorAt red J).filling.1 := exact_pos hx
  have cn : IsClosed (nearY red e r P y J) := isClosed_closure
  have cf : IsClosed (farY red e r P y J) := isClosed_closure
  have nearTip : ∀ u, y.base - innerCut e r ≤ u → u ≤ y.base + innerCut e r → tipAt red y J u ∈ nearY red e r P y J := by
    intro u h1 h2
    rcases h2.lt_or_eq with h3 | rfl
    · exact near_piece hh h1 h3 (.inl (.inl (.inr (tip_slot _))))
    · refine near_piece (u := y.base + innerCut e r - 1) hh (by omega) (by omega) (.inl (.inr ?_))
      rw [show y.base + innerCut e r - 1 + 1 = y.base + innerCut e r by omega]; exact tip_slot _
  set o₁ := outerCut e r false with ho₁
  set o₂ := outerCut e r true with ho₂
  set i := innerCut e r with hi'
  set t := y.base with ht
  set t' := completionBase a z with ht'
  have e1 : t - o₁ + (o₁ - i) + i = t := by omega
  have e1' : t' - o₁ + (o₁ - i) + i = t' := by omega
  have e2 : o₁ - i + i = o₁ := by omega
  have e3 : o₂ - i + i = o₂ := by omega
  have H := two_of (a := t - o₁) (a' := t' - o₁) (n₁ := o₁ - i) (n₂ := o₂ - i) (i := i) (δ := δ) w w' wl wD rfl wc wc'
    (by rw [e1, e1', e2, e3]; exact N) (by rw [e1, e2, e3]; exact F) hi (by rw [w0, z0]; rfl) (by rw [e1, e1']; exact hw)
  obtain ⟨R, hRR⟩ := H.par_exists
  have hPar : Pars _ _ _ _ _ _ _ _ _ _ _ _ := hRR
  have cd0 : CapGeo ((drawnMain red y J).state 0) := w0 ▸ cd
  have cd0' : CapGeo (S' 0) := z0 ▸ cd'
  have hb0 : ((drawnMain red y J).state 0).blue = !red := by rw [w0]; rfl
  have hp0 : 0 < ((drawnMain red y J).state 0).filling.1 := by rw [w0]; exact hp
  have g0 := w.geo 0 (Nat.zero_le _)
  have g0' := w'.geo 0 (Nat.zero_le _)
  have per0 := w.per 0 (Nat.zero_le _)
  have per0' := w'.per 0 (Nat.zero_le _)
  have m := (H.fit hPar cd0 cd0').toMatch
  have q1 := fun x hx => H.expo_far hPar cd0 cd0' (x := x) hx
  have q2 := fun x h1 h2 => H.expo_near hPar cd0 cd0' (x := x) h1 h2
  have q3 := fun x h1 h2 => H.slot_near hPar cd0 cd0' (x := x) h1 h2
  have q4 := fun k hk hw => H.rim_far hPar cd0 cd0' (k := k) hk hw
  have q5 := fun k hk => H.tip₁ hPar cd0 cd0' hb0 (k := k) hk hp0
  have q6 := fun k hk => H.tip₂ hPar cd0 cd0' hb0 (k := k) hk hp0
  have q7 := fun L hL b => H.window hPar cd0 cd0' hb0 (L := L) hL b
  have rimY := F.rim
  generalize Rel _ _ _ _ _ _ _ _ _ _ _ R = rel at *
  generalize GapF _ _ _ _ = gap at *
  generalize OutF _ _ _ _ _ _ _ _ _ = out at *
  have b1 : ∀ j, i ≤ j → j ≤ o₁ → t - o₁ + (o₁ - j) = t - j ∧ t' - o₁ + (o₁ - j) = t' - j ∧ o₁ - j ≤ o₁ - i := fun j h1 h2 => by omega
  have b2 : ∀ j, i ≤ j → j ≤ o₂ → t - o₁ + (o₁ - i) + 2*i + (j - i) = t + j ∧ t' - o₁ + (o₁ - i) + 2*i + (j - i) = t' + j ∧ j - i ≤ o₂ - i := fun j h1 h2 => by omega
  have b3 : t' - o₁ + (o₁ - i) + 2*i + (o₂ - i) = t' + o₂ ∧ t' - o₁ + (o₁ - i) + 2*i = t' + i ∧ t' - o₁ + (o₁ - i) = t' - i := by omega
  rw [b3.1] at q1
  rw [b3.2.1, b3.2.2] at q2 q3
  have hm3 := m
  rw [w0] at hm3 q1 q2 q3 q4 q5 q6 q7 rimY g0 per0
  rw [z0] at hm3 q1 q2 q3 q4 q5 q6 q7 g0' per0'
  refine ⟨phi (JMap z.joined) rel, sigma rel, NSet (Coloured.interiorAt red J) (Coloured.interiorAt red z.joined) (nearY red e r P y J) rel gap,
    FSet (Coloured.interiorAt red J) (Coloured.interiorAt red z.joined) (farY red e r P y J) rel out, ?_⟩
  have near0 : ∀ {u u'} , t - i ≤ u → u ≤ t + i → t' - i ≤ u' → u' ≤ t' + i → H19.SamePlace red e r P y J z (phi (JMap z.joined) rel)
      (NSet (Coloured.interiorAt red J) (Coloured.interiorAt red z.joined) (nearY red e r P y J) rel gap)
      (FSet (Coloured.interiorAt red J) (Coloured.interiorAt red z.joined) (farY red e r P y J) rel out) {tipAt red y J u} {(S' u').tip} :=
    fun h1 h2 h3 h4 => .inr (.inl ⟨singleton_subset_iff.2 (in_two _ (nearTip _ h1 h2)), singleton_subset_iff.2 (q3 _ h3 h4 (tip_slot _))⟩)
  exact {
    cont := hm3.phi_cont
    inj := hm3.phi_injOn
    cell := hm3.phi_cell
    flag := fun t ht => hm3.quiet_flag ht
    edge := fun d hd p hp => hm3.sigma_edge hd p hp
    flip := fun d hd => hm3.sigma_flip hd
    dart := hm3.sigma_inj
    closed := ⟨sideSet_closed _ (cell_closed _) cn, sideSet_closed _ (cell_closed _) cf, hm3.sets_disjoint hd⟩
    cover := hm3.cover g0 rfl hp
    near := fun x hx h1 => hm3.phi_near hd hx h1
    far := fun x hx h1 => hm3.phi_far hd hx h1
    room := ⟨hcut'.1, hlen ▸ hcut'.2⟩
    outer := fun u hu hu' v hv => image_mono (q1 u (by rw [hlen]; omega)) (hcv u (by omega) v hv)
    gap := fun v hv => by
      have hv0 : (0 : ℝ) ≤ v := (Nat.cast_nonneg _).trans hv.1
      obtain ⟨u, h1, h2, h3, h4⟩ : ∃ u : ℕ, t' - i ≤ u ∧ u < t' + i ∧ (u : ℝ) ≤ v ∧ v ≤ u + 1 := by
        by_cases hlt : v < ((t' + i : ℕ) : ℝ)
        · exact ⟨⌊v⌋₊, Nat.le_floor hv.1, (Nat.floor_lt hv0).2 hlt, Nat.floor_le hv0, (Nat.lt_floor_add_one v).le⟩
        · have hev : v = ((t' + i : ℕ) : ℝ) := le_antisymm hv.2 (not_lt.1 hlt)
          refine ⟨t' + i - 1, by omega, by omega, ?_, ?_⟩
          · rw [hev]; exact_mod_cast Nat.sub_le _ _
          · rw [hev]; exact_mod_cast (by omega : t' + i ≤ t' + i - 1 + 1)
      exact image_mono (q2 u h1 h2) (hcv u (by omega) v ⟨h3, h4⟩)
    before := fun j hj => by
      refine ⟨_, hct _ (by omega), ?_⟩
      by_cases h1 : i ≤ j
      · obtain ⟨k1, k2, k3⟩ := b1 j h1 hj
        have := q5 _ k3
        rwa [k1, k2] at this
      · exact near0 (by omega) (by omega) (by omega) (by omega)
    after := fun j hj => by
      refine ⟨_, hct _ (by omega), ?_⟩
      by_cases h1 : i ≤ j
      · obtain ⟨k1, k2, k3⟩ := b2 j h1 hj
        have := q6 _ k3
        rwa [k1, k2] at this
      · exact near0 (by omega) (by omega) (by omega) (by omega)
    rim := fun hk k h1 => q4 k h1 fun L hL => (hk hL.1).elim
    wall := fun hk => by
      obtain ⟨c0, c1, c2⟩ := wall_room he.1 hP hk h
      obtain ⟨-, c3, c4⟩ := wall_room he.1 hP hk h'
      change _ < y.trace.height 0 - _ at c1
      change _ < _ - y.trace.floor 0 at c2
      change _ < z.1.1.trace.height 0 - _ at c3
      change _ < _ - z.1.1.trace.floor 0 at c4
      have hWin : ∀ L, WinY e P (y.trace.label t e.half.coordinate) L ↔
          (targetedView e r y).label e - (⌈(e.regime.D : ℝ)*P⌉ - 1) ≤ L ∧ L < (targetedView e r y).label e + (⌈(e.regime.D : ℝ)*P⌉ - 1) :=
        fun L => ⟨fun h => h.2, fun h => ⟨hk, h⟩⟩
      generalize WinY e P (y.trace.label t e.half.coordinate) = Win at *
      generalize (targetedView e r y).label e = K at *
      generalize (actualView e r a z.1).label e = K' at *
      generalize ⌈(e.regime.D : ℝ)*P⌉ - 1 = D at *
      have fY : ∀ k < (Coloured.interiorAt red J).filling.1, (k ≤ (y.trace.height 0 - K - D).toNat ∨ (y.trace.height 0 - K - D).toNat + (2*D+1).toNat ≤ k) →
          (Coloured.interiorAt red J).slotTrace k ⊆ farY red e r P y J := fun k hk h => rimY k hk fun h1 => by
        have := (hWin _).1 h1; omega
      have fZ : ∀ k < (Coloured.interiorAt red z.joined).filling.1, (k ≤ (z.1.1.trace.height 0 - K' - D).toNat ∨ (z.1.1.trace.height 0 - K' - D).toNat + (2*D+1).toNat ≤ k) →
          (Coloured.interiorAt red z.joined).slotTrace k ⊆ FSet (Coloured.interiorAt red J) (Coloured.interiorAt red z.joined) (farY red e r P y J) rel out :=
        fun k hk h => q4 k hk fun L hL => by
          have := (hWin _).1 hL; omega
      refine ⟨(y.trace.height 0 - K - D).toNat, (z.1.1.trace.height 0 - K' - D).toNat, (2*D+1).toNat, by omega, by omega, by omega, by omega, fY, fZ, fun k hk b => ?_⟩
      by_cases h1 : 1 ≤ k ∧ k < (2*D+1).toNat
      · have := q7 (K + D - k) ((hWin _).2 (by omega)) b
        rwa [show (y.trace.height 0 - (K + D - k)).toNat = (y.trace.height 0 - K - D).toNat + k by omega,
          show (z.1.1.trace.height 0 - (K + D - k + δ)).toNat = (z.1.1.trace.height 0 - K' - D).toNat + k by omega] at this
      · exact .inr (.inr ⟨((half_sub g0 (by omega) b).trans (fY _ (by omega) (by omega))).trans (in_two _),
          (half_sub g0' (by omega) b).trans (fZ _ (by omega) (by omega))⟩) }
end Main

end CriticalFK.P1492
