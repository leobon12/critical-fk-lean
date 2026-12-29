import CriticalFK.P1935
import CriticalFK.P1338Inner

/-! P1939 (`P1885.Gap8`), **places on the rim of a fresh caller**. The source of a fresh caller is free, so no end of a caller below it stands at a place which is flat and far from both ends of
the rim (`fresh_deep`); here the place need not be read above the caller, as rims are read backwards too. `Edge`: a cut of the rim, at its begin, at its end, or inside; `edge_use`: an end next
to such a cut is a first or a last one. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1939
open I01 S08 P799 P965 P1153 P1374 P1645 P1647 P1338 P1680 P1885 P1935
open P1649 (On IsA IsT Bd Rim Alive)
open P1884 (Smp Op)
open P1801 (Work)
open P873 (child)
open P865 (firstAt firstAt_eq isRing Under Occurs)
open P1514 (lastAt lastAt_eq Named birthStep)

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {m : MosaicMarks} {c : FiniteChartCode} {n b : S12.Address} {i u : ℕ} {r : MosaicRequest}

/-- The caller is fresh. -/
def Fresh (p : PrimaryData Ω) (ω : Ω) (n : S12.Address) : Prop := ∀ᶠ j in atTop, ∃ d, mosaicCaller (p.finite j ω) n = some d ∧ d.fresh = true

/-- A sequence of places far from both ends of the rim. -/
structure Mid (p : PrimaryData Ω) (ω : Ω) (h : ℕ) (m : MosaicMarks) (n : S12.Address) (y : Sq) : Prop where
  kk : KK p ω h m n y
  flat : Flat p ω h m n y
  low : Tendsto y atTop atTop
  high : Tendsto (fun j => rimLen (p.finite j ω) n - y j) atTop atTop

section one
variable (Z : Site p ω m c) {Q : ℕ → Prop} {e : ℕ → ℕ} {y : Sq}
include Z

theorem fresh_self (hfr : Fresh p ω n) (L : Loc p ω m c n n Q e y) (hy : Mid p ω c.key.requests m n y) : False := by
  have hN := P1935.occ_of Z L
  have G := Z.good
  have hal := alive_ev Z hN
  have hn : Here p ω n := hal.mono fun _ h => h.1
  have key := fun {σ ε x} => fresh_no G hn hfr σ ε hy.flat (x := x)
  let C : (Fin (P865.reqs c).length × Fin 4 × Bool × Bool) → ℕ → Prop := fun a j => ∃ hj : c.Realized (p.finite j ω) (p.scale j) m, Reads (Z.smp hj) n a.1 a.2.1 ∧
    (hgt (Z.smp hj) n a.1 a.2.1 (if a.2.2.1 then .left else .right) : ℤ) + off (if a.2.2.1 then .left else .right) = edg (p.finite j ω) n (if a.2.2.1 then .left else .right) a.2.2.2 (y j)
  have H : ∃ᶠ j in atTop, (y j = sourceAt (p.finite j ω) n) ∨ (∃ ε : Bool, edg (p.finite j ω) n .left ε (y j) = 0) ∨ (∃ a, C a j) ∨ y j = 0 ∨ y j + 1 = rimLen (p.finite j ω) n := by
    refine (L.freq.and_eventually (L.isEnd.and (Z.real.and ((place_ev Z).and (L.rim.and hal))))).mono fun j ⟨h1, h2, h3, h4, h5, h6⟩ => ?_
    obtain ⟨q, hq, hqy⟩ := h5 h1
    obtain ⟨R, T, S, F⟩ := P1649.start_of h6 P1649.caller_valid
    rw [← hqy]
    cases at_zero Z.steady (Z.smp h3) (h4 h3 _ _ (h2 h1)) (P1805.rim_place hq).1 with
    | src h h7 => exact .inl (by rw [F.inj ((F.act _).1 h) hq] at F; exact F.src_eq.symm)
    | tgt h =>
      obtain ⟨ε, h7, h8⟩ := spot_tgt F h hq
      exact .inr (.inl ⟨ε, h8⟩)
    | side i k σ h h7 =>
      obtain ⟨ε, h8, h9⟩ := spot F h7 hq
      exact .inr (.inr (.inl ⟨(i, k, σ, ε), h3, h, by rw [← hqy]; exact h9⟩))
    | first h h7 => exact .inr (.inr (.inr (.inl (by rw [F.inj hq h]; rfl))))
    | last h h7 =>
      obtain ⟨q', h, h8⟩ := h
      exact .inr (.inr (.inr (.inr (by rw [F.inj hq h]; exact h8))))
  rw [frequently_or_distrib, frequently_or_distrib, frequently_or_distrib, frequently_or_distrib] at H
  rcases H with H | H | H | H | H
  · have hx : lowAt (fun j => p.finite j ω) p.scale c.key.requests m n .start .start .left ∈ lows p ω c.key.requests m n .left := .inr ⟨_, _, .start, .start, rfl⟩
    exact key hx (fixed_freq Z (n := n) (.sub (Edg_kk G hn .left false L.kk) (lows_kk _ hx)) (d := 1) (H.mono fun j hj => by
      rw [start_side]; simp only [Edg, edg, hj]; simp only [Bool.false_eq_true, ite_false]; ring))
  · obtain ⟨ε, H⟩ := freq_ex H
    exact key (σ := .left) (.inl rfl) (fixed_freq Z (n := n) (.sub (Edg_kk G hn .left ε L.kk) (.const n 0)) (d := 0) (H.mono fun j hj => by simp only [Edg, hj]; simp))
  · obtain ⟨⟨i, k, σ, ε⟩, H⟩ := freq_ex H
    obtain ⟨j0, hj0, h0, -⟩ := H.exists
    dsimp only at h0
    obtain ⟨x, hx, δ, hδ⟩ := hgt_low h0 (if σ then .left else .right) ω p m
    exact key hx (fixed_freq Z (n := n) (.sub (Edg_kk G hn (if σ then .left else .right) ε L.kk) (lows_kk _ hx)) (d := δ + off (if σ then .left else .right)) (H.mono fun j ⟨hj, _, h2⟩ => by
      have h3 := hδ j (Z.smp hj) rfl rfl rfl
      dsimp only at h2
      simp only [Edg, ← h2]; omega))
  · obtain ⟨j, h1, h2⟩ := (H.and_eventually (hy.low.eventually_gt_atTop 0)).exists
    omega
  · obtain ⟨j, h1, h2⟩ := (H.and_eventually (hy.high.eventually_gt_atTop 1)).exists
    omega

theorem fresh_kid (hfr : Fresh p ω n) (hu : Under (child n u) b) (L : Loc p ω m c n b Q e y) (hy : Mid p ω c.key.requests m n y) : False := by
  have hB := P1935.occ_of Z L
  have hK : Occurs (P865.reqs c) (child n u) := hB.up hu
  have hN : Occurs (P865.reqs c) n := hK.up (.single ⟨u, rfl⟩)
  have G := Z.good
  have hal := alive_ev Z hN
  have hn : Here p ω n := hal.mono fun _ h => h.1
  have hch := P1629.Normal.chains Z.normal
  obtain ⟨j0, hj0⟩ := Z.real.exists
  obtain ⟨i, r, hop, hr, hborn⟩ := P1884.born_op Z.steady hch hK hN (Z.smp hj0)
  have hk : Here p ω (child n u) := Z.real.mono fun j hj => (hborn (Z.smp hj)).1
  have cutT : IsCut c.key.requests n (.beforeJump i) := .before hop.1 hop.2.1 hr
  have cutU : IsCut c.key.requests n (.afterJump i) := .after hop.1 hop.2.1 hr
  let xT : F14.Side → Sq := fun σ => lowAt (fun j => p.finite j ω) p.scale c.key.requests m n (.beforeJump i) (.beforeJump i) σ
  let xU : F14.Side → Sq := fun σ => lowAt (fun j => p.finite j ω) p.scale c.key.requests m n (.afterJump i) (.afterJump i) σ
  have lT : ∀ σ, xT σ ∈ lows p ω c.key.requests m n σ := fun σ => .inr ⟨_, _, cutT, cutT, rfl⟩
  have lU : ∀ σ, xU σ ∈ lows p ω c.key.requests m n σ := fun σ => .inr ⟨_, _, cutU, cutU, rfl⟩
  let F : Bool × Bool → ℕ → Prop := fun a j => (∃ q : ℕ, Rim (p.finite j ω) (child n u) q (e j) ∧ (q : ℤ) < rimLen (p.finite j ω) (child n u) ∧
      (q : ℤ) = if a.1 then xT .left j - Edg p ω n .left a.2 y j else Edg p ω n .right a.2 y j - xU .right j - 2) ∧
    rimLen (p.finite j ω) (child n u) = xT (if a.1 then .left else .right) j - xU (if a.1 then .left else .right) j - 2
  have low : ∀ᶠ j in atTop, Q j → isRing r = false ∧ ∃ a, F a j := by
    filter_upwards [L.isEnd, Z.real, place_ev Z, L.rim, hal, alive_ev Z hB] with j h2 h3 h4 h5 h6 h7 h1
    obtain ⟨q, hq, hqy⟩ := h5 h1
    have he := (P1805.rim_place hq).1
    obtain ⟨⟨d, hd⟩, hl⟩ := P1933.liv_lies Z.steady (Z.smp h3) (plc_liv h7 (h4 h3 _ _ (h2 h1)))
    have hc := P1933.pass_child hu hd hl ⟨0, P1805.rim_bd he⟩
    obtain ⟨g1, g2⟩ := hborn (Z.smp h3)
    obtain ⟨k0, σ, g, q', k1, k2, k3, k4, k5⟩ := kid_low Z.steady (Z.smp h3) hop hr g1 g2 he hc
    obtain ⟨R, T, S, St⟩ := P1649.start_of h6 P1649.caller_valid
    obtain ⟨ε, k6, k7⟩ := spot St k1 hq
    obtain ⟨c1, c2⟩ := jump_cut hop.1 hop.2.1 hr (Z.smp h3)
    have eT : ∀ σ, (sideLen (p.finite j ω) n ((Z.smp h3).T i) σ : ℤ) = xT σ j := fun σ => by rw [c1]; simp only [xT, lowAt, low_self]; rfl
    have eU : ∀ σ, (sideLen (p.finite j ω) n ((Z.smp h3).U i) σ : ℤ) = xU σ j := fun σ => by rw [c2]; simp only [xU, lowAt, low_self]; rfl
    change rimLen (p.finite j ω) _ = (sideLen (p.finite j ω) n _ _ : ℤ) - (sideLen (p.finite j ω) n _ _ : ℤ) - 2 at k4
    change _ = if σ then (sideLen (p.finite j ω) n _ .left : ℤ) - 1 - g else g - (sideLen (p.finite j ω) n _ .right : ℤ) - 2 at k5
    change (g : ℤ) + _ = edg (p.finite j ω) n _ ε q at k7
    rw [eT, eU] at k4
    rw [eT, eU] at k5
    rw [hqy] at k7
    refine ⟨k0, (σ, ε), ⟨q', k2, k3, ?_⟩, k4⟩
    cases σ
    · simp only [Bool.false_eq_true, ite_false, off] at k5 k7 ⊢; simp only [Edg, ← k7]; omega
    · simp only [ite_true, off] at k5 k7 ⊢; simp only [Edg, ← k7]; omega
  obtain ⟨j1, h1, h2⟩ := (L.freq.and_eventually low).exists
  have hb := (h2 h1).1
  have P : Parent p ω c.key.requests m n (child n u) := ⟨i, r, hop.1, hop.2.1, hr, by
    filter_upwards [Z.real] with j hj
    obtain ⟨⟨d, hd⟩, g2⟩ := hborn (Z.smp hj)
    obtain ⟨c0, e0, k1, k2, rfl⟩ := P1647.birth_full hd
    obtain ⟨z, hz, -⟩ := P872.step_data k1 k2
    have c1 := (jump_cut hop.1 hop.2.1 hr (Z.smp hj)).1
    rw [← g2] at hz k2
    rcases P865.jump_kind (Z.smp hj).adm hop.1 hr hop.2.1 k2 with ⟨⟨s, k, hs⟩, -⟩ | ⟨-, -, hb'⟩
    · rw [c1] at hz k2
      exact ⟨z, e0, s, k, ⟨⟨hz, k2⟩, c0, k1, hd⟩, hs⟩
    · rw [hb] at hb'; cases hb'⟩
  have up : ∀ {y : Sq}, KK p ω c.key.requests m n y → KK p ω c.key.requests m (child n u) y := fun hy => by
    obtain ⟨i, r, hr, ha, hj, hb⟩ := P
    exact .up hr ha hj hy hb
  have key := fun {σ ε x} => fresh_no G hn hfr σ ε hy.flat (x := x)
  obtain ⟨⟨σ, ε⟩, H⟩ := freq_ex (P := fun a j => Q j ∧ F a j) ((L.freq.and_eventually low).mono fun j hj => by obtain ⟨-, a, ha⟩ := hj.2 hj.1; exact ⟨a, hj.1, ha⟩)
  have kE := fun σ => Edg_kk G hn σ ε L.kk
  let y' : Sq := if σ then fun j => xT .left j - Edg p ω n .left ε y j else fun j => Edg p ω n .right ε y j - xU .right j - 2
  have ky : KK p ω c.key.requests m n y' := by
    cases σ
    · exact ((kE .right).sub (lows_kk _ (lU _))).sub (.const n 2)
    · exact Seen.sub (lows_kk _ (lT _)) (kE .left)
  have L' : Loc p ω m c (child n u) b (fun j => Q j ∧ F (σ, ε) j) e y' := by
    refine ⟨H, L.isEnd.mono fun j hj h => hj h.1, up ky, .of_forall fun j ⟨_, ⟨q, h1, _, h3⟩, _⟩ => ⟨q, h1, h3.trans ?_⟩⟩
    cases σ <;> rfl
  have kR : KK p ω c.key.requests m (child n u) fun j => rimLen (p.finite j ω) (child n u) - y' j := .sub (seen_rim G.env.set hk) (up ky)
  have pos : ∀ j, F (σ, ε) j → 0 ≤ y' j ∧ y' j < rimLen (p.finite j ω) (child n u) := fun j ⟨⟨q, _, h4, h5⟩, _⟩ => by
    have : (q : ℤ) = y' j := h5.trans (by cases σ <;> rfl)
    omega
  have back : P965.Fixed (fun j => rimLen (p.finite j ω) (child n u) - y' j) → P965.Fixed fun j => xT (if σ then .left else .right) j - xU (if σ then .left else .right) j - 2 - y' j :=
    fun ⟨d, hd⟩ => fixed_freq Z (n := n) (((lows_kk _ (lT _)).sub (lows_kk _ (lU _))).sub (.const n 2) |>.sub ky) (d := d) ((H.and_eventually hd).mono fun j ⟨⟨_, _, h1⟩, h2⟩ => by
      dsimp only at h1 h2; rw [← h1]; exact h2)
  have f1 : ¬ P965.Fixed y' := by
    rintro ⟨d, hd⟩
    cases σ
    · exact key (σ := .right) (ε := ε) (lU .right) ⟨d + 2, hd.mono fun j hj => by simp only [y', Bool.false_eq_true, ite_false] at hj; linarith⟩
    · exact key (σ := .left) (ε := ε) (lT .left) ⟨-d, hd.mono fun j hj => by simp only [y', ite_true] at hj; linarith⟩
  have f2 : ¬ P965.Fixed fun j => rimLen (p.finite j ω) (child n u) - y' j := fun h => by
    obtain ⟨d, hd⟩ := back h
    cases σ
    · exact key (σ := .right) (ε := ε) (lT .right) ⟨-d, hd.mono fun j hj => by simp only [y', Bool.false_eq_true, ite_false] at hj; linarith⟩
    · exact key (σ := .left) (ε := ε) (lU .left) ⟨d + 2, hd.mono fun j hj => by simp only [y', ite_true] at hj; linarith⟩
  exact main Z (o := none) hu L' ⟨.up G.line.ready P ky, top_of_sharp (G.sharp (up ky)) f1 H (.of_forall fun j h => (pos j h.2).1),
    top_of_sharp (G.sharp kR) f2 H (.of_forall fun j h => by have := (pos j h.2).2; omega)⟩

/-- **No end stands far inside the rim of a fresh caller**, at a flat place. -/
theorem fresh_deep (hfr : Fresh p ω n) (hu : Under n b) (hy : Mid p ω c.key.requests m n y) :
    ∀ᶠ j in atTop, ∀ e q, CEnd c (p.finite j ω) (p.scale j) m b e → Rim (p.finite j ω) n q e → (q : ℤ) ≠ y j := by
  by_contra h
  have h : ∃ᶠ j in atTop, ∃ e, CEnd c (p.finite j ω) (p.scale j) m b e ∧ ∃ q, Rim (p.finite j ω) n q e ∧ (q : ℤ) = y j := by
    refine (not_eventually.1 h).mono fun j hj => ?_
    push Not at hj
    obtain ⟨e, q, h1, h2, h3⟩ := hj; exact ⟨e, h1, q, h2, h3⟩
  let e : ℕ → ℕ := fun j => if hj : _ then Classical.choose (p := fun e => CEnd c (p.finite j ω) (p.scale j) m b e ∧ ∃ q, Rim (p.finite j ω) n q e ∧ (q : ℤ) = y j) hj else 0
  have he : ∀ j, (∃ e, CEnd c (p.finite j ω) (p.scale j) m b e ∧ ∃ q, Rim (p.finite j ω) n q e ∧ (q : ℤ) = y j) →
      CEnd c (p.finite j ω) (p.scale j) m b (e j) ∧ ∃ q, Rim (p.finite j ω) n q (e j) ∧ (q : ℤ) = y j := fun j hj => by
    simp only [e, dite_eq_left hj]; exact Classical.choose_spec hj
  have L : Loc p ω m c n b (fun j => ∃ e, CEnd c (p.finite j ω) (p.scale j) m b e ∧ ∃ q, Rim (p.finite j ω) n q e ∧ (q : ℤ) = y j) e y :=
    ⟨h, .of_forall fun j hj => (he j hj).1, hy.kk, .of_forall fun j hj => (he j hj).2⟩
  rcases Relation.ReflTransGen.cases_head hu with rfl | ⟨a, ⟨u, rfl⟩, h2⟩
  · exact fresh_self Z hfr L hy
  · exact fresh_kid Z hfr h2 L hy
/-- From sequences to all ends. -/
theorem all_ends {P : ℕ → ℕ → Prop} (hu : Under n b) (o : Option Bool) (hy : KK p ω c.key.requests m n y) (hd : Kd p ω c.key.requests m n y o)
    (h : ∀ j e, P j e → CEnd c (p.finite j ω) (p.scale j) m b e ∧ (∃ q, Rim (p.finite j ω) n q e ∧ (q : ℤ) = y j) ∧ ∀ δ, o = some δ → ¬ Ty c (p.finite j ω) (p.scale j) m e δ) :
    ∀ᶠ j in atTop, ∀ e, ¬ P j e := by
  by_contra h'
  have h' : ∃ᶠ j in atTop, ∃ e, P j e := (not_eventually.1 h').mono fun j hj => by push Not at hj; exact hj
  let e : ℕ → ℕ := fun j => if hj : ∃ e, P j e then hj.choose else 0
  have he : ∀ j, (∃ e, P j e) → P j (e j) := fun j hj => by simp only [e, dite_eq_left hj]; exact hj.choose_spec
  have := main Z hu (Q := fun j => ∃ e, P j e) (e := e) ⟨h', .of_forall fun j hj => (h j _ (he j hj)).1, hy, .of_forall fun j hj => (h j _ (he j hj)).2.1⟩ hd
  match o, h, this with
  | none, _, h1 => exact h1
  | some δ, h, h1 =>
    obtain ⟨j, h2, h3⟩ := h1.exists
    exact (h j _ (he j h2)).2.2 δ rfl h3

/-- An end at a constant place from the begin. -/
theorem all_low (hu : Under n b) (q : ℕ) : ∀ᶠ j in atTop, ∀ e, CEnd c (p.finite j ω) (p.scale j) m b e → Rim (p.finite j ω) n q e → Ty c (p.finite j ω) (p.scale j) m e false := by
  refine (all_ends Z (P := fun j e => CEnd c (p.finite j ω) (p.scale j) m b e ∧ Rim (p.finite j ω) n q e ∧ ¬ Ty c (p.finite j ω) (p.scale j) m e false) hu (some false) (y := fun _ => q)
    (.const n q) ⟨q, .of_forall fun _ => rfl⟩ ?_).mono fun j hj e h1 h2 => ?_
  · rintro j e ⟨h1, h2, h3⟩; exact ⟨h1, ⟨q, h2, rfl⟩, by rintro δ ⟨⟩; exact h3⟩
  · by_contra h3; exact hj e ⟨h1, h2, h3⟩

/-- An end at a constant place from the end. -/
theorem all_high (hn : Here p ω n) (hu : Under n b) (q : ℕ) : ∀ᶠ j in atTop, ∀ e r, CEnd c (p.finite j ω) (p.scale j) m b e → Rim (p.finite j ω) n r e →
    (r : ℤ) + 1 + q = rimLen (p.finite j ω) n → Ty c (p.finite j ω) (p.scale j) m e true := by
  refine (all_ends Z (P := fun j e => CEnd c (p.finite j ω) (p.scale j) m b e ∧ (∃ r : ℕ, Rim (p.finite j ω) n r e ∧ (r : ℤ) + 1 + q = rimLen (p.finite j ω) n) ∧
    ¬ Ty c (p.finite j ω) (p.scale j) m e true) hu (some true) (y := fun j => rimLen (p.finite j ω) n - (1 + q))
    (.sub (seen_rim Z.good.env.set hn) (.const n _)) ⟨q, .of_forall fun _ => by ring⟩ ?_).mono fun j hj e r h1 h2 h3 => ?_
  · rintro j e ⟨h1, ⟨r, h2, h4⟩, h3⟩; exact ⟨h1, ⟨r, h2, by omega⟩, by rintro δ ⟨⟩; exact h3⟩
  · by_contra h4; exact hj e ⟨h1, ⟨r, h2, h3⟩, h4⟩

/-- No end far from both ends of the rim, at a place read above. -/
theorem all_deep (hu : Under n b) (hy : KK p ω c.key.requests m n y) (ha : Above p ω c.key.requests m n y) (h1 : Tendsto y atTop atTop)
    (h2 : Tendsto (fun j => rimLen (p.finite j ω) n - y j) atTop atTop) :
    ∀ᶠ j in atTop, ∀ e q, CEnd c (p.finite j ω) (p.scale j) m b e → Rim (p.finite j ω) n q e → (q : ℤ) ≠ y j := by
  refine (all_ends Z (P := fun j e => CEnd c (p.finite j ω) (p.scale j) m b e ∧ ∃ q, Rim (p.finite j ω) n q e ∧ (q : ℤ) = y j) hu none hy ⟨ha, h1, h2⟩ ?_).mono
    fun j hj e q h1 h2 h3 => hj e ⟨h1, q, h2, h3⟩
  rintro j e ⟨h1, h2⟩; exact ⟨h1, h2, by rintro δ ⟨⟩⟩
end one

/-! ### Cuts of the rim -/

theorem rim_lt {x : PalmSample} {q e : ℕ} (h : Rim x n q e) : (q : ℤ) < rimLen x n := by
  obtain ⟨d, h1, h2⟩ := h
  have := (List.getElem?_eq_some_iff.1 h2).1
  simp only [P965.rimLen, h1, Option.map_some, Option.getD_some]
  exact_mod_cast this

/-- A cut: at the begin of the rim, at its end, or far inside. -/
def Edge (p : PrimaryData Ω) (ω : Ω) (h : ℕ) (m : MosaicMarks) (n : S12.Address) (y : Sq) : Prop :=
  (∀ᶠ j in atTop, y j = 0) ∨ (∀ᶠ j in atTop, y j = rimLen (p.finite j ω) n) ∨ Mid p ω h m n y

theorem Edge.congr {h : ℕ} {y y' : Sq} (hy : Edge p ω h m n y) (e : ∀ᶠ j in atTop, y j = y' j) : Edge p ω h m n y' := by
  rcases hy with h1 | h1 | h1
  · exact .inl (by filter_upwards [h1, e] with j a b; omega)
  · exact .inr (.inl (by filter_upwards [h1, e] with j a b; omega))
  · exact .inr (.inr ⟨.congr h1.kk e, h1.flat.congr e, h1.low.congr' e, h1.high.congr' (e.mono fun j hj => by rw [hj])⟩)

theorem Edge.flip {h : ℕ} {y : Sq} (G : Good p ω h m) (hn : Here p ω n) (hy : Edge p ω h m n y) : Edge p ω h m n fun j => rimLen (p.finite j ω) n - y j := by
  rcases hy with h1 | h1 | h1
  · exact .inr (.inl (h1.mono fun j hj => by dsimp only; omega))
  · exact .inl (h1.mono fun j hj => by dsimp only; omega)
  · exact .inr (.inr ⟨.sub (seen_rim G.env.set hn) h1.kk, (Flat.rim G hn).sub G h1.flat, h1.high, h1.low.congr fun j => by ring⟩)

theorem edge_of {h : ℕ} {y : Sq} (G : Good p ω h m) {l θ : ℝ} (hl : 0 < l) (hlim : Tendsto (fun j => (rimLen (p.finite j ω) n : ℝ) / p.scale j) atTop (𝓝 l))
    (C : InCut p ω h m n l y θ) : Edge p ω h m n y := by
  have hP := G.line.ready.base.scale
  rcases C.ends with ⟨-, h1⟩ | ⟨-, h1⟩ | ⟨h1, h2⟩
  · exact .inl h1
  · exact .inr (.inl h1)
  · refine .inr (.inr ⟨C.kk, C.flat, tendsto_intCast_atTop_iff.1 (top_of hP (mul_pos hl h1) C.lim), tendsto_intCast_atTop_iff.1 (top_of hP (c := l - l * θ) (by nlinarith) ?_)⟩)
    exact (hlim.sub C.lim).congr fun j => by push_cast; ring

/-- **An end next to a cut.** -/
theorem edge_use (Z : Site p ω m c) (hn : Here p ω n) (hfr : Fresh p ω n) (hu : Under n b) {y : Sq} (hy : Edge p ω c.key.requests m n y) (κ : ℤ) :
    ∀ᶠ j in atTop, ∀ e q, CEnd c (p.finite j ω) (p.scale j) m b e → Rim (p.finite j ω) n q e → (q : ℤ) = y j + κ →
      (y j = 0 ∧ Ty c (p.finite j ω) (p.scale j) m e false) ∨ (y j = rimLen (p.finite j ω) n ∧ Ty c (p.finite j ω) (p.scale j) m e true) := by
  rcases hy with h1 | h1 | h1
  · filter_upwards [h1, all_low Z hu κ.toNat] with j a1 a2 e q h2 h3 h4
    obtain rfl : q = κ.toNat := by omega
    exact .inl ⟨a1, a2 e h2 h3⟩
  · filter_upwards [h1, all_high Z hn hu (-κ - 1).toNat] with j a1 a2 e q h2 h3 h4
    have := rim_lt h3
    exact .inr ⟨a1, a2 e q h2 h3 (by omega)⟩
  · have h2 : Mid p ω c.key.requests m n fun j => y j + κ := ⟨(cls Z.good.env.set n).addc h1.kk κ, h1.flat.add Z.good (.const κ), tendsto_atTop_add_const_right _ _ h1.low,
      (tendsto_atTop_add_const_right _ (-κ) h1.high).congr fun j => by ring⟩
    filter_upwards [fresh_deep Z hfr hu h2] with j a1 e q h2 h3 h4
    exact (a1 e q h2 h3 h4).elim

end CriticalFK.P1939
#print axioms CriticalFK.P1939.edge_use
