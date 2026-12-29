import CriticalFK.P1935Seq

/-! P1935: **`P1885.Gap4`**, the place of an end on a rim, at one good sample. Induction along the line of callers from `n` down to `b`, for the three kinds of places at once (`main`): at `b` itself the
heights of the ends are least lengths plus 0 or 1 (`self_case`); from `n` to its bridge child the place stays of the same kind or becomes far from both ends (`kid_case`). -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1935
open I01 S08 P799 P965 P1153 P1374 P1645 P1647 P1338 P1680 P1885
open P1649 (On IsA IsT Bd Rim Alive)
open P1884 (Smp Op)
open P1801 (Work)
open P873 (child)
open P865 (firstAt firstAt_eq isRing Under Occurs)
open P1514 (lastAt lastAt_eq Named birthStep)

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {m : MosaicMarks} {c : FiniteChartCode} {n b : S12.Address} {i u : ℕ} {r : MosaicRequest}

/-- What is to be shown for a place of the kind `o`. -/
def Res (p : PrimaryData Ω) (ω : Ω) (m : MosaicMarks) (c : FiniteChartCode) (Q : ℕ → Prop) (e : ℕ → ℕ) : Option Bool → Prop
  | some δ => ∃ᶠ j in atTop, Q j ∧ Ty c (p.finite j ω) (p.scale j) m (e j) δ
  | none => False

theorem Res.mono {Q Q' : ℕ → Prop} {e : ℕ → ℕ} {o : Option Bool} (H : Res p ω m c Q' e o) (h : ∀ j, Q' j → Q j) : Res p ω m c Q e o := by
  cases o with
  | none => exact H
  | some δ => exact Frequently.mono H fun j hj => ⟨h j hj.1, hj.2⟩

/-- The steps of a jump. -/
theorem jump_cut (hi : (P865.reqs c)[i]? = some r) (ha : r.address = n) (hr : r.isJump = true) (A : Smp c) :
    A.T i = requestStep A.x A.P (P865.reqs c) A.m n (.beforeJump i) ∧ A.U i = requestStep A.x A.P (P865.reqs c) A.m n (.afterJump i) := by
  have h := (P865.jump_step hi hr (A.valid hi)).1
  rw [ha] at h
  have hU : A.U i = A.T i + 1 := P1884.jump_U A ⟨hi, ha, .inr hr⟩ hr
  constructor
  · simp only [requestStep, h, Option.getD_some]
  · simp only [requestStep, h, Option.map_some, Option.getD_some]; exact hU

/-- The steps of an operation are cuts. -/
theorem work_cut (hi : (P865.reqs c)[i]? = some r) (ha : r.address = n) (hm : P866.moves r = true) : ∃ t, IsCut c.key.requests n t ∧
    (∀ A : Smp c, A.T i = requestStep A.x A.P (P865.reqs c) A.m n t) ∧
    ((r.isSweep = true ∨ r.isJump = true) → ∃ u, IsCut c.key.requests n u ∧ ∀ A : Smp c, A.U i = requestStep A.x A.P (P865.reqs c) A.m n u) := by
  rcases P1803.moves_cases hm with h1 | h1 | ⟨a, t, rfl⟩
  · cases r <;> simp only [MosaicRequest.isSweep, Bool.false_eq_true] at h1
    obtain rfl := ha
    exact ⟨_, .sweep_first (List.mem_of_getElem? hi), fun A => firstAt_eq hi, fun _ => ⟨_, .sweep_last (List.mem_of_getElem? hi), fun A => lastAt_eq hi⟩⟩
  · exact ⟨_, .before hi ha h1, fun A => (jump_cut hi ha h1 A).1, fun _ => ⟨_, .after hi ha h1, fun A => (jump_cut hi ha h1 A).2⟩⟩
  · obtain rfl := ha
    exact ⟨_, .stop (List.mem_of_getElem? hi), fun A => firstAt_eq hi, by rintro (h | h) <;> cases h⟩

/-- **The heights which an operation gives are least lengths plus 0 or 1.** -/
theorem hgt_low {A0 : Smp c} {k : Fin 4} (h : Reads A0 n i k) (σ : F14.Side) (ω : Ω) (p : PrimaryData Ω) (m : MosaicMarks) : ∃ x ∈ lows p ω c.key.requests m n σ, ∃ δ : ℕ,
    ∀ (j : ℕ) (A : Smp c), A.x = p.finite j ω → A.P = p.scale j → A.m = m → (hgt A n i k σ : ℤ) = x j + δ := by
  obtain ⟨r, h1, h2⟩ := h
  obtain ⟨t, ht, eT, h3⟩ := work_cut h1.1 h1.2.1 h1.2.2.1
  match k, h2 with
  | 0, h2 =>
    obtain ⟨u, hu, eU⟩ := h3 (h2 (.inl rfl)).2.2
    refine ⟨_, .inr ⟨t, u, ht, hu, rfl⟩, 0, ?_⟩
    rintro j ⟨x, P, m', hx, ho⟩ rfl rfl rfl
    simp only [hgt, eT, eU, lowAt]; simp
  | 1, h2 =>
    obtain ⟨u, hu, eU⟩ := h3 (h2 (.inr rfl)).2.2
    refine ⟨_, .inr ⟨u, u, hu, hu, rfl⟩, 1, ?_⟩
    rintro j ⟨x, P, m', hx, ho⟩ rfl rfl rfl
    simp only [hgt, eU, lowAt, low_self]; simp
  | 2, _ =>
    refine ⟨_, .inr ⟨t, t, ht, ht, rfl⟩, 0, ?_⟩
    rintro j ⟨x, P, m', hx, ho⟩ rfl rfl rfl
    simp only [hgt, eT, lowAt, low_self]; simp
  | 3, _ => exact ⟨_, .inl rfl, 0, fun j A _ _ _ => by simp [hgt]⟩

/-- Everything which is known of a place. -/
structure Loc (p : PrimaryData Ω) (ω : Ω) (m : MosaicMarks) (c : FiniteChartCode) (n b : S12.Address) (Q : ℕ → Prop) (e : ℕ → ℕ) (y : Sq) : Prop where
  freq : ∃ᶠ j in atTop, Q j
  isEnd : ∀ᶠ j in atTop, Q j → CEnd c (p.finite j ω) (p.scale j) m b (e j)
  kk : KK p ω c.key.requests m n y
  rim : ∀ᶠ j in atTop, Q j → ∃ q, Rim (p.finite j ω) n q (e j) ∧ (q : ℤ) = y j

section one
variable (Z : Site p ω m c) {Q : ℕ → Prop} {e : ℕ → ℕ} {y : Sq} {o : Option Bool}
include Z

theorem fixed_freq {z : Sq} (hz : KK p ω c.key.requests m n z) {d : ℤ} (h : ∃ᶠ j in atTop, z j = d) : P965.Fixed z := ⟨d, fix_of (Z.good.sharp hz) h⟩

theorem alive_ev (hN : Occurs (P865.reqs c) n) : ∀ᶠ j in atTop, Alive (p.finite j ω) n :=
  (P1647.trace_pos Z.good.env (.inr (.inr hN))).mono fun _ ⟨d, h1, h2⟩ => ⟨⟨d, h1⟩, h2⟩

theorem occ_of (L : Loc p ω m c n b Q e y) : Occurs (P865.reqs c) b := by
  obtain ⟨j, h1, h2, h3, h4⟩ := (L.freq.and_eventually (L.isEnd.and (Z.real.and (place_ev Z)))).exists
  exact plc_occ (h4 h3 _ _ (h2 h1))

/-- **An end of the caller itself.** -/
theorem self_case (L : Loc p ω m c n n Q e y) (hy : Kd p ω c.key.requests m n y o) : Res p ω m c Q e o := by
  have hN := occ_of Z L
  have G := Z.good
  have hal := alive_ev Z hN
  have hn : Here p ω n := hal.mono fun _ h => h.1
  have key := fun {σ ε x} => key G hn (.inr (.inr hN)) rfl hy (σ := σ) (ε := ε) (x := x)
  have eps : ∀ {ε : Bool} {F : ℕ → Prop}, (∃ᶠ j in atTop, F j ∧ (sourceAt (p.finite j ω) n = 0 → ε = false)) → (∀ᶠ j in atTop, sourceAt (p.finite j ω) n = 0) → ε = false :=
    fun h h' => by obtain ⟨j, ⟨-, h1⟩, h2⟩ := (h.and_eventually h').exists; exact h1 h2
  let C : (Fin (P865.reqs c).length × Fin 4 × Bool × Bool) → ℕ → Prop := fun a j => ∃ hj : c.Realized (p.finite j ω) (p.scale j) m, Reads (Z.smp hj) n a.1 a.2.1 ∧
    (hgt (Z.smp hj) n a.1 a.2.1 (if a.2.2.1 then .left else .right) : ℤ) + off (if a.2.2.1 then .left else .right) = edg (p.finite j ω) n (if a.2.2.1 then .left else .right) a.2.2.2 (y j) ∧
    hgt (Z.smp hj) n a.1 a.2.1 (if a.2.2.1 then .left else .right) < sideLen (p.finite j ω) n 0 (if a.2.2.1 then .left else .right) ∧ (sourceAt (p.finite j ω) n = 0 → a.2.2.2 = false)
  have H : ∃ᶠ j in atTop, (Q j ∧ y j = sourceAt (p.finite j ω) n ∧ (P866.freshAt (p.finite j ω) n = some false → Ty c (p.finite j ω) (p.scale j) m (e j) false)) ∨
      (∃ ε : Bool, edg (p.finite j ω) n .left ε (y j) = 0 ∧ (sourceAt (p.finite j ω) n = 0 → ε = false)) ∨ (∃ a, C a j) ∨
      (y j = 0 ∧ Q j ∧ Ty c (p.finite j ω) (p.scale j) m (e j) false) ∨ (y j + 1 = rimLen (p.finite j ω) n ∧ Q j ∧ Ty c (p.finite j ω) (p.scale j) m (e j) true) := by
    refine (L.freq.and_eventually (L.isEnd.and (Z.real.and ((place_ev Z).and (L.rim.and hal))))).mono fun j ⟨h1, h2, h3, h4, h5, h6⟩ => ?_
    obtain ⟨q, hq, hqy⟩ := h5 h1
    obtain ⟨R, T, S, F⟩ := P1649.start_of h6 P1649.caller_valid
    rw [← hqy]
    cases at_zero Z.steady (Z.smp h3) (h4 h3 _ _ (h2 h1)) (P1805.rim_place hq).1 with
    | src h h7 => exact .inl ⟨h1, by rw [F.inj ((F.act _).1 h) hq] at F; exact F.src_eq.symm, h7⟩
    | tgt h =>
      obtain ⟨ε, h7, h8⟩ := spot_tgt F h hq
      exact .inr (.inl ⟨ε, h8, h7⟩)
    | side i k σ h h7 =>
      obtain ⟨ε, h8, h9⟩ := spot F h7 hq
      exact .inr (.inr (.inl ⟨(i, k, σ, ε), h3, h, by rw [← hqy]; exact h9, h7.len, h8⟩))
    | first h h7 => exact .inr (.inr (.inr (.inl ⟨by rw [F.inj hq h]; rfl, h1, h7⟩)))
    | last h h7 =>
      obtain ⟨q', h, h8⟩ := h
      exact .inr (.inr (.inr (.inr ⟨by rw [F.inj hq h]; exact h8, h1, h7⟩)))
  have sL := side_top G hn .left
  rw [frequently_or_distrib, frequently_or_distrib, frequently_or_distrib, frequently_or_distrib] at H
  rcases H with H | H | H | H | H
  · -- the source
    have hx : lowAt (fun j => p.finite j ω) p.scale c.key.requests m n .start .start .left ∈ lows p ω c.key.requests m n .left := .inr ⟨_, _, .start, .start, rfl⟩
    have hF := fixed_freq Z (n := n) (.sub (Edg_kk G hn .left false L.kk) (lows_kk _ hx)) (d := 1) (H.mono fun j hj => by
      rw [start_side]; simp only [Edg, edg, hj.2.1]; simp only [Bool.false_eq_true, ite_false]; ring)
    obtain ⟨-, h1, -, h2⟩ := key (σ := .left) (ε := false) (fun _ => rfl) hx hF
    obtain ⟨-, rfl⟩ | ⟨h2, -⟩ := h2
    · exact (H.and_eventually h1).mono fun j hj => ⟨hj.1.1, hj.1.2.2 hj.2.2⟩
    · cases h2
  · -- the target
    exfalso
    obtain ⟨ε, H⟩ := freq_ex H
    have hF := fixed_freq Z (n := n) (.sub (Edg_kk G hn .left ε L.kk) (.const n 0)) (d := 0) (H.mono fun j hj => by simp only [Edg, hj.1]; simp)
    obtain ⟨h1, -⟩ := key (eps H) (.inl rfl) hF
    obtain ⟨j, h2, h3⟩ := (h1.and (sL 1)).exists
    omega
  · -- a slot of a side
    exfalso
    obtain ⟨⟨i, k, σ, ε⟩, H⟩ := freq_ex H
    obtain ⟨j0, hj0, h0, -⟩ := H.exists
    dsimp only at h0
    obtain ⟨x, hx, δ, hδ⟩ := hgt_low h0 (if σ then .left else .right) ω p m
    have hF := fixed_freq Z (n := n) (.sub (Edg_kk G hn (if σ then .left else .right) ε L.kk) (lows_kk _ hx)) (d := δ + off (if σ then .left else .right)) (H.mono fun j ⟨hj, _, h2, _⟩ => by
      have h3 := hδ j (Z.smp hj) rfl rfl rfl
      dsimp only at h2
      simp only [Edg, ← h2]; omega)
    obtain ⟨h1, -⟩ := key (eps (F := fun _ => True) (H.mono fun j ⟨hj, _, _, _, h4⟩ => ⟨trivial, h4⟩)) hx hF
    obtain ⟨j, ⟨hj, -, -, h4, -⟩, h5⟩ := (H.and_eventually h1).exists
    have h3 := hδ j (Z.smp hj) rfl rfl rfl
    dsimp only at h4
    omega
  · match o, hy with
    | some false, _ => exact H.mono fun j hj => hj.2
    | some true, ⟨q, hq⟩ =>
      obtain ⟨j, h1, h2, h3⟩ := (H.and_eventually (hq.and (G.rim_top hn (q + 2)))).exists
      have := h1.1; omega
    | none, ⟨_, h, _⟩ =>
      obtain ⟨j, h1, h2⟩ := (H.and_eventually (h.eventually_gt_atTop 0)).exists
      have := h1.1; omega
  · match o, hy with
    | some true, _ => exact H.mono fun j hj => hj.2
    | some false, ⟨q, hq⟩ =>
      obtain ⟨j, h1, h2, h3⟩ := (H.and_eventually (hq.and (G.rim_top hn (q + 2)))).exists
      have := h1.1; omega
    | none, ⟨_, _, h⟩ =>
      obtain ⟨j, h1, h2⟩ := (H.and_eventually (h.eventually_gt_atTop 1)).exists
      have := h1.1; omega

/-- **From a caller to its child.** -/
theorem kid_case (hu : Under (child n u) b) (L : Loc p ω m c n b Q e y) (hy : Kd p ω c.key.requests m n y o)
    (ih : ∀ {Q' : ℕ → Prop} {y' : Sq} {o' : Option Bool}, Loc p ω m c (child n u) b Q' e y' → Kd p ω c.key.requests m (child n u) y' o' → Res p ω m c Q' e o') : Res p ω m c Q e o := by
  have hB := occ_of Z L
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
    rimLen (p.finite j ω) (child n u) = xT (if a.1 then .left else .right) j - xU (if a.1 then .left else .right) j - 2 ∧
    Edg p ω n (if a.1 then .left else .right) a.2 y j - off (if a.1 then .left else .right) < sideLen (p.finite j ω) n 0 (if a.1 then .left else .right) ∧
    (sourceAt (p.finite j ω) n = 0 → a.2 = false)
  -- what one sample gives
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
    have k8 := k1.len
    change rimLen (p.finite j ω) _ = (sideLen (p.finite j ω) n _ _ : ℤ) - (sideLen (p.finite j ω) n _ _ : ℤ) - 2 at k4
    change _ = if σ then (sideLen (p.finite j ω) n _ .left : ℤ) - 1 - g else g - (sideLen (p.finite j ω) n _ .right : ℤ) - 2 at k5
    change g < sideLen (p.finite j ω) n 0 _ at k8
    change (g : ℤ) + _ = edg (p.finite j ω) n _ ε q at k7
    rw [eT, eU] at k4
    rw [eT, eU] at k5
    rw [hqy] at k7
    refine ⟨k0, (σ, ε), ⟨q', k2, k3, ?_⟩, k4, ?_, k6⟩
    · cases σ
      · simp only [Bool.false_eq_true, ite_false, off] at k5 k7 ⊢; simp only [Edg, ← k7]; omega
      · simp only [ite_true, off] at k5 k7 ⊢; simp only [Edg, ← k7]; omega
    · simp only [Edg, ← k7]; omega
  obtain ⟨j1, h1, h2⟩ := (L.freq.and_eventually low).exists
  have hb := (h2 h1).1
  -- the child is seen from the caller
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
  have key := fun {σ ε x} => key G hn (.inr (.inr hN)) rfl hy (σ := σ) (ε := ε) (x := x)
  have rim := rim_ev G.line.ready hn
  obtain ⟨⟨σ, ε⟩, H⟩ := freq_ex (P := fun a j => Q j ∧ F a j) ((L.freq.and_eventually low).mono fun j hj => by obtain ⟨-, a, ha⟩ := hj.2 hj.1; exact ⟨a, hj.1, ha⟩)
  have hε : (∀ᶠ j in atTop, sourceAt (p.finite j ω) n = 0) → ε = false := fun h' => by
    obtain ⟨j, h1, h2⟩ := (H.and_eventually h').exists; exact h1.2.2.2.2 h2
  have kE := fun σ => Edg_kk G hn σ ε L.kk
  -- the new place
  let y' : Sq := if σ then fun j => xT .left j - Edg p ω n .left ε y j else fun j => Edg p ω n .right ε y j - xU .right j - 2
  have ky : KK p ω c.key.requests m n y' := by
    cases σ
    · exact ((kE .right).sub (lows_kk _ (lU _))).sub (.const n 2)
    · exact Seen.sub (lows_kk _ (lT _)) (kE .left)
  have L' : Loc p ω m c (child n u) b (fun j => Q j ∧ F (σ, ε) j) e y' := by
    refine ⟨H, L.isEnd.mono fun j hj h => hj h.1, up ky, .of_forall fun j ⟨_, ⟨q, h1, _, h3⟩, _⟩ => ⟨q, h1, h3.trans ?_⟩⟩
    cases σ <;> rfl
  have kR : KK p ω c.key.requests m (child n u) fun j => rimLen (p.finite j ω) (child n u) - y' j := .sub (seen_rim G.env.set hk) (up ky)
  -- far from both
  have deep : ¬ P965.Fixed y' → ¬ P965.Fixed (fun j => rimLen (p.finite j ω) (child n u) - y' j) → False := fun h1 h2 => by
    have pos : ∀ j, F (σ, ε) j → 0 ≤ y' j ∧ y' j < rimLen (p.finite j ω) (child n u) := fun j ⟨⟨q, _, h4, h5⟩, _⟩ => by
      have : (q : ℤ) = y' j := h5.trans (by cases σ <;> rfl)
      omega
    exact ih (o' := none) L' ⟨.up G.line.ready P ky, top_of_sharp (G.sharp (up ky)) h1 H (.of_forall fun j h => (pos j h.2).1),
      top_of_sharp (G.sharp kR) h2 H (.of_forall fun j h => by have := (pos j h.2).2; omega)⟩
  -- the end of the child in terms of the caller
  have back : P965.Fixed (fun j => rimLen (p.finite j ω) (child n u) - y' j) → P965.Fixed fun j => xT (if σ then .left else .right) j - xU (if σ then .left else .right) j - 2 - y' j :=
    fun ⟨d, hd⟩ => fixed_freq Z (n := n) (((lows_kk _ (lT _)).sub (lows_kk _ (lU _))).sub (.const n 2) |>.sub ky) (d := d) ((H.and_eventually hd).mono fun j ⟨⟨_, _, h1, _⟩, h2⟩ => by
      dsimp only at h1 h2; rw [← h1]; exact h2)
  cases σ with
  | true =>
    by_cases f1 : P965.Fixed y'
    · obtain ⟨h1, h2, h3, h4⟩ := key (σ := .left) hε (lT .left) (by obtain ⟨d, hd⟩ := f1; exact ⟨-d, hd.mono fun j hj => by simp only [y', ite_true] at hj; linarith⟩)
      obtain ⟨-, rfl⟩ | ⟨h4, -⟩ := h4
      swap
      · cases h4
      obtain ⟨q, hq⟩ := hy
      have e1 : ∀ᶠ j in atTop, y' j = q - 1 := by
        filter_upwards [h1, h2, hq] with j r1 r2 r3
        simp only [y', ite_true, r1, Edg, edg, r2.1, r3, h3]; simp; ring
      have q1 : 1 ≤ q := by
        obtain ⟨j, ⟨-, ⟨q0, -, -, h5⟩, -⟩, h6⟩ := (H.and_eventually e1).exists
        have : (q0 : ℤ) = y' j := h5
        omega
      exact (ih (o' := some false) L' ⟨q - 1, e1.mono fun j hj => by omega⟩).mono fun j h => h.1
    · refine (deep f1 fun h => ?_).elim
      obtain ⟨d, hd⟩ := back h
      obtain ⟨h1, -⟩ := key (σ := .left) hε (lU .left) ⟨d + 2, hd.mono fun j hj => by simp only [y', ite_true] at hj; linarith⟩
      obtain ⟨j, ⟨-, ⟨q0, -, h4, h5⟩, h6, h7, -⟩, h8⟩ := (H.and_eventually h1).exists
      simp only [ite_true, off] at h5 h6 h7
      omega
  | false =>
    by_cases f2 : P965.Fixed fun j => rimLen (p.finite j ω) (child n u) - y' j
    · obtain ⟨d, hd⟩ := back f2
      obtain ⟨h1, h2, h3, h4⟩ := key (σ := .right) hε (lT .right) ⟨-d, hd.mono fun j hj => by simp only [y', Bool.false_eq_true, ite_false] at hj; linarith⟩
      obtain ⟨h4, -⟩ | ⟨-, rfl⟩ := h4
      · cases h4
      obtain ⟨q, hq⟩ := hy
      have e1 : ∃ᶠ j in atTop, rimLen (p.finite j ω) (child n u) - y' j = 1 + q := by
        refine (H.and_eventually (h1.and (h2.and (hq.and rim)))).mono fun j ⟨⟨_, _, k1, _⟩, r1, r2, r3, r4⟩ => ?_
        simp only [Bool.false_eq_true, ite_false] at k1
        rw [k1]
        simp only [y', Bool.false_eq_true, ite_false, r1, Edg, edg, r2.1, h3]; simp; omega
      exact (ih (o' := some true) L' ⟨q, (fix_of (G.sharp kR) e1).mono fun j hj => by omega⟩).mono fun j h => h.1
    · refine (deep (fun h => ?_) f2).elim
      obtain ⟨d, hd⟩ := h
      obtain ⟨h1, -⟩ := key (σ := .right) hε (lU .right) ⟨d + 2, hd.mono fun j hj => by simp only [y', Bool.false_eq_true, ite_false] at hj; linarith⟩
      obtain ⟨j, ⟨-, ⟨q0, -, h4, h5⟩, h6, h7, -⟩, h8⟩ := (H.and_eventually h1).exists
      simp only [Bool.false_eq_true, ite_false, off] at h5 h6 h7
      omega

/-- **All three clauses.** -/
theorem main (hu : Under n b) (L : Loc p ω m c n b Q e y) (hy : Kd p ω c.key.requests m n y o) : Res p ω m c Q e o := by
  unfold Under at hu
  induction hu using Relation.ReflTransGen.head_induction_on generalizing Q y o with
  | refl => exact self_case Z L hy
  | head h1 h2 ih =>
    obtain ⟨u, rfl⟩ := h1
    exact kid_case Z h2 L hy fun L' hy' => ih L' hy'

theorem here_of (hu : Under n b) (hQ : ∃ᶠ j in atTop, Q j) (hE : ∀ᶠ j in atTop, Q j → CEnd c (p.finite j ω) (p.scale j) m b (e j)) : Here p ω n := by
  obtain ⟨j, h1, h2, h3, h4⟩ := (hQ.and_eventually (hE.and (Z.real.and (place_ev Z)))).exists
  exact (alive_ev Z ((plc_occ (h4 h3 _ _ (h2 h1))).up hu)).mono fun _ h => h.1
end one

/-- **`P1885.Gap4`.** -/
theorem Gap4_of : CriticalFK.P1885.Gap4 := by
  intro Ω _ p ω m c Z
  refine ⟨fun n b Q e hu hQ hE q hq => ?_, fun n b Q e hu hQ hE q hq => ?_, fun n b Q e hu hQ hE y hy ha hq h1 h2 => ?_⟩
  · exact main Z (o := some false) (y := fun _ => q) hu ⟨hQ, hE, .const n q, hq.mono fun j hj h => ⟨q, hj h, rfl⟩⟩ ⟨q, .of_forall fun _ => rfl⟩
  · have hn := here_of Z hu hQ hE
    refine main Z (o := some true) (y := fun j => rimLen (p.finite j ω) n - (1 + q)) hu ⟨hQ, hE, .sub (seen_rim Z.good.env.set hn) (.const n _), hq.mono fun j hj h => ?_⟩
      ⟨q, .of_forall fun _ => by ring⟩
    obtain ⟨r, h1, h2⟩ := hj h
    exact ⟨r, h1, by omega⟩
  · exact main Z (o := none) hu ⟨hQ, hE, hy, hq⟩ ⟨ha, h1, h2⟩

end CriticalFK.P1935
#print axioms CriticalFK.P1935.Gap4_of
