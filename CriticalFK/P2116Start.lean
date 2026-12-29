import CriticalFK.P2116Rim

/-! P2116: from the rim of a reader to the two sides of its first frame (`RimS.base`), and all callers below a reader (`below`). -/
noncomputable section
open Set Filter Topology
open scoped Classical
namespace CriticalFK.P2116
open I01 P965 P1649
open P2115 (Settles World Ctx kid Cross Pass Below)
open P1989 (rim_inj rim_val rim_len rim_nonneg rim_ex rim_bd)

variable {W : World} {n : W.ι → S12.Address} {t u : W.ι → ℕ} {s : F14.Side} {N : W.ι → ℕ → ℤ → Prop}

theorem Off.diff {L} {B V V' : W.ι → ℤ} (h : V ∈ Off W L B) (h' : V' ∈ Off W L B) : ∃ g, (∀ a, |g a| ≤ 2) ∧ ∀ᶠ j in W.F, V j - V' j = rs W L g j := by
  obtain ⟨g, h1, h2⟩ := h; obtain ⟨g', h1', h2'⟩ := h'
  refine ⟨fun a => 1 * g a + (-1) * g' a, fun a => ?_, (h2.and h2').mono fun j h => ?_⟩
  · have a1 := abs_le.1 (h1 a); have a2 := abs_le.1 (h1' a); exact abs_le.2 ⟨by linarith, by linarith⟩
  · rw [rs_comb]; linarith [h.1, h.2]

theorem Off.same (Z : Free W) {L} (hL : BLine W L) {B V V' : W.ι → ℤ} (h : V ∈ Off W L B) (h' : V' ∈ Off W L B) : Settles W.F fun j => V j = V' j := by
  obtain ⟨g, h1, h2⟩ := Off.diff h h'
  exact (Z.line L hL g fun a => (h1 a).trans (by norm_num)).congr (h2.mono fun j h => by rw [← h]; exact sub_eq_zero.symm)

/-- **From the rim to the first frame.** -/
theorem RimS.base (C : Ctx W) (Z : Free W) {L} {ρ : ℤ} (H : RimS W N n L ρ) (hn : W.Rd n) :
    ∃ 𝒱, Base W N n (fun _ => 0) 𝒱 ρ (fun _ => 1) ∧ ∀ s, ∃ B, ∀ V ∈ 𝒱 s, V ∈ Off W (n :: L) B := by
  obtain ⟨B, a⟩ := H.arcs
  have hk := C.caller n hn
  have h0 := C.start n hn
  have M := marks_rp C hk
  have Fr := C.first hn
  have hT := C.rp_tgt hn
  have hS := C.rp_src hn
  have hN := H.line.notMem
  have hR : W.RP n fun j => rimLen (W.x j) (n j) := C.rp_full hk
  have b : ∀ᶠ j in W.F, 0 ≤ targetAt (W.x j) (n j) ∧ targetAt (W.x j) (n j) < rimLen (W.x j) (n j) ∧ 0 ≤ sourceAt (W.x j) (n j) ∧ sourceAt (W.x j) (n j) < rimLen (W.x j) (n j) := C.bounds hn
  let Bs : F14.Side → W.ι → ℤ := fun s j => B j + ρ * (targetAt (W.x j) (n j) + sg s)
  have ρ1 : |ρ| ≤ 1 := by rcases H.dir with h | h <;> rw [h] <;> norm_num
  have ρ2 : |(-ρ)| ≤ 1 := by rwa [abs_neg]
  have z1 : |(0 : ℤ)| ≤ 1 := by norm_num
  -- the lengths of the sides
  have ln : ∀ᶠ j in W.F, (sourceAt (W.x j) (n j) < targetAt (W.x j) (n j) ∧ len W n (fun _ => 0) .left j = targetAt (W.x j) (n j) - sourceAt (W.x j) (n j) - 1 ∧
        len W n (fun _ => 0) .right j = rimLen (W.x j) (n j) - targetAt (W.x j) (n j) + sourceAt (W.x j) (n j) - 1) ∨
      (targetAt (W.x j) (n j) < sourceAt (W.x j) (n j) ∧ len W n (fun _ => 0) .left j = rimLen (W.x j) (n j) + targetAt (W.x j) (n j) - sourceAt (W.x j) (n j) - 1 ∧
        len W n (fun _ => 0) .right j = sourceAt (W.x j) (n j) - targetAt (W.x j) (n j) - 1) := by
    filter_upwards [Fr] with j ⟨_, R, T, S, F⟩
    have h1 := F.len; have h2 := F.cyc; have h3 := F.hT; have h4 := F.hS
    rw [F.src_eq, F.tgt_eq, F.rim_eq]; simp only [len]; omega
  have M' := fun s => marks_hp (s := s) C hn h0
  -- the four pieces
  have key : ∀ᶠ j in W.F, ∀ (y p : ℤ), 0 ≤ p → p < rimLen (W.x j) (n j) → ∀ d,
      (-1 ≤ y → y ≤ len W n (fun _ => 0) .left j → (y + p = targetAt (W.x j) (n j) - 1 ∨ y + p = rimLen (W.x j) (n j) + targetAt (W.x j) (n j) - 1) → (Rs W N n (fun _ => 0) .left j y d ↔ Rr W N n j p d)) ∧
      (-1 ≤ y → y ≤ len W n (fun _ => 0) .right j → (p = y + targetAt (W.x j) (n j) + 1 ∨ p = y + targetAt (W.x j) (n j) + 1 - rimLen (W.x j) (n j)) → (Rs W N n (fun _ => 0) .right j y d ↔ Rr W N n j p d)) := by
    filter_upwards [Fr] with j ⟨A, R, T, S, F⟩ y p h1 h2 d
    rw [F.rim_eq] at h2
    rw [F.tgt_eq, F.rim_eq]
    exact ⟨fun a1 a2 a3 => (Rr.iff fun v => (start_places A F ⟨h1, h2⟩ v).1 a1 a2 a3).symm, fun a1 a2 a3 => (Rr.iff fun v => (start_places A F ⟨h1, h2⟩ v).2 a1 a2 a3).symm⟩
  have kL : ∀ y ∈ {y | W.RP n y}, (∀ᶠ j in W.F, 0 ≤ y j ∧ y j < targetAt (W.x j) (n j) + 1) → (fun j => (targetAt (W.x j) (n j) - 1) - y j) ∈ {y | W.HP n .left (fun _ => 0) y} := fun y hy hb => by
    rcases C.rp_lt hk hy hT with q | q
    · exact C.hp_left hn hy ((hb.and q).mono fun j h => ⟨h.1.1, h.2⟩)
    · exact C.hp_congr (C.hp_const hn h0 (-1)) ((hb.and q).mono fun j h => by omega)
  have kR : ∀ y ∈ {y | W.RP n y}, (∀ᶠ j in W.F, targetAt (W.x j) (n j) ≤ y j ∧ y j < rimLen (W.x j) (n j)) → (fun j => y j - (targetAt (W.x j) (n j) + 1)) ∈ {y | W.HP n .right (fun _ => 0) y} := fun y hy hb => by
    rcases C.rp_lt hk hT hy with q | q
    · exact C.hp_congr (C.hp_right hn hy ((hb.and q).mono fun j h => ⟨h.2, h.1.2.le⟩)) (.of_forall fun j => by ring)
    · exact C.hp_congr (C.hp_const hn h0 (-1)) ((hb.and q).mono fun j h => by omega)
  have arcs : ∀ s, Arcs W.F {y | W.HP n s (fun _ => 0) y} (Off W (n :: L) (Bs s)) (ρ * sg s) (fun _ => -1) (fun j => len W n (fun _ => 0) s j + 1) (Rs W N n (fun _ => 0) s) := by
    intro s
    rcases C.rp_lt hk hS hT with q | q
    · have ln' := (ln.and (b.and q)).mono fun j h => (show _ ∧ _ from ⟨h.1.resolve_right fun k => by omega, h.2.1⟩)
      cases s with
      | left =>
        refine (a.clamp M hS (C.rp_add hT 1) (b.mono fun j h => ⟨h.2.2.1, by omega⟩)).flip (c := fun j => targetAt (W.x j) (n j) - 1) (M' _) M (fun y hy hb => kL y hy ?_) (fun V hV => ?_) (by simp [sg]) ?_ ?_
        · filter_upwards [hb, b] with j h1 h2; omega
        · exact Off.cons hN hV z1 (.of_forall fun j => by simp only [Bs, sg]; ring)
        · filter_upwards [ln'] with j h; omega
        · filter_upwards [ln', key] with j h k y d h1 h2 using (k y _ (by omega) (by omega) d).1 h1 (by omega) (.inl (by ring))
      | right =>
        refine Arcs.glue (β := fun j => rimLen (W.x j) (n j) - targetAt (W.x j) (n j) - 1)
          (((a.clamp M hT hR (b.mono fun j h => ⟨h.1, le_rfl⟩)).slide (c := fun j => targetAt (W.x j) (n j) + 1) (M' _) M kR (fun V hV => ?_) ?_ ?_).congrK (by simp [sg]))
          (((a.clamp M (C.rp_const hk 0) (C.rp_add hS 1) (b.mono fun j h => ⟨le_rfl, by omega⟩)).slide (c := fun j => targetAt (W.x j) (n j) + 1 - rimLen (W.x j) (n j)) (M' _) M (fun y hy hb => ?_) (fun V hV => ?_) ?_ ?_).congrK (by simp [sg])) ?_
        · exact Off.cons hN hV z1 (.of_forall fun j => by simp only [Bs, sg]; ring)
        · filter_upwards with j; omega
        · filter_upwards [ln', key] with j h k y d h1 h2 using (k y _ (by omega) (by omega) d).2 h1 (by omega) (.inl (by ring))
        · refine C.hp_congr (C.hp_right' hn hy ?_) (.of_forall fun j => by ring)
          filter_upwards [hb, q] with j h1 h2; omega
        · exact Off.cons hN hV ρ2 (.of_forall fun j => by simp only [Bs, sg]; ring)
        · filter_upwards [ln'] with j h; omega
        · filter_upwards [ln', key] with j h k y d h1 h2 using (k y _ (by omega) (by omega) d).2 (by omega) (by omega) (.inr (by ring))
        · filter_upwards [ln'] with j h; omega
    · have ne : ∀ᶠ j in W.F, targetAt (W.x j) (n j) < sourceAt (W.x j) (n j) := (ln.and q).mono fun j h => by omega
      have ln' := (ln.and (b.and ne)).mono fun j h => (show _ ∧ _ from ⟨h.1.resolve_left fun k => by omega, h.2.1⟩)
      cases s with
      | left =>
        refine Arcs.glue (β := fun j => targetAt (W.x j) (n j))
          ((a.clamp M (C.rp_const hk 0) (C.rp_add hT 1) (b.mono fun j h => ⟨le_rfl, by omega⟩)).flip (c := fun j => targetAt (W.x j) (n j) - 1) (M' _) M kL (fun V hV => ?_) (by simp [sg]) ?_ ?_)
          ((a.clamp M hS hR (b.mono fun j h => ⟨h.2.2.1, le_rfl⟩)).flip (c := fun j => rimLen (W.x j) (n j) + targetAt (W.x j) (n j) - 1) (M' _) M (fun y hy hb => ?_) (fun V hV => ?_) (by simp [sg]) ?_ ?_) ?_
        · exact Off.cons hN hV z1 (.of_forall fun j => by simp only [Bs, sg]; ring)
        · filter_upwards with j; omega
        · filter_upwards [ln', key] with j h k y d h1 h2 using (k y _ (by omega) (by omega) d).1 h1 (by omega) (.inl (by ring))
        · exact C.hp_left' hn hy ((hb.and ne).mono fun j h => ⟨by omega, h.1.2⟩)
        · exact Off.cons hN hV ρ1 (.of_forall fun j => by simp only [Bs, sg]; ring)
        · filter_upwards [ln'] with j h; omega
        · filter_upwards [ln', key] with j h k y d h1 h2 using (k y _ (by omega) (by omega) d).1 (by omega) (by omega) (.inr (by ring))
        · filter_upwards [ln'] with j h; omega
      | right =>
        refine ((a.clamp M hT (C.rp_add hS 1) (b.mono fun j h => ⟨h.1, by omega⟩)).slide (c := fun j => targetAt (W.x j) (n j) + 1) (M' _) M (fun y hy hb => kR y hy ?_) (fun V hV => ?_) ?_ ?_).congrK (by simp [sg])
        · filter_upwards [hb, b] with j h1 h2; omega
        · exact Off.cons hN hV z1 (.of_forall fun j => by simp only [Bs, sg]; ring)
        · filter_upwards [ln'] with j h; omega
        · filter_upwards [ln', key] with j h k y d h1 h2 using (k y _ (by omega) (by omega) d).2 h1 (by omega) (.inl (by ring))
  refine ⟨fun s => Off W (n :: L) (Bs s), ⟨hn, h0, H.dir, ?_, fun t' _ => .inl (.of_forall fun _ => Nat.zero_le _), ⟨fun _ => .inr rfl, .left, rfl⟩, arcs, fun s V hV V' hV' => Off.same Z H.line hV hV', ?_⟩, fun s => ⟨_, fun V hV => hV⟩⟩
  · filter_upwards [H.old] with j h1 v d h3 h4
    obtain ⟨p, hp⟩ := h1 v d h3 h4
    exact rim_bd hp
  · intro t' ht' V hV V' hV'
    have hV2 : (fun j => V' j - 2 * ρ) ∈ Off W (n :: L) (Bs .left) := Off.shift hV' (.of_forall fun j => by simp only [Bs, sg]; ring)
    obtain ⟨g, h1, h2⟩ := Off.diff hV hV2
    refine (Z.far n L H.line hn t' ht' (fun a => (-ρ) * g a + 0 * g a) fun a => ?_).congr (h2.mono fun j h => ?_)
    · rw [zero_mul, add_zero, abs_mul]; nlinarith [h1 a, abs_nonneg (g a), abs_nonneg (-ρ)]
    · rw [rs_comb, ← h]
      have sq : ρ * ρ = 1 := by rcases H.dir with h | h <;> rw [h] <;> norm_num
      exact ⟨fun k => by linear_combination k - 2 * sq, fun k => by linear_combination k + 2 * sq⟩

/-- A label of a caller below. -/
theorem none_below (C : Ctx W) {m : W.ι → S12.Address} (B : Below W n m) (h : ∀ᶠ j in W.F, ∀ v d, N j v d → ¬ Lies (W.x j) (n j) v) : ∀ᶠ j in W.F, ∀ v d, N j v d → ¬ Lies (W.x j) (m j) v := by
  induction B with
  | refl _ => exact h
  | @head n s a _ h2 _ ih => exact ih ((h.and (C.known _ h2)).mono fun j h v d h1 h3 => h.1 v d h1 (h3.up h.2))

/-- **The children of a reader**, with offsets in one line. -/
theorem Base.down {𝒱 : F14.Side → Set (W.ι → ℤ)} {ρ : ℤ} {e : F14.Side → ℤ} (C : Ctx W) (B : Base W N n t 𝒱 ρ e) {k : W.ι → ℕ} (hk : W.Cal (P2115.kid n k)) {L}
    (hL : L = [] ∨ ∃ L', L = n :: L' ∧ BLine W L) (h𝒱 : ∀ s, ∃ B₀, ∀ V ∈ 𝒱 s, V ∈ Off W L B₀) :
    (∀ᶠ j in W.F, ∀ v d, N j v d → ¬ Lies (W.x j) (P2115.kid n k j) v) ∨ ∃ L, RimS W N (P2115.kid n k) L ρ := by
  rcases C.cross B.rd hk with K | ⟨t1, t2, σ, h1, h2, K, P⟩
  · refine .inl ?_
    filter_upwards [K, B.old, C.known _ hk] with j a b c v d h1 h2 using a _ v h2 (b v d h1 (h2.up c))
  · obtain ⟨B₀, hB⟩ := h𝒱 σ
    have hl : BLine W (P2115.kid n k :: L) := by
      rcases hL with rfl | ⟨L', rfl, hL⟩
      · exact .one hk
      · exact .cons hL B.rd hk h1 h2 K
    exact (Base.kid C B hk h1 h2 K P hl hB).imp_right fun h => ⟨_, h⟩

/-- **All callers below a child.** -/
theorem rim_below (C : Ctx W) (Z : Free W) {ρ : ℤ} {m : W.ι → S12.Address} (B : Below W n m) : (∃ L, RimS W N n L ρ) →
    (∀ᶠ j in W.F, ∀ v d, N j v d → ¬ Lies (W.x j) (m j) v) ∨ ∃ L, RimS W N m L ρ := by
  induction B with
  | refl _ => exact .inr
  | @head n s a h1 h2 h3 ih =>
    rintro ⟨L, H⟩
    obtain ⟨𝒱, h4, h5⟩ := H.base C Z h1
    rcases h4.down C h2 (.inr ⟨L, rfl, H.line⟩) h5 with h | h
    · exact .inl (none_below C h3 h)
    · exact ih h

end CriticalFK.P2116
