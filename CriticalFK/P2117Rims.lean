import CriticalFK.P2116Source

/-! P2117: rims whose place 0 is counted as their last place (`RimT`): the created labels of a slice which are read backwards from the root of a disk (red rim, rim of the disk inside a ring). From such a rim to the first frame
(`RimT.base`); what every caller sees of labels which are known at one caller (`seen_base`, `seen_rim`). -/
noncomputable section
open Set Filter Topology
open scoped Classical
namespace CriticalFK.P2117
open I01 P965 P1649 P873 P2116
open P2115 (Settles World Ctx kid Cross Pass Below nested)
open P2116.Sweep (Clean)
open P1989 (rim_inj rim_val rim_len rim_nonneg rim_ex rim_bd)

variable {W : World} {a n : W.ι → S12.Address} {t u : W.ι → ℕ} {N : W.ι → ℕ → ℤ → Prop}

/-- **Numbers on the rim of the caller n**, where the place 0 has the offset of the place R behind the last one. -/
structure RimT (W : World) (N : W.ι → ℕ → ℤ → Prop) (n : W.ι → S12.Address) (L : List (W.ι → S12.Address)) (ρ : ℤ) : Prop where
  dir : ρ = 1 ∨ ρ = -1
  cal : W.Cal n
  line : BLine W (n :: L)
  old : ∀ᶠ j in W.F, ∀ v d, N j v d → Lies (W.x j) (n j) v → ∃ p, Rim (W.x j) (n j) p v
  arcs : ∃ B, Arcs W.F {y | W.RP n y} (Off W L B) ρ (fun _ => 1) (fun j => rimLen (W.x j) (n j)) (Rr W N n) ∧
    Arcs W.F {y | W.RP n y} (Off W L fun j => B j + ρ * rimLen (W.x j) (n j)) ρ (fun _ => 0) (fun _ => 1) (Rr W N n)

/-- Offsets on the whole rim, with the perimeter of n among them. -/
theorem RimT.three (C : Ctx W) {L} {ρ : ℤ} (H : RimT W N n L ρ) : ∃ B, Arcs W.F {y | W.RP n y} (Off W (n :: L) B) ρ (fun _ => 0) (fun j => rimLen (W.x j) (n j)) (Rr W N n) ∧
    Arcs W.F {y | W.RP n y} (Off W (n :: L) fun j => B j + ρ * rimLen (W.x j) (n j)) ρ (fun _ => 0) (fun j => rimLen (W.x j) (n j)) (Rr W N n) ∧
    Arcs W.F {y | W.RP n y} (Off W (n :: L) fun j => B j - ρ * rimLen (W.x j) (n j)) ρ (fun _ => 1) (fun j => rimLen (W.x j) (n j)) (Rr W N n) := by
  obtain ⟨B, a, b⟩ := H.arcs
  have hN := H.line.notMem
  have M := marks_rp C H.cal
  have hR : W.RP n fun j => rimLen (W.x j) (n j) := C.rp_full H.cal
  have ρ1 : |ρ| ≤ 1 := by rcases H.dir with h | h <;> rw [h] <;> norm_num
  have ρ2 : |(-ρ)| ≤ 1 := by rwa [abs_neg]
  have z1 : |(0 : ℤ)| ≤ 1 := by norm_num
  have g : ∀ {𝒱}, Arcs W.F {y | W.RP n y} 𝒱 ρ (fun _ => 1) (fun j => rimLen (W.x j) (n j)) (Rr W N n) → Arcs W.F {y | W.RP n y} 𝒱 ρ (fun _ => 0) (fun _ => 1) (Rr W N n) →
      Arcs W.F {y | W.RP n y} 𝒱 ρ (fun _ => 0) (fun j => rimLen (W.x j) (n j)) (Rr W N n) := fun {𝒱} h1 h2 => by
    rcases C.rp_lt H.cal (C.rp_const H.cal 0) hR with q | q
    · exact h2.glue h1 (q.mono fun j h => ⟨by norm_num, by omega⟩)
    · exact .none (q.mono fun j h y d h1 h2 => by omega)
  refine ⟨B, g (a.mono fun V hV => ?_) (b.mono fun V hV => ?_), g (a.mono fun V hV => ?_) (b.mono fun V hV => ?_), a.mono fun V hV => ?_⟩
  · exact Off.cons hN hV z1 (.of_forall fun j => by ring)
  · exact Off.cons hN hV ρ1 (.of_forall fun j => by ring)
  · exact Off.cons hN hV ρ2 (.of_forall fun j => by ring)
  · exact Off.cons hN hV z1 (.of_forall fun j => by ring)
  · exact Off.cons hN hV ρ1 (.of_forall fun j => by ring)

/-- **From the rim to the first frame**, as in `RimS.base`. -/
theorem RimT.base (C : Ctx W) (Z : Free W) {L} {ρ : ℤ} (H : RimT W N n L ρ) (hn : W.Rd n) :
    ∃ 𝒱, Base W N n (fun _ => 0) 𝒱 ρ (fun _ => 1) ∧ ∀ s, ∃ B, ∀ V ∈ 𝒱 s, V ∈ Off W (n :: L) B := by
  obtain ⟨B, a, am, ap⟩ := H.three C
  have hk := C.caller n hn
  have h0 := C.start n hn
  have M := marks_rp C hk
  have Fr := C.first hn
  have hT := C.rp_tgt hn
  have hS := C.rp_src hn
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
        · exact Off.shift hV (.of_forall fun j => by simp only [Bs, sg]; ring)
        · filter_upwards [ln'] with j h; omega
        · filter_upwards [ln', key] with j h k y d h1 h2 using (k y _ (by omega) (by omega) d).1 h1 (by omega) (.inl (by ring))
      | right =>
        refine Arcs.glue (β := fun j => rimLen (W.x j) (n j) - targetAt (W.x j) (n j) - 1)
          (((a.clamp M hT hR (b.mono fun j h => ⟨h.1, le_rfl⟩)).slide (c := fun j => targetAt (W.x j) (n j) + 1) (M' _) M kR (fun V hV => ?_) ?_ ?_).congrK (by simp [sg]))
          (((am.clamp M (C.rp_const hk 0) (C.rp_add hS 1) (b.mono fun j h => ⟨le_rfl, by omega⟩)).slide (c := fun j => targetAt (W.x j) (n j) + 1 - rimLen (W.x j) (n j)) (M' _) M (fun y hy hb => ?_) (fun V hV => ?_) ?_ ?_).congrK (by simp [sg])) ?_
        · exact Off.shift hV (.of_forall fun j => by simp only [Bs, sg]; ring)
        · filter_upwards with j; omega
        · filter_upwards [ln', key] with j h k y d h1 h2 using (k y _ (by omega) (by omega) d).2 h1 (by omega) (.inl (by ring))
        · refine C.hp_congr (C.hp_right' hn hy ?_) (.of_forall fun j => by ring)
          filter_upwards [hb, q] with j h1 h2; omega
        · exact Off.shift hV (.of_forall fun j => by simp only [Bs, sg]; ring)
        · filter_upwards [ln'] with j h; omega
        · filter_upwards [ln', key] with j h k y d h1 h2 using (k y _ (by omega) (by omega) d).2 (by omega) (by omega) (.inr (by ring))
        · filter_upwards [ln'] with j h; omega
    · have ne : ∀ᶠ j in W.F, targetAt (W.x j) (n j) < sourceAt (W.x j) (n j) := (ln.and q).mono fun j h => by omega
      have ln' := (ln.and (b.and ne)).mono fun j h => (show _ ∧ _ from ⟨h.1.resolve_left fun k => by omega, h.2.1⟩)
      cases s with
      | left =>
        refine Arcs.glue (β := fun j => targetAt (W.x j) (n j))
          ((a.clamp M (C.rp_const hk 0) (C.rp_add hT 1) (b.mono fun j h => ⟨le_rfl, by omega⟩)).flip (c := fun j => targetAt (W.x j) (n j) - 1) (M' _) M kL (fun V hV => ?_) (by simp [sg]) ?_ ?_)
          ((ap.clamp M hS hR ((b.and ne).mono fun j h => ⟨by omega, le_rfl⟩)).flip (c := fun j => rimLen (W.x j) (n j) + targetAt (W.x j) (n j) - 1) (M' _) M (fun y hy hb => ?_) (fun V hV => ?_) (by simp [sg]) ?_ ?_) ?_
        · exact Off.shift hV (.of_forall fun j => by simp only [Bs, sg]; ring)
        · filter_upwards with j; omega
        · filter_upwards [ln', key] with j h k y d h1 h2 using (k y _ (by omega) (by omega) d).1 h1 (by omega) (.inl (by ring))
        · exact C.hp_left' hn hy ((hb.and ne).mono fun j h => ⟨by omega, h.1.2⟩)
        · exact Off.shift hV (.of_forall fun j => by simp only [Bs, sg]; ring)
        · filter_upwards [ln'] with j h; omega
        · filter_upwards [ln', key] with j h k y d h1 h2 using (k y _ (by omega) (by omega) d).1 (by omega) (by omega) (.inr (by ring))
        · filter_upwards [ln'] with j h; omega
      | right =>
        refine ((a.clamp M hT (C.rp_add hS 1) (b.mono fun j h => ⟨h.1, by omega⟩)).slide (c := fun j => targetAt (W.x j) (n j) + 1) (M' _) M (fun y hy hb => kR y hy ?_) (fun V hV => ?_) ?_ ?_).congrK (by simp [sg])
        · filter_upwards [hb, b] with j h1 h2; omega
        · exact Off.shift hV (.of_forall fun j => by simp only [Bs, sg]; ring)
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


/-- **What the callers see** of numbered labels: nothing, or arcs. -/
structure Seen (W : World) (N : W.ι → ℕ → ℤ → Prop) (ρ : ℤ) : Prop where
  rd : ∀ n, W.Rd n → Clean W N n ∨ ∃ t 𝒱 e, Base W N n t 𝒱 ρ e
  whole : ∀ n, W.Cal n → ¬ W.Rd n → Clean W N n ∨ ∃ L, RimS W N n L ρ ∨ RimT W N n L ρ

theorem clean_out (C : Ctx W) (hn : W.Cal n) (h : ∀ᶠ j in W.F, ∀ v d, N j v d → ¬ Lies (W.x j) (n j) v) : Clean W N n := by
  filter_upwards [h, C.known n hn] with j h ⟨c, hc⟩ v d h1
  refine ⟨fun l h2 => h v d h1 ?_, fun p h2 => h v d h1 h2.lies⟩
  obtain ⟨z, hz, h3⟩ := h2
  obtain ⟨e, -, he⟩ := P1312.mem_boundary.1 h3
  exact ⟨_, P872.st_sub hc l ⟨z, hz, ⟨e, rfl⟩⟩, he⟩

/-- Labels inside of a which are not on its rim are on no boundary above. -/
theorem above (C : Ctx W) (B : Below W n a) (li : ∀ᶠ j in W.F, ∀ v d, N j v d → Lies (W.x j) (a j) v) (nr : ∀ᶠ j in W.F, ∀ v d, N j v d → ∀ p, ¬ Rim (W.x j) (a j) p v) :
    (∀ᶠ j in W.F, ∀ v d, N j v d → ∀ p, ¬ Rim (W.x j) (n j) p v) ∧ (n ≠ a → Clean W N n) := by
  induction B with
  | refl _ => exact ⟨nr, fun h => absurd rfl h⟩
  | @head n s a h1 h2 h3 ih =>
    have ih := (ih li nr).1
    have lk : ∀ᶠ j in W.F, ∀ v d, N j v d → Lies (W.x j) (P2115.kid n s j) v := by
      have : ∀ᶠ j in W.F, ∀ v, Lies (W.x j) (a j) v → Lies (W.x j) (P2115.kid n s j) v := (h3.darts C).mono fun j h v ⟨d, h4, h5⟩ => ⟨d, h h4, h5⟩
      filter_upwards [this, li] with j h h' v d h4 using h v (h' v d h4)
    have key : ∀ᶠ j in W.F, ∀ v d, N j v d → ∀ l, ¬ Bd (W.x j) (n j) l v := by
      rcases C.cross h1 h2 with K | ⟨t1, t2, σ, _, _, K, _⟩
      · filter_upwards [K, lk] with j k k' v d h4 l using k l v (k' v d h4)
      · filter_upwards [K, lk, ih] with j k k' k'' v d h4 l h5
        obtain ⟨q1, q2⟩ := k.lies v (k' v d h4)
        by_cases hl : l ≤ t1 j
        · obtain ⟨p, hp⟩ := (q1 l hl h5).2; exact k'' v d h4 p hp
        · exact q2 l (not_le.1 hl) h5
    have r : ∀ᶠ j in W.F, ∀ v d, N j v d → ∀ p, ¬ Rim (W.x j) (n j) p v := key.mono fun j h v d h4 p h5 => h v d h4 0 (rim_bd h5)
    exact ⟨r, fun _ => (key.and r).mono fun j h v d h4 => ⟨h.1 v d h4, h.2 v d h4⟩⟩

theorem clean_apart (C : Ctx W) (hn : W.Cal n) (li : ∀ᶠ j in W.F, ∀ v d, N j v d → Lies (W.x j) (a j) v)
    (B : ∀ᶠ j in W.F, Disjoint (nameDarts (W.x j) (a j)) (nameDarts (W.x j) (n j))) : Clean W N n := by
  refine clean_out C hn ?_
  filter_upwards [B, li] with j h1 h2 v d h3 ⟨e, h4, h5⟩
  obtain ⟨e', h6, h7⟩ := h2 v d h3
  exact Set.disjoint_left.1 h1 h6 (P656.sideNumber_injective (h7.trans h5.symm) ▸ h4)

/-- Below the children of a reader. -/
theorem below_base (C : Ctx W) (Z : Free W) {𝒱 : F14.Side → Set (W.ι → ℤ)} {ρ : ℤ} {e : F14.Side → ℤ} (b : Base W N a t 𝒱 ρ e) {L}
    (hL : L = [] ∨ ∃ L', L = a :: L' ∧ BLine W L) (h𝒱 : ∀ s, ∃ B₀, ∀ V ∈ 𝒱 s, V ∈ Off W L B₀) (B : Below W a n) (hne : n ≠ a) : Clean W N n ∨ ∃ L, RimS W N n L ρ := by
  have hn := B.right
  cases B with
  | refl _ => exact absurd rfl hne
  | head h1 h2 h3 =>
    rcases b.down C h2 hL h𝒱 with h | h
    · exact .inl (clean_out C hn (none_below C h3 h))
    · exact (rim_below C Z h3 h).imp_left (clean_out C hn)

/-- **Labels which are arcs at one reader.** -/
theorem seen_base (C : Ctx W) (Z : Free W) {𝒱 : F14.Side → Set (W.ι → ℤ)} {ρ : ℤ} {e : F14.Side → ℤ} (b : Base W N a t 𝒱 ρ e) (h𝒱 : ∀ s, ∃ B₀, ∀ V ∈ 𝒱 s, V ∈ Off W [] B₀)
    (li : ∀ᶠ j in W.F, ∀ v d, N j v d → Lies (W.x j) (a j) v) (nr : ∀ᶠ j in W.F, ∀ v d, N j v d → ∀ p, ¬ Rim (W.x j) (a j) p v) : Seen W N ρ := by
  have key : ∀ n, W.Cal n → n = a ∨ Clean W N n ∨ ∃ L, RimS W N n L ρ := fun n hn => by
    by_cases hne : n = a
    · exact .inl hne
    refine .inr ?_
    rcases nested C (C.caller a b.rd) hn with B | B | B
    · exact .inl ((above C B li nr).2 hne)
    · exact below_base C Z b (.inl rfl) h𝒱 B hne
    · exact .inl (clean_apart C hn li B)
  refine ⟨fun n hn => ?_, fun n hn hr => ?_⟩
  · rcases key n (C.caller n hn) with rfl | h | ⟨L, h⟩
    · exact .inr ⟨_, _, _, b⟩
    · exact .inl h
    · obtain ⟨𝒱, b, -⟩ := h.base C Z hn; exact .inr ⟨_, _, _, b⟩
  · rcases key n hn with rfl | h | ⟨L, h⟩
    · exact absurd b.rd hr
    · exact .inl h
    · exact .inr ⟨L, .inl h⟩

/-- **Labels which are arcs of one rim.** -/
theorem seen_rim (C : Ctx W) (Z : Free W) {L} {ρ : ℤ} (H : RimS W N a L ρ ∨ RimT W N a L ρ) (li : ∀ᶠ j in W.F, ∀ v d, N j v d → Lies (W.x j) (a j) v)
    (up : ∀ n, Below W n a → n ≠ a → Clean W N n) : Seen W N ρ := by
  have ha : W.Cal a := H.elim (fun h => h.cal) fun h => h.cal
  have hl : BLine W (a :: L) := H.elim (fun h => h.line) fun h => h.line
  have hb : W.Rd a → ∃ 𝒱, Base W N a (fun _ => 0) 𝒱 ρ (fun _ => 1) ∧ ∀ s, ∃ B, ∀ V ∈ 𝒱 s, V ∈ Off W (a :: L) B := fun h => H.elim (fun H => H.base C Z h) fun H => H.base C Z h
  have key : ∀ n, W.Cal n → n = a ∨ Clean W N n ∨ ∃ L, RimS W N n L ρ := fun n hn => by
    by_cases hne : n = a
    · exact .inl hne
    refine .inr ?_
    rcases nested C ha hn with B | B | B
    · exact .inl (up n B hne)
    · have hr : W.Rd a := by
        cases B with
        | refl _ => exact absurd rfl hne
        | head h1 _ _ => exact h1
      obtain ⟨𝒱, b, h𝒱⟩ := hb hr
      exact below_base C Z b (.inr ⟨L, rfl, hl⟩) h𝒱 B hne
    · exact .inl (clean_apart C hn li B)
  refine ⟨fun n hn => ?_, fun n hn hr => ?_⟩
  · rcases key n (C.caller n hn) with rfl | h | ⟨L, h⟩
    · obtain ⟨𝒱, b, -⟩ := hb hn; exact .inr ⟨_, _, _, b⟩
    · exact .inl h
    · obtain ⟨𝒱, b, -⟩ := h.base C Z hn; exact .inr ⟨_, _, _, b⟩
  · rcases key n hn with rfl | h | ⟨L, h⟩
    · exact .inr ⟨L, H⟩
    · exact .inl h
    · exact .inr ⟨L, .inl h⟩

end CriticalFK.P2117
#print axioms CriticalFK.P2117.seen_rim
#print axioms CriticalFK.P2117.seen_base
