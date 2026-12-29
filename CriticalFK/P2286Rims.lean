import CriticalFK.P2286Sig
import CriticalFK.P2117Source

/-! P2286: the arcs of `P2116`, `P2117` with offsets which are numbers of the class of the caller (`Nums`, `RimK`, `SeenK`). From a reader to a child (`kid_nums`), from a rim to the first frame (`RimK.base`), all callers (`seen_base`, `seen_rim`). -/
noncomputable section
open Set Filter Topology
open scoped Classical
namespace CriticalFK.P2286
open I01 P965 P1649 P2116
open P2115 (Settles World Ctx kid Cross Pass Below nested)
open P2116.Sweep (Clean)
open P2117 (above clean_out clean_apart)
open P1989 (rim_inj rim_val rim_len rim_nonneg rim_ex rim_bd)

/-- **A class of numbers for every caller**, which contains its marked places and heights; a child knows the numbers of its parent. -/
structure Nums (W : World) (J : (W.ι → S12.Address) → Set (W.ι → ℤ)) : Prop where
  cl : ∀ n, W.Cal n → Cl W.F (J n)
  rp : ∀ n y, W.Cal n → W.RP n y → y ∈ J n
  hp : ∀ n s t y, W.Rd n → W.Cut n t → W.HP n s t y → y ∈ J n
  kid : ∀ n s t1 t2 σ, W.Rd n → W.Cal (kid n s) → W.Cut n t1 → W.Cut n t2 → (∀ᶠ j in W.F, Cross W n s t1 t2 σ j) → J n ⊆ J (P2115.kid n s)

/-- **Arcs on a rim** with offsets in the class. -/
structure RimK (W : World) (J : (W.ι → S12.Address) → Set (W.ι → ℤ)) (N : W.ι → ℕ → ℤ → Prop) (n : W.ι → S12.Address) (ρ : ℤ) : Prop where
  dir : ρ = 1 ∨ ρ = -1
  cal : W.Cal n
  old : ∀ᶠ j in W.F, ∀ v d, N j v d → Lies (W.x j) (n j) v → ∃ p, Rim (W.x j) (n j) p v
  arcs : Arcs W.F {y | W.RP n y} (J n) ρ (fun _ => 0) (fun j => rimLen (W.x j) (n j)) (Rr W N n)

/-- **What the callers see**, with offsets in the class. -/
structure SeenK (W : World) (J : (W.ι → S12.Address) → Set (W.ι → ℤ)) (N : W.ι → ℕ → ℤ → Prop) (ρ : ℤ) : Prop where
  rd : ∀ n, W.Rd n → Clean W N n ∨ ∃ t e, Base W N n t (fun _ => J n) ρ e
  whole : ∀ n, W.Cal n → ¬ W.Rd n → Clean W N n ∨ RimK W J N n ρ

variable {W : World} {J : (W.ι → S12.Address) → Set (W.ι → ℤ)} {a n : W.ι → S12.Address} {t u : W.ι → ℕ} {s : F14.Side} {N : W.ι → ℕ → ℤ → Prop}

/-- **Offsets are in the class** if the labels at marked places have numbers of the class. -/
theorem arcs_told {ι : Type} {F : Filter ι} {K' K 𝒱 : Set (ι → ℤ)} {κ : ℤ} {α β : ι → ℤ} {R : ι → ℤ → ℤ → Prop} (L : Cl F K) (hκ : κ = 1 ∨ κ = -1) (H : Arcs F K' 𝒱 κ α β R) (hK : K' ⊆ K)
    (told : ∀ y ∈ K', (∀ᶠ j in F, α j ≤ y j ∧ y j < β j) → (∀ᶠ j in F, ∃ d, R j (y j) d) → ∃ d ∈ K, ∀ᶠ j in F, ∀ d', R j (y j) d' → d' = d j) : Arcs F K' K κ α β R := by
  obtain ⟨A, a1, a2⟩ := H
  refine ⟨A, fun q hq => ?_, a2⟩
  obtain ⟨k1, k2, -, k4⟩ := a1 q hq
  refine ⟨k1, k2, ?_, k4⟩
  obtain ⟨d, hd, h⟩ := told q.1 k1 (k4.mono fun j h => ⟨h.1, h.2.1.trans_le h.2.2⟩) ((a2.and k4).mono fun j h => ⟨_, (h.1 (q.1 j) _ h.2.1 (h.2.2.1.trans_le h.2.2.2)).2 ⟨q, hq, le_rfl, h.2.2.1, rfl⟩⟩)
  refine L.congr (L.sub hd (L.unit hκ (hK k1))) ?_
  filter_upwards [h, a2, k4] with j h h' h2
  rw [← h _ ((h' (q.1 j) _ h2.1 (h2.2.1.trans_le h2.2.2)).2 ⟨q, hq, le_rfl, h2.2.1, rfl⟩)]; ring

/-- **From a reader to a child.** -/
theorem kid_nums {ρ : ℤ} {e : F14.Side → ℤ} (C : Ctx W) (Q : Nums W J) (B : Base W N n t (fun _ => J n) ρ e) {k : W.ι → ℕ} (hk : W.Cal (kid n k)) {t1 t2 : W.ι → ℕ} {σ : F14.Side}
    (h1 : W.Cut n t1) (h2 : W.Cut n t2) (K : ∀ᶠ j in W.F, Cross W n k t1 t2 σ j) (P : Pass W n k t1 t2 σ) :
    (∀ᶠ j in W.F, ∀ v d, N j v d → ¬ Lies (W.x j) (P2115.kid n k j) v) ∨ RimK W J N (P2115.kid n k) ρ := by
  have up : ∀ᶠ j in W.F, ∀ v d, N j v d → Lies (W.x j) (P2115.kid n k j) v → Bd (W.x j) (n j) (t j) v := by
    filter_upwards [B.old, C.known _ hk] with j a b v d h1 h2 using a v d h1 (h2.up b)
  rcases C.order n B.rd _ _ h1 B.cut with o | o
  · refine .inl ?_
    filter_upwards [o, K, up] with j a b c v d h3 h4 using (b.lies v h4).2 _ a (c v d h3 h4)
  have o : ∀ᶠ j in W.F, t j ≤ t1 j := o.mono fun _ h => not_lt.1 h
  refine .inr ⟨B.dir, hk, ?_, ?_⟩
  · filter_upwards [o, K, up] with j a b c v d h3 h4 using ((b.lies v h4).1 _ a (c v d h3 h4)).2
  have hs := C.hp_side B.rd h1 σ
  have hl : W.HP n σ t1 fun j => (sideLen (W.x j) (n j) (t2 j) σ : ℤ) :=
    C.hp_congr (C.hp_low (s := σ) B.rd h1 h2 (K.mono fun j K => by rw [K.before, K.after]; omega)).1 (K.mono fun j K => by rw [K.low])
  have M := marks_hp (s := σ) C B.rd h1
  have a1 := (B.later C h1 o σ).clamp M (C.hp_add hl 2) hs (.of_forall fun j => ⟨by omega, le_rfl⟩)
  have up := Q.kid n k t1 t2 σ B.rd hk h1 h2 K
  have Lk := Q.cl _ hk
  have go : ∀ V ∈ J n, ∀ c ∈ J n, (fun j => V j + ρ * sg σ * c j) ∈ J (P2115.kid n k) := fun V hV c hc => Lk.add (up hV) (Lk.unit (mul_or B.dir (sg_or σ)) (up hc))
  have Ln := Q.cl _ (C.caller n B.rd)
  cases σ with
  | left =>
    refine a1.flip (c := fun j => len W n t1 .left j - 1) (marks_rp C hk) M (fun y hy hb => ?_) (fun V hV => ?_) (by simp [sg]) ?_ ?_
    · have := P y hy (hb.mono fun j h => ⟨h.1, h.2.le⟩)
      simp only [ite_true] at this; exact this
    · exact go V hV _ (Ln.sub (Q.hp n _ t1 _ B.rd h1 hs) (Ln.const 1))
    · filter_upwards [K] with j K; have := K.size; simp only [len]; omega
    · filter_upwards [K] with j K y d h3 h4
      have hz := K.size
      refine Rr.iff fun v => ?_
      simp only [len]
      constructor
      · rintro ⟨q, rfl, hq⟩
        have := ((K.rim q v).1 hq).2
        rw [ite_eq_left rfl] at this
        exact .inr (.inr ⟨_, by omega, this⟩)
      · rintro (⟨a, _⟩ | ⟨a, _⟩ | ⟨g, a, b⟩)
        · omega
        · omega
        · refine ⟨y.toNat, by omega, (K.rim _ v).2 ⟨by omega, ?_⟩⟩
          rw [ite_eq_left rfl, show sideLen (W.x j) (n j) (t1 j) .left - 1 - y.toNat = g by omega]; exact b
  | right =>
    refine (a1.slide (c := fun j => len W n t2 .right j + 2) (marks_rp C hk) M (fun y hy hb => ?_) (fun V hV => ?_) ?_ ?_).congrK (by simp [sg])
    · have := P y hy (hb.mono fun j h => ⟨h.1, h.2.le⟩)
      simp only [reduceCtorEq, ite_false] at this; exact this
    · exact go V hV _ (Ln.add (Q.hp n _ t1 _ B.rd h1 hl) (Ln.const 2))
    · filter_upwards [K] with j K; have := K.size; simp only [len]; omega
    · filter_upwards [K] with j K y d h3 h4
      have hz := K.size
      refine Rr.iff fun v => ?_
      simp only [len]
      constructor
      · rintro ⟨q, rfl, hq⟩
        have := ((K.rim q v).1 hq).2
        rw [ite_eq_right (by simp)] at this
        exact .inr (.inr ⟨_, by push_cast; ring, this⟩)
      · rintro (⟨a, _⟩ | ⟨a, _⟩ | ⟨g, a, b⟩)
        · omega
        · omega
        · refine ⟨y.toNat, by omega, (K.rim _ v).2 ⟨by omega, ?_⟩⟩
          rw [ite_eq_right (by simp), show sideLen (W.x j) (n j) (t2 j) .right + 2 + y.toNat = g by omega]; exact b

/-- **From the rim to the first frame**, as in `RimS.base`. -/
theorem RimK.base (C : Ctx W) (Q : Nums W J) {ρ : ℤ} (H : RimK W J N n ρ) (hn : W.Rd n) : Base W N n (fun _ => 0) (fun _ => J n) ρ (fun _ => 1) := by
  have a := H.arcs
  have am := H.arcs
  have ap := H.arcs
  have L := Q.cl n (C.caller n hn)
  have hk := C.caller n hn
  have h0 := C.start n hn
  have M := marks_rp C hk
  have Fr := C.first hn
  have hT := C.rp_tgt hn
  have hS := C.rp_src hn
  have hR : W.RP n fun j => rimLen (W.x j) (n j) := C.rp_full hk
  have b : ∀ᶠ j in W.F, 0 ≤ targetAt (W.x j) (n j) ∧ targetAt (W.x j) (n j) < rimLen (W.x j) (n j) ∧ 0 ≤ sourceAt (W.x j) (n j) ∧ sourceAt (W.x j) (n j) < rimLen (W.x j) (n j) := C.bounds hn
  have go : ∀ V ∈ J n, ∀ c ∈ J n, (fun j => V j + ρ * c j) ∈ J n := fun V hV c hc => L.add hV (L.unit H.dir hc)
  have jT := Q.rp n _ hk hT
  have jR := Q.rp n _ hk hR
  have c1 : (fun j => targetAt (W.x j) (n j) - 1) ∈ J n := L.sub jT (L.const 1)
  have c2 : (fun j => targetAt (W.x j) (n j) + 1) ∈ J n := L.add jT (L.const 1)
  have c3 : (fun j => targetAt (W.x j) (n j) + 1 - rimLen (W.x j) (n j)) ∈ J n := L.sub c2 jR
  have c4 : (fun j => rimLen (W.x j) (n j) + targetAt (W.x j) (n j) - 1) ∈ J n := L.sub (L.add jR jT) (L.const 1)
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
  have arcs : ∀ s, Arcs W.F {y | W.HP n s (fun _ => 0) y} (J n) (ρ * sg s) (fun _ => -1) (fun j => len W n (fun _ => 0) s j + 1) (Rs W N n (fun _ => 0) s) := by
    intro s
    rcases C.rp_lt hk hS hT with q | q
    · have ln' := (ln.and (b.and q)).mono fun j h => (show _ ∧ _ from ⟨h.1.resolve_right fun k => by omega, h.2.1⟩)
      cases s with
      | left =>
        refine (a.clamp M hS (C.rp_add hT 1) (b.mono fun j h => ⟨h.2.2.1, by omega⟩)).flip (c := fun j => targetAt (W.x j) (n j) - 1) (M' _) M (fun y hy hb => kL y hy ?_) (fun V hV => ?_) (by simp [sg]) ?_ ?_
        · filter_upwards [hb, b] with j h1 h2; omega
        · exact go V hV _ c1
        · filter_upwards [ln'] with j h; omega
        · filter_upwards [ln', key] with j h k y d h1 h2 using (k y _ (by omega) (by omega) d).1 h1 (by omega) (.inl (by ring))
      | right =>
        refine Arcs.glue (β := fun j => rimLen (W.x j) (n j) - targetAt (W.x j) (n j) - 1)
          (((a.clamp M hT hR (b.mono fun j h => ⟨h.1, le_rfl⟩)).slide (c := fun j => targetAt (W.x j) (n j) + 1) (M' _) M kR (fun V hV => ?_) ?_ ?_).congrK (by simp [sg]))
          (((am.clamp M (C.rp_const hk 0) (C.rp_add hS 1) (b.mono fun j h => ⟨le_rfl, by omega⟩)).slide (c := fun j => targetAt (W.x j) (n j) + 1 - rimLen (W.x j) (n j)) (M' _) M (fun y hy hb => ?_) (fun V hV => ?_) ?_ ?_).congrK (by simp [sg])) ?_
        · exact go V hV _ c2
        · filter_upwards with j; omega
        · filter_upwards [ln', key] with j h k y d h1 h2 using (k y _ (by omega) (by omega) d).2 h1 (by omega) (.inl (by ring))
        · refine C.hp_congr (C.hp_right' hn hy ?_) (.of_forall fun j => by ring)
          filter_upwards [hb, q] with j h1 h2; omega
        · exact go V hV _ c3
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
        · exact go V hV _ c1
        · filter_upwards with j; omega
        · filter_upwards [ln', key] with j h k y d h1 h2 using (k y _ (by omega) (by omega) d).1 h1 (by omega) (.inl (by ring))
        · exact C.hp_left' hn hy ((hb.and ne).mono fun j h => ⟨by omega, h.1.2⟩)
        · exact go V hV _ c4
        · filter_upwards [ln'] with j h; omega
        · filter_upwards [ln', key] with j h k y d h1 h2 using (k y _ (by omega) (by omega) d).1 (by omega) (by omega) (.inr (by ring))
        · filter_upwards [ln'] with j h; omega
      | right =>
        refine ((a.clamp M hT (C.rp_add hS 1) (b.mono fun j h => ⟨h.1, by omega⟩)).slide (c := fun j => targetAt (W.x j) (n j) + 1) (M' _) M (fun y hy hb => kR y hy ?_) (fun V hV => ?_) ?_ ?_).congrK (by simp [sg])
        · filter_upwards [hb, b] with j h1 h2; omega
        · exact go V hV _ c2
        · filter_upwards [ln'] with j h; omega
        · filter_upwards [ln', key] with j h k y d h1 h2 using (k y _ (by omega) (by omega) d).2 h1 (by omega) (.inl (by ring))
  refine ⟨hn, h0, H.dir, ?_, fun t' _ => .inl (.of_forall fun _ => Nat.zero_le _), ⟨fun _ => .inr rfl, .left, rfl⟩, arcs, fun s V hV V' hV' => L.eq hV hV', fun t' ht' V hV V' hV' =>
    (L.eq (L.sub (L.add (Q.hp n _ t' _ hn ht' (C.hp_side hn ht' .left)) (Q.hp n _ t' _ hn ht' (C.hp_side hn ht' .right))) (L.unit H.dir (L.sub hV hV'))) (L.const 0))⟩
  filter_upwards [H.old] with j h1 v d h3 h4
  obtain ⟨p, hp⟩ := h1 v d h3 h4
  exact rim_bd hp

/-- **The children of a reader.** -/
theorem down {ρ : ℤ} {e : F14.Side → ℤ} (C : Ctx W) (Q : Nums W J) (B : Base W N n t (fun _ => J n) ρ e) {k : W.ι → ℕ} (hk : W.Cal (P2115.kid n k)) :
    (∀ᶠ j in W.F, ∀ v d, N j v d → ¬ Lies (W.x j) (P2115.kid n k j) v) ∨ RimK W J N (P2115.kid n k) ρ := by
  rcases C.cross B.rd hk with K | ⟨t1, t2, σ, h1, h2, K, P⟩
  · refine .inl ?_
    filter_upwards [K, B.old, C.known _ hk] with j a b c v d h1 h2 using a _ v h2 (b v d h1 (h2.up c))
  · exact kid_nums C Q B hk h1 h2 K P

/-- **All callers below a child.** -/
theorem rim_down (C : Ctx W) (Q : Nums W J) {ρ : ℤ} {m : W.ι → S12.Address} (B : Below W n m) : RimK W J N n ρ → (∀ᶠ j in W.F, ∀ v d, N j v d → ¬ Lies (W.x j) (m j) v) ∨ RimK W J N m ρ := by
  induction B with
  | refl _ => exact .inr
  | @head n s a h1 h2 h3 ih =>
    intro H
    rcases down C Q (H.base C Q h1) h2 with h | h
    · exact .inl (none_below C h3 h)
    · exact ih h

/-- Below the children of a reader. -/
theorem below_base (C : Ctx W) (Q : Nums W J) {ρ : ℤ} {e : F14.Side → ℤ} (b : Base W N a t (fun _ => J a) ρ e) (B : Below W a n) (hne : n ≠ a) : Clean W N n ∨ RimK W J N n ρ := by
  have hn := B.right
  cases B with
  | refl _ => exact absurd rfl hne
  | head h1 h2 h3 =>
    rcases down C Q b h2 with h | h
    · exact .inl (clean_out C hn (none_below C h3 h))
    · exact (rim_down C Q h3 h).imp_left (clean_out C hn)

/-- **Labels which are arcs at one reader.** -/
theorem seen_base (C : Ctx W) (Q : Nums W J) {ρ : ℤ} {e : F14.Side → ℤ} (b : Base W N a t (fun _ => J a) ρ e)
    (li : ∀ᶠ j in W.F, ∀ v d, N j v d → Lies (W.x j) (a j) v) (nr : ∀ᶠ j in W.F, ∀ v d, N j v d → ∀ p, ¬ Rim (W.x j) (a j) p v) : SeenK W J N ρ := by
  have key : ∀ n, W.Cal n → n = a ∨ Clean W N n ∨ RimK W J N n ρ := fun n hn => by
    by_cases hne : n = a
    · exact .inl hne
    refine .inr ?_
    rcases nested C (C.caller a b.rd) hn with B | B | B
    · exact .inl ((above C B li nr).2 hne)
    · exact below_base C Q b B hne
    · exact .inl (clean_apart C hn li B)
  refine ⟨fun n hn => ?_, fun n hn hr => ?_⟩
  · rcases key n (C.caller n hn) with rfl | h | h
    · exact .inr ⟨_, _, b⟩
    · exact .inl h
    · exact .inr ⟨_, _, h.base C Q hn⟩
  · rcases key n hn with rfl | h
    · exact absurd b.rd hr
    · exact h

/-- **Labels which are arcs of one rim.** -/
theorem seen_rim (C : Ctx W) (Q : Nums W J) {ρ : ℤ} (H : RimK W J N a ρ) (li : ∀ᶠ j in W.F, ∀ v d, N j v d → Lies (W.x j) (a j) v)
    (up : ∀ n, Below W n a → n ≠ a → Clean W N n) : SeenK W J N ρ := by
  have key : ∀ n, W.Cal n → Clean W N n ∨ RimK W J N n ρ := fun n hn => by
    by_cases hne : n = a
    · exact .inr (hne ▸ H)
    rcases nested C H.cal hn with B | B | B
    · exact .inl (up n B hne)
    · have hr : W.Rd a := by
        cases B with
        | refl _ => exact absurd rfl hne
        | head h1 _ _ => exact h1
      exact below_base C Q (H.base C Q hr) B hne
    · exact .inl (clean_apart C hn li B)
  exact ⟨fun n hn => (key n (C.caller n hn)).imp_right fun h => ⟨_, _, h.base C Q hn⟩, fun n hn _ => key n hn⟩

end CriticalFK.P2286
#print axioms CriticalFK.P2286.seen_base
#print axioms CriticalFK.P2286.seen_rim
