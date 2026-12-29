import CriticalFK.P2116Side

/-! P2116: the numbers of the created labels on the rim of a caller (`RimS`), from the parent (`Base.kid`) and to the two sides of the first frame (`RimS.base`). Offsets are a base plus a combination of the perimeters of a line of
callers with coefficients -1, 0, 1 (`Off`); that such combinations vanish alike in both sequences is `Free`. -/
noncomputable section
open Set Filter Topology
open scoped Classical
namespace CriticalFK.P2116
open I01 P965 P1649
open P2115 (Settles World Ctx kid Cross Pass)
open P1989 (rim_inj rim_val rim_len rim_nonneg rim_ex rim_bd)

/-- A line of callers, each cut off by a bridge from the next one. -/
inductive BLine (W : World) : List (W.ι → S12.Address) → Prop
  | one {n} : W.Cal n → BLine W [n]
  | cons {m L s t1 t2 σ} : BLine W (m :: L) → W.Rd m → W.Cal (kid m s) → W.Cut m t1 → W.Cut m t2 → (∀ᶠ j in W.F, Cross W m s t1 t2 σ j) → BLine W (kid m s :: m :: L)

variable {W : World} {n : W.ι → S12.Address} {t u : W.ι → ℕ} {s : F14.Side} {N : W.ι → ℕ → ℤ → Prop}

/-- A combination of perimeters. -/
def rs (W : World) (L : List (W.ι → S12.Address)) (g : (W.ι → S12.Address) → ℤ) (j : W.ι) : ℤ := (L.map fun n => g n * rimLen (W.x j) (n j)).sum

/-- Perimeters are independent, alike in both sequences. -/
structure Free (W : World) : Prop where
  line : ∀ L, BLine W L → ∀ g, (∀ a, |g a| ≤ 3) → Settles W.F fun j => rs W L g j = 0
  far : ∀ n L, BLine W (n :: L) → W.Rd n → ∀ t, W.Cut n t → ∀ g, (∀ a, |g a| ≤ 3) → Settles W.F fun j => len W n t .left j + len W n t .right j + 2 + rs W (n :: L) g j = 0

/-- The offsets with the base B. -/
def Off (W : World) (L : List (W.ι → S12.Address)) (B : W.ι → ℤ) : Set (W.ι → ℤ) := {V | ∃ g, (∀ a, |g a| ≤ 1) ∧ ∀ᶠ j in W.F, V j = B j + rs W L g j}

theorem rs_comb (L : List (W.ι → S12.Address)) (a b : ℤ) (f g : (W.ι → S12.Address) → ℤ) (j : W.ι) : rs W L (fun n => a * f n + b * g n) j = a * rs W L f j + b * rs W L g j := by
  unfold rs
  induction L with
  | nil => simp
  | cons m L ih => simp only [List.map_cons, List.sum_cons, ih]; ring

theorem BLine.length {L} (h : BLine W L) (j : W.ι) : ∀ n L', L = n :: L' → ∀ m ∈ L', (m j).length < (n j).length := by
  induction h with
  | one _ => intro n L' e m hm; cases e; simp at hm
  | @cons m L s _ _ _ _ _ _ _ _ _ ih =>
    intro n L' e m' hm
    cases e
    have : (m j).length < (kid m s j).length := by
      unfold kid P873.child
      split_ifs with h
      · simp [h]
      · simp
    rcases List.mem_cons.1 hm with rfl | hm
    · exact this
    · exact (ih m L rfl _ hm).trans this

theorem BLine.notMem {L} (h : BLine W (n :: L)) : n ∉ L := fun hm => by
  obtain ⟨j⟩ : Nonempty W.ι := W.F.nonempty_of_neBot
  exact lt_irrefl _ (h.length j n L rfl n hm)

theorem rs_cons {L : List (W.ι → S12.Address)} (h : n ∉ L) (g : (W.ι → S12.Address) → ℤ) (c : ℤ) (j : W.ι) :
    rs W (n :: L) (Function.update g n c) j = c * rimLen (W.x j) (n j) + rs W L g j := by
  unfold rs
  rw [List.map_cons, List.sum_cons, Function.update_self]
  congr 2
  exact List.map_congr_left fun m hm => by rw [Function.update_of_ne (fun e => h (by rw [← e]; exact hm))]

/-- One more caller in the line. -/
theorem Off.cons {L} (h : n ∉ L) {B B' V V' : W.ι → ℤ} (hV : V ∈ Off W L B) {c : ℤ} (hc : |c| ≤ 1) (e : ∀ᶠ j in W.F, V' j - B' j = V j - B j + c * rimLen (W.x j) (n j)) : V' ∈ Off W (n :: L) B' := by
  obtain ⟨g, h1, h2⟩ := hV
  refine ⟨Function.update g n c, fun a => ?_, (h2.and e).mono fun j h3 => ?_⟩
  · by_cases ha : a = n
    · subst ha; rwa [Function.update_self]
    · rw [Function.update_of_ne ha]; exact h1 a
  · rw [rs_cons h]; linarith [h3.1, h3.2]

theorem Off.shift {L} {B B' V V' : W.ι → ℤ} (hV : V ∈ Off W L B) (e : ∀ᶠ j in W.F, V' j - B' j = V j - B j) : V' ∈ Off W L B' := by
  obtain ⟨g, h1, h2⟩ := hV
  exact ⟨g, h1, (h2.and e).mono fun j h => by linarith [h.1, h.2]⟩

/-- **The numbers on the rim of the caller n**: arcs, with offsets from the line L above n. -/
structure RimS (W : World) (N : W.ι → ℕ → ℤ → Prop) (n : W.ι → S12.Address) (L : List (W.ι → S12.Address)) (ρ : ℤ) : Prop where
  dir : ρ = 1 ∨ ρ = -1
  cal : W.Cal n
  line : BLine W (n :: L)
  old : ∀ᶠ j in W.F, ∀ v d, N j v d → Lies (W.x j) (n j) v → ∃ p, Rim (W.x j) (n j) p v
  arcs : ∃ B, Arcs W.F {y | W.RP n y} (Off W L B) ρ (fun _ => 0) (fun j => rimLen (W.x j) (n j)) (Rr W N n)

theorem Rr.iff {j : W.ι} {k : W.ι → S12.Address} {y y' d : ℤ} (h : ∀ v, (∃ q : ℕ, (q : ℤ) = y ∧ Rim (W.x j) (k j) q v) ↔ Dep (W.x j) (n j) (t j) s (len W n t s j - y') v) :
    Rr W N k j y d ↔ Rs W N n t s j y' d :=
  ⟨fun ⟨p, v, h1, h2, h3⟩ => ⟨v, (h v).1 ⟨p, h1, h2⟩, h3⟩, fun ⟨v, h1, h2⟩ => let ⟨p, h3, h4⟩ := (h v).2 h1; ⟨p, v, h3, h4, h2⟩⟩

/-- **From a reader to a child.** -/
theorem Base.kid {𝒱 : F14.Side → Set (W.ι → ℤ)} {ρ : ℤ} {e : F14.Side → ℤ} (C : Ctx W) (B : Base W N n t 𝒱 ρ e) {k : W.ι → ℕ} (hk : W.Cal (kid n k)) {t1 t2 : W.ι → ℕ} {σ : F14.Side}
    (h1 : W.Cut n t1) (h2 : W.Cut n t2) (K : ∀ᶠ j in W.F, Cross W n k t1 t2 σ j) (P : Pass W n k t1 t2 σ) {L} (hL : BLine W (P2115.kid n k :: L)) {B₀ : W.ι → ℤ} (h𝒱 : ∀ V ∈ 𝒱 σ, V ∈ Off W L B₀) :
    (∀ᶠ j in W.F, ∀ v d, N j v d → ¬ Lies (W.x j) (P2115.kid n k j) v) ∨ RimS W N (P2115.kid n k) L ρ := by
  have up : ∀ᶠ j in W.F, ∀ v d, N j v d → Lies (W.x j) (P2115.kid n k j) v → Bd (W.x j) (n j) (t j) v := by
    filter_upwards [B.old, C.known _ hk] with j a b v d h1 h2 using a v d h1 (h2.up b)
  rcases C.order n B.rd _ _ h1 B.cut with o | o
  · refine .inl ?_
    filter_upwards [o, K, up] with j a b c v d h3 h4 using (b.lies v h4).2 _ a (c v d h3 h4)
  have o : ∀ᶠ j in W.F, t j ≤ t1 j := o.mono fun _ h => not_lt.1 h
  refine .inr ⟨B.dir, hk, hL, ?_, ?_⟩
  · filter_upwards [o, K, up] with j a b c v d h3 h4 using ((b.lies v h4).1 _ a (c v d h3 h4)).2
  have hs := C.hp_side B.rd h1 σ
  have hl : W.HP n σ t1 fun j => (sideLen (W.x j) (n j) (t2 j) σ : ℤ) :=
    C.hp_congr (C.hp_low (s := σ) B.rd h1 h2 (K.mono fun j K => by rw [K.before, K.after]; omega)).1 (K.mono fun j K => by rw [K.low])
  have M := marks_hp (s := σ) C B.rd h1
  have a1 := (B.later C h1 o σ).clamp M (C.hp_add hl 2) hs (.of_forall fun j => ⟨by omega, le_rfl⟩)
  cases σ with
  | left =>
    refine ⟨fun j => B₀ j + ρ * sg .left * (len W n t1 .left j - 1), a1.flip (c := fun j => len W n t1 .left j - 1) (marks_rp C hk) M (fun y hy hb => ?_) (fun V hV => ?_) (by simp [sg]) ?_ ?_⟩
    · have := P y hy (hb.mono fun j h => ⟨h.1, h.2.le⟩)
      simp only [ite_true] at this; exact this
    · exact Off.shift (h𝒱 V hV) (.of_forall fun j => by ring)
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
    refine ⟨fun j => B₀ j + ρ * sg .right * (len W n t2 .right j + 2), (a1.slide (c := fun j => len W n t2 .right j + 2) (marks_rp C hk) M (fun y hy hb => ?_) (fun V hV => ?_) ?_ ?_).congrK (by simp [sg])⟩
    · have := P y hy (hb.mono fun j h => ⟨h.1, h.2.le⟩)
      simp only [reduceCtorEq, ite_false] at this; exact this
    · exact Off.shift (h𝒱 V hV) (.of_forall fun j => by ring)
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

/-- Places of the first frame. -/
theorem start_places {x : PalmSample} {a : S12.Address} {R T S : ℕ} (H : Alive x a) (F : Start x a R T S) {y p : ℤ} (hp : 0 ≤ p ∧ p < R) (v : ℕ) :
    (-1 ≤ y → y ≤ sideLen x a 0 .left → (y + p = T - 1 ∨ y + p = R + T - 1) → ((∃ q : ℕ, (q : ℤ) = p ∧ Rim x a q v) ↔ Dep x a 0 .left (sideLen x a 0 .left - y) v)) ∧
    (-1 ≤ y → y ≤ sideLen x a 0 .right → (p = y + T + 1 ∨ p = y + T + 1 - R) → ((∃ q : ℕ, (q : ℤ) = p ∧ Rim x a q v) ↔ Dep x a 0 .right (sideLen x a 0 .right - y) v)) := by
  have h1 := F.len; have h2 := F.cyc; have h3 := F.hT; have h4 := F.hS
  obtain ⟨q, rfl⟩ := Int.eq_ofNat_of_zero_le hp.1
  obtain ⟨w, hw⟩ := F.ex (p := q) (by omega)
  have fin : ∀ {s y}, Dep x a 0 s y w → ((∃ q' : ℕ, (q' : ℤ) = q ∧ Rim x a q' v) ↔ Dep x a 0 s y v) := fun hd =>
    ⟨fun ⟨q', e, h⟩ => by obtain rfl : q' = q := by exact_mod_cast e
                          exact F.val hw h ▸ hd, fun h => ⟨q, rfl, hd.val h ▸ hw⟩⟩
  have pl := F.place hw
  constructor <;> intro a1 a2 a3 <;> refine fin ?_ <;> rcases pl with ⟨b, c⟩ | ⟨b, c⟩ | ⟨g, c, b, b'⟩ | ⟨g, c, b, b'⟩
  · exact .inr (.inl ⟨by omega, c⟩)
  · exact .inl ⟨by omega, c⟩
  · exact .inr (.inr ⟨g, by omega, c⟩)
  · omega
  · exact .inr (.inl ⟨by omega, c⟩)
  · exact .inl ⟨by omega, c⟩
  · omega
  · exact .inr (.inr ⟨g, by omega, c⟩)

end CriticalFK.P2116
