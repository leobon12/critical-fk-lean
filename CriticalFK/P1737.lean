import CriticalFK.P1737Finite
import CriticalFK.P1682Plan

/-! P1737: **`P1682.Gap5`**: the place of a target in the rim of its birth. A disk with a request in it is cut off at a requested jump
(`P1647.birth_request`); along a line of bridge children the place of a label changes by a reading of the parent (`P1737.lift_idx`). -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1737
open I01 S08 P965 P1153 P1374 P1513 P1645 P1647 P1682 P1514
open P1680 (Parent Site)
open P873 (IsCentral)
open P865 (Under)

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {h : ℕ} {m : MosaicMarks} {n n₁ : S12.Address}

local notation "SF" => Seen false (fun j => p.finite j ω) p.scale h m

theorem legal (S : Site p ω h m) : P1311.Legal p ω m h := S.adm.mono fun _ hj => hj.2.1

theorem parent_up (H : Parent p ω h m n₁ n) {y : ℕ → ℤ} (hy : SF n₁ y) : SF n y := by
  obtain ⟨i, r, hr, ha, hj, hb⟩ := H
  exact .up hr ha hj hy hb

theorem tame_here (S : Site p ω h m) (hn : Here p ω n) {y : ℕ → ℤ} (hy : SF n y) : Tame p.scale y := by
  obtain ⟨a, v, -, hf⟩ := follow S.ready.base n hn
  rw [← P661.sideAddress_sideOf a] at hf
  exact P1680.tame_of S _ _ _ rfl n y hf hy

/-- Freshness settles. -/
theorem fresh_or (S : Site p ω h m) (hn : Here p ω n) :
    (∀ᶠ j in atTop, ∀ c, mosaicCaller (p.finite j ω) n = some c → c.fresh = true) ∨
      ∀ᶠ j in atTop, ∀ c, mosaicCaller (p.finite j ω) n = some c → c.fresh = false := by
  obtain ⟨a, v, -, hf⟩ := follow S.ready.base n hn
  have h1 := P964.fresh_fin S.ready.conv (S.keyed a)
  by_cases h0 : (P964.limT (p.limit ω) a).1 = 0
  · refine .inr ?_
    filter_upwards [hf, h1] with j q1 q2 c hc
    rw [← q1, hc] at q2; simpa [h0] using q2
  · refine .inl ?_
    filter_upwards [hf, h1] with j q1 q2 c hc
    rw [← q1, hc] at q2; simpa [h0] using q2

/-- A reading is negative from some size on, or never. -/
theorem sign_settles (S : Site p ω h m) {y : ℕ → ℤ} (hy : Tame p.scale y) : (∀ᶠ j in atTop, y j < 0) ∨ ∀ᶠ j in atTop, 0 ≤ y j := by
  rcases hy.sharp S.ready.base.scale with ⟨d, hd⟩ | h1 | h1
  · rcases lt_or_ge d 0 with h2 | h2
    · exact .inl (hd.mono fun j hj => by rw [hj]; exact h2)
    · exact .inr (hd.mono fun j hj => by rw [hj]; exact h2)
  · exact .inr (h1.eventually_ge_atTop 0)
  · exact .inl (h1.eventually_lt_atBot 0)

/-- Reduction modulo the rim of a caller. -/
theorem mod_rim (S : Site p ω h m) (hn : Here p ω n) {Q w : ℕ → ℤ} (hw : SF n w) (hQ : ∀ y, SF n y → Tame p.scale fun j => Q j + y j) :
    ∃ y, SF n y ∧ ∀ᶠ j in atTop, (Q j + w j) % rimLen (p.finite j ω) n = Q j + y j := by
  have hR : SF n fun j => rimLen (p.finite j ω) n :=
    (((Seen.side n .left).add (Seen.side n .right)).addc 2).congr ((rim_ev S.ready hn).mono fun j hj => hj.1.symm)
  obtain ⟨l, hl, hlim⟩ := rim_limit S.ready hn
  obtain ⟨q, hq⟩ := emod_fixed (z := fun j => Q j + w j) S.ready.base.scale hl hlim fun q => by
    have := hQ _ (hw.sub (hR.zsmul q))
    convert this using 2
    ring
  exact ⟨_, hw.sub (hR.zsmul q), hq.mono fun j hj => by rw [hj]; ring⟩

/-- The label `t` is an old label on the rim of `n`, at the place `Q`. -/
def Spotted (p : PrimaryData Ω) (ω : Ω) (n : S12.Address) (t : ℕ → ℕ) (Q : ℕ → ℤ) : Prop :=
  ∀ᶠ j in atTop, ∃ c, mosaicCaller (p.finite j ω) n = some c ∧ t j ∈ c.originalRim ∧ t j ∈ c.disk.boundary ∧ (c.disk.boundary.idxOf (t j) : ℤ) = Q j

/-- A working request at `n` or below. -/
def Busy (h : ℕ) (n : S12.Address) : Prop :=
  ∃ (i : ℕ) (r : MosaicRequest), (mosaicRequests h)[i]? = some r ∧ ¬ IsCentral r ∧ (∀ a, r ≠ .fresh a) ∧ Under n r.address

/-- **One bridge up.** -/
theorem step_up (S : Site p ω h m) {s : ℕ} (hb : Busy h (P873.child n₁ s))
    (hf : ∀ᶠ j in atTop, ∀ c, mosaicCaller (p.finite j ω) (P873.child n₁ s) = some c → c.fresh = false) {t : ℕ → ℕ} {Q : ℕ → ℤ}
    (hQ : ∀ y, SF (P873.child n₁ s) y → Tame p.scale fun j => Q j + y j) (H : Spotted p ω (P873.child n₁ s) t Q) :
    Parent p ω h m n₁ (P873.child n₁ s) ∧ ∃ y, SF n₁ y ∧ Spotted p ω n₁ t (fun j => Q j + y j) ∧
      ∀ᶠ j in atTop, ∃ c c₁, mosaicCaller (p.finite j ω) (P873.child n₁ s) = some c ∧ mosaicCaller (p.finite j ω) n₁ = some c₁ ∧ c.originalRim = c₁.originalRim := by
  obtain ⟨i0, r0, h1, h2, h3, h4⟩ := hb
  obtain ⟨i, r, hr, ha, hj, hd⟩ := birth_request ⟨S.ready.base, S.ready.conv.good, S.ready.quiet, legal S⟩ S.adm h1 h2 h3 h4
  have born : ∀ᶠ j in atTop, ∃ z e s' k, ∃ c₁ : FanCaller _, BornAt (p.finite j ω) (p.scale j) h m n₁ (P873.child n₁ s) i z e ∧ e.step = .bridge s' k ∧
      mosaicCaller (p.finite j ω) n₁ = some c₁ ∧ mosaicCaller (p.finite j ω) (P873.child n₁ s) = some (detachedCaller (p.finite j ω).2.1 c₁ e) := by
    filter_upwards [H, hf, hd] with j ⟨c, hc, _⟩ q1 q2
    obtain ⟨c₁, e, q3, q4, rfl⟩ := birth_full hc
    obtain ⟨z, hz, -⟩ := P872.step_data q3 q4
    obtain ⟨⟨s', k, hs⟩, -⟩ := old_birth q3 (q1 _ hc)
    have q5 : requestStep (p.finite j ω) (p.scale j) (mosaicRequests h) m n₁ (.beforeJump i) = birthStep (p.finite j ω) n₁ s := by simp [requestStep, q2]
    exact ⟨z, e, s', k, c₁, ⟨⟨by rw [q5]; exact hz, by rw [q5]; exact q4⟩, c₁, q3, hc⟩, hs, q3, hc⟩
  have P : Parent p ω h m n₁ (P873.child n₁ s) := ⟨i, r, hr, ha, hj, born.mono fun j ⟨z, e, s', k, _, q1, q2, _⟩ => ⟨z, e, s', k, q1, q2⟩⟩
  refine ⟨P, ?_⟩
  have hn₁ := P.here.1
  -- the side of the bridge settles
  have side : ∃ s' : F14.Side, ∀ᶠ j in atTop, ∃ z e, ∃ k : ℕ, ∃ c₁ : FanCaller _, BornAt (p.finite j ω) (p.scale j) h m n₁ (P873.child n₁ s) i z e ∧ e.step = .bridge s' k ∧
      mosaicCaller (p.finite j ω) n₁ = some c₁ ∧ mosaicCaller (p.finite j ω) (P873.child n₁ s) = some (detachedCaller (p.finite j ω).2.1 c₁ e) := by
    have key : ∀ᶠ j in atTop, ∀ z e s' k c₁, BornAt (p.finite j ω) (p.scale j) h m n₁ (P873.child n₁ s) i z e → e.step = .bridge s' k →
        mosaicCaller (p.finite j ω) n₁ = some c₁ →
        (s' = .left ↔ (sideLen (p.finite j ω) n₁ (requestStep (p.finite j ω) (p.scale j) (mosaicRequests h) m n₁ (.afterJump i)) .left : ℤ) -
          sideLen (p.finite j ω) n₁ (requestStep (p.finite j ω) (p.scale j) (mosaicRequests h) m n₁ (.beforeJump i)) .left < 0) := by
      filter_upwards [hd] with j q0 z e s' k c₁ q1 q2 q3
      obtain ⟨-, k1, k2, -⟩ := bridge_eats q3 (List.length_pos_of_mem (List.mem_of_getElem? q1.1.2)) q1.1.1 q1.1.2 q2
      obtain ⟨-, -, -, -, -, h5⟩ := P872.step_data q3 q1.1.2
      rw [after_eq (by rw [q0]; rfl), sideLen_eq q1.1.1, sideLen_eq h5]
      cases s' with
      | left => exact iff_of_true rfl (by omega)
      | right => exact iff_of_false (by simp) (by rw [k2 .left (by simp)]; omega)
    rcases sign_settles S (tame_here S hn₁ ((Seen.after hr ha hj .left).sub (Seen.before hr ha hj .left))) with k | k
    · refine ⟨.left, ?_⟩
      filter_upwards [born, key, k] with j ⟨z, e, s', k, c₁, q1, q2, q3, q4⟩ q5 q6
      obtain rfl := (q5 z e s' k c₁ q1 q2 q3).2 q6
      exact ⟨z, e, k, c₁, q1, q2, q3, q4⟩
    · refine ⟨.right, ?_⟩
      filter_upwards [born, key, k] with j ⟨z, e, s', k, c₁, q1, q2, q3, q4⟩ q5 q6
      cases s' with
      | left => exact absurd ((q5 z e _ k c₁ q1 q2 q3).1 rfl) (not_lt.2 q6)
      | right => exact ⟨z, e, k, c₁, q1, q2, q3, q4⟩
  obtain ⟨s', hs⟩ := side
  let w : ℕ → ℤ := fun j => shift (p.finite j ω) n₁ (requestStep (p.finite j ω) (p.scale j) (mosaicRequests h) m n₁ (.beforeJump i))
    (rimLen (p.finite j ω) (P873.child n₁ s)) s'
  have hw : SF n₁ w := by
    have q1 : SF n₁ fun j => sourceAt (p.finite j ω) n₁ + sideLen (p.finite j ω) n₁ 0 .left + 1 := ((Seen.source n₁).add (Seen.side n₁ .left)).addc 1
    cases s' with
    | left => exact (q1.sub (Seen.before hr ha hj .left)).congr (.of_forall fun j => by simp only [w, shift]; ring)
    | right => exact (q1.add (((Seen.before hr ha hj .right).addc 1).sub (P.rim S.ready))).congr (.of_forall fun j => by simp only [w, shift]; ring)
  obtain ⟨y, hy, hy'⟩ := mod_rim S hn₁ hw fun y hy => hQ y (parent_up P hy)
  refine ⟨y, hy, ?_, ?_⟩
  · filter_upwards [H, hf, hs, hy'] with j ⟨c, hc, q1, q2, q3⟩ q4 ⟨z, e, k, c₁, q5, q6, q7, q8⟩ q9
    cases hc.symm.trans q8
    obtain ⟨-, k1, k2⟩ := old_birth q7 (q4 _ hc)
    have k3 := k2 _ (((P964.clear_mosaic _ hc).el _).2 ⟨q1, q2⟩)
    rw [P505.detachedCaller_disk] at q2 q3
    refine ⟨c₁, q7, k1 ▸ q1, k3, ?_⟩
    have k4 : rimLen (p.finite j ω) (P873.child n₁ s) = k := by
      rw [rimLen_eq hc, P505.detachedCaller_disk, (step_lengths q5.1.1 q5.1.2).1 _ _ q6]
    rw [lift_idx q7 q5.1.1 q5.1.2 q6 q2 k3, q3, ← q9]
    simp only [w, k4]
  · filter_upwards [hf, hs] with j q4 ⟨z, e, k, c₁, q5, q6, q7, q8⟩
    exact ⟨_, c₁, q8, q7, (old_birth q7 (q4 _ q8)).2.1⟩

/-- **From the rim of a caller to the rim of its birth.** -/
theorem climb (S : Site p ω h m) (n : S12.Address) : Busy h n → ∀ {t : ℕ → ℕ} {Q : ℕ → ℤ}, (∀ y, SF n y → Tame p.scale fun j => Q j + y j) →
    Spotted p ω n t Q → ∃ y, SF n y ∧ ∀ᶠ j in atTop, ∃ c, mosaicCaller (p.finite j ω) n = some c ∧ (c.originalRim.idxOf (t j) : ℤ) = Q j + y j := by
  have fresh : ∀ {n : S12.Address} {t : ℕ → ℕ} {Q : ℕ → ℤ}, (∀ᶠ j in atTop, ∀ c, mosaicCaller (p.finite j ω) n = some c → c.fresh = true) →
      (∀ y, SF n y → Tame p.scale fun j => Q j + y j) → Spotted p ω n t Q →
      ∃ y, SF n y ∧ ∀ᶠ j in atTop, ∃ c, mosaicCaller (p.finite j ω) n = some c ∧ (c.originalRim.idxOf (t j) : ℤ) = Q j + y j := by
    intro n t Q hf hQ H
    have hn : Here p ω n := H.mono fun j ⟨c, hc, _⟩ => ⟨c, hc⟩
    obtain ⟨y, hy, hy'⟩ := mod_rim S hn (w := fun j => 0 - sourceAt (p.finite j ω) n) ((Seen.const n 0).sub (Seen.source n)) hQ
    refine ⟨y, hy, ?_⟩
    filter_upwards [hf, H, hy'] with j q1 ⟨c, hc, q2, q3, q4⟩ q5
    refine ⟨c, hc, ?_⟩
    rw [fresh_idx hc (q1 c hc) q3, q4, ← q5]
    congr 1; ring
  induction n using P964.name_induction with
  | h0 => exact fun _ {t Q} hQ H => fresh (.of_forall fun j c hc => by obtain ⟨D, b, -, rfl⟩ := P964.root_call (.inl rfl) hc; rfl) hQ H
  | h1 => exact fun _ {t Q} hQ H => fresh (.of_forall fun j c hc => by obtain ⟨D, b, -, rfl⟩ := P964.root_call (.inr rfl) hc; rfl) hQ H
  | h2 n₁ s ih =>
    intro hb t Q hQ H
    rcases fresh_or S (H.mono fun j ⟨c, hc, _⟩ => ⟨c, hc⟩) with hf | hf
    · exact fresh hf hQ H
    obtain ⟨P, y₁, k1, k2, k3⟩ := step_up S hb hf hQ H
    have hb' : Busy h n₁ := by
      obtain ⟨i, r, q1, q2, q3, q4⟩ := hb
      exact ⟨i, r, q1, q2, q3, .head ⟨s, rfl⟩ q4⟩
    obtain ⟨y₂, k4, k5⟩ := ih hb' (Q := fun j => Q j + y₁ j) (fun y hy => by
      have := hQ _ (parent_up P (k1.add hy))
      convert this using 2
      ring) k2
    refine ⟨fun j => y₁ j + y₂ j, parent_up P (k1.add k4), ?_⟩
    filter_upwards [k3, k5] with j ⟨c, c₁, q1, q2, q3⟩ ⟨c', q4, q5⟩
    cases q2.symm.trans q4
    exact ⟨c, q1, by rw [q3, q5]; ring⟩

/-- **The place of the target of `n` in the rim of its birth**, at a good sample. -/
theorem place_of (S : Site p ω h m) (hx : (Item.target n).Ok p (ω, m) h) : ∃ ε q f y, Place p ω h m n ε q f y := by
  obtain ⟨⟨r, hr, ha⟩, hok⟩ := hx
  have hn : Here p ω n := hok.mono fun j hj => Option.isSome_iff_exists.1 hj.1
  -- the target, and its place on the rim of `n`
  let t : ℕ → ℕ := fun j => (((mosaicCaller (p.finite j ω) n).bind fun c => c.target (p.finite j ω).2.1)).getD 0
  have val : ∀ᶠ j in atTop, ∃ c, mosaicCaller (p.finite j ω) n = some c ∧ t j ∈ c.originalRim ∧ t j ∈ c.disk.boundary ∧
      (c.disk.boundary.idxOf (t j) : ℤ) = targetAt (p.finite j ω) n ∧ birthMarkValue (p.finite j ω) (targetKey (p.finite j ω) n) = c.originalRim.idxOf (t j) := by
    filter_upwards [hok, S.adm] with j ⟨q1, q2⟩ q3
    obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 q1
    obtain ⟨t', q4, q5⟩ := birth_value hc (fun i hi i' hi' c d k1 k2 k3 => by
      have := q3.2.2.2.2.2.2.2.2.2 r hr r hr i (by rw [ha]; exact hi) i' (by rw [ha]; exact hi') c d (by rw [ha]; exact k1) (by rw [ha]; exact k2) k3
      rwa [ha] at this) q2
    have q6 : t j = t' := by simp only [t, hc, Option.bind_some, q4, Option.getD_some]
    have q7 := ((P964.clear_mosaic n hc).el t').1 (P656.target_spec q4).1
    exact ⟨c, hc, q6 ▸ q7.1, q6 ▸ q7.2, by rw [q6]; simp [targetAt, hc, q4], by rw [q6]; exact q5⟩
  rcases fresh_or S hn with hf | hf
  · refine ⟨1, 0, 0, fun _ => 1, .inl rfl, .inl ⟨1, .of_forall fun _ => rfl⟩, ?_⟩
    filter_upwards [val, hf, rim_ev S.ready hn] with j ⟨c, hc, _, q2, q3, q4⟩ q5 ⟨q6, q7⟩
    rw [q4, fresh_idx hc (q5 c hc) q2, q3, q7, Int.emod_sub_emod]
    rw [show sourceAt (p.finite j ω) n + sideLen (p.finite j ω) n 0 .left + 1 - sourceAt (p.finite j ω) n = sideLen (p.finite j ω) n 0 .left + 1 by ring,
      Int.emod_eq_of_lt (by omega) (by omega)]
    ring
  · -- the place on the rim of `n` is the first left length plus 1
    have hs : Spotted p ω n t fun j => sideLen (p.finite j ω) n 0 .left + 1 := by
      filter_upwards [val, hf, rim_ev S.ready hn] with j ⟨c, hc, q1, q2, q3, _⟩ q5 ⟨q6, q7⟩
      refine ⟨c, hc, q1, q2, ?_⟩
      have q8 : sourceAt (p.finite j ω) n = 0 := by
        rw [sourceAt_eq hc]
        rcases (P964.clear_mosaic n hc).shape with ⟨k, -⟩ | ⟨-, k⟩
        · rw [q5 c hc] at k; cases k
        · exact_mod_cast k
      rw [q3, q7, q8, zero_add, Int.emod_eq_of_lt (by omega) (by omega)]
    have hQ : ∀ y, SF n y → Tame p.scale fun j => (sideLen (p.finite j ω) n 0 .left + 1 : ℤ) + y j := fun y hy =>
      tame_here S hn (((Seen.side n .left).addc 1).add hy)
    have old : ¬ ∀ᶠ j in atTop, ∀ c, mosaicCaller (p.finite j ω) n = some c → c.fresh = true := fun h1 => by
      obtain ⟨j, ⟨c, hc⟩, q1, q2⟩ := (hn.and (h1.and hf)).exists
      have := q1 c hc
      rw [q2 c hc] at this; cases this
    obtain ⟨i, hi⟩ := List.getElem?_of_mem hr
    have hc0 : ¬ IsCentral r := by
      rintro ⟨a, b, rfl⟩
      obtain rfl : [] = n := ha
      exact old (.of_forall fun j c hc => by obtain ⟨D, b, -, rfl⟩ := P964.root_call (.inl rfl) hc; rfl)
    have hf0 : ∀ a, r ≠ .fresh a := by
      rintro a rfl
      obtain rfl : a = n := ha
      refine old (((legal S).at hi).mono fun j hj c hc => ?_)
      obtain ⟨c', k1, k2, -⟩ := hj.2.2.2
      cases hc.symm.trans k1
      exact k2
    have hb : Busy h n := ⟨i, r, hi, hc0, hf0, by rw [ha]; exact .refl⟩
    rcases P1311.address_cases n with rfl | rfl | ⟨n₁, s, rfl⟩
    · exact (old (.of_forall fun j c hc => by obtain ⟨D, b, -, rfl⟩ := P964.root_call (.inl rfl) hc; rfl)).elim
    · exact (old (.of_forall fun j c hc => by obtain ⟨D, b, -, rfl⟩ := P964.root_call (.inr rfl) hc; rfl)).elim
    obtain ⟨P, y₁, k1, k2, k3⟩ := step_up S hb hf hQ hs
    obtain ⟨y₂, k4, k5⟩ := climb S n₁ ⟨i, r, hi, hc0, hf0, by rw [ha]; exact .single ⟨s, rfl⟩⟩ (fun y hy => by
      have := hQ _ (parent_up P (k1.add hy))
      convert this using 2
      ring) k2
    refine ⟨1, 0, 0, fun j => 1 + (y₁ j + y₂ j), .inl rfl, .inr ⟨n₁, P, (Seen.const n₁ 1).add (k1.add k4)⟩, ?_⟩
    filter_upwards [val, k3, k5] with j ⟨c, hc, _, _, _, q4⟩ ⟨c', c₁, q1, q2, q3⟩ ⟨c₂, q5, q6⟩
    cases hc.symm.trans q1
    cases q2.symm.trans q5
    rw [q4, q3, q6]; ring

/-- **`P1682.Gap5`**, from the two named statements of Section 4.8. -/
theorem Gap5_of (hT : CriticalFK.S48.TreeExists) (hF : CriticalFK.S48.FanTheorem) : CriticalFK.P1682.Gap5 := by
  intro Ω _ p hp hm h
  have hL : LowsConverge := P1674.Gap1_of hT hF
  have hM : LowMeasurable := P1675.Gap2_of
  have hP : PathGeneric := P1677.Gap4_of P1676.Gap3_of hM
  have hC : ChainLaw := P1679.Gap6_of hT hF P1678.Gap5_of
  filter_upwards [P1680.site_ae hT hF hL (equal_of hT hF hL) hP hC hM hp hm h] with z hz ha n hx
  exact place_of (hz ha) hx

end CriticalFK.P1737
#print axioms CriticalFK.P1737.Gap5_of
