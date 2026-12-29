import CriticalFK.P1687Target

/-! P1687: the slots of the window are all in front of a listed source or target on the rim of the birth, or all outside of this part of the rim. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1687
open I01 S08 S03 P799 P961 P965 P1645 P872 P865 P1514 P1647
open P873 (IsCentral nameDarts)
open P1343 (Has Sits RingLabel)

section lists
theorem chain {lo hi : ℤ} {Q : ℤ → Prop} (H : ∀ k, lo ≤ k → k + 1 ≤ hi → (Q k ↔ Q (k + 1))) :
    (∀ k, lo ≤ k → k ≤ hi → ¬ Q k) ∨ ∀ k, lo ≤ k → k ≤ hi → Q k := by
  have key : ∀ k, lo ≤ k → k ≤ hi → (Q k ↔ Q lo) := by
    intro k hk
    induction k, hk using Int.leInduction with
    | base => exact fun _ => Iff.rfl
    | succ k hk ih => exact fun h => (H k hk h).symm.trans (ih (by omega))
  by_cases h : Q lo
  · exact .inr fun k h1 h2 => (key k h1 h2).2 h
  · exact .inl fun k h1 h2 h3 => h ((key k h1 h2).1 h3)

theorem mem_take_iff {B : List ℕ} (hB : B.Nodup) {d v K : ℕ} (hd : B[d]? = some v) : v ∈ B.take K ↔ d < K := by
  constructor
  · intro h
    obtain ⟨e, he⟩ := List.mem_iff_getElem?.1 h
    rw [List.getElem?_take] at he
    split_ifs at he with h1
    obtain rfl := (hB.getElem?_inj (List.getElem?_eq_some_iff.1 he).1).1 (he.trans hd.symm)
    exact h1
  · intro h
    exact List.mem_iff_getElem?.2 ⟨d, by rw [List.getElem?_take, ite_eq_left h]; exact hd⟩

/-- Two neighbours are both in front of the place `K`, or none is. -/
theorem adj_take {B : List ℕ} (hB : B.Nodup) {d v w a K : ℕ} (h1 : B[d]? = some v) (h2 : B[d + 1]? = some w) (hK : B[K]? = some a) (hw : w ≠ a) :
    v ∈ B.take K ↔ w ∈ B.take K := by
  rw [mem_take_iff hB h1, mem_take_iff hB h2]
  have : d + 1 ≠ K := by rintro rfl; exact hw (Option.some.inj (h2.symm.trans hK))
  omega

/-- The same on the rim read from the source. -/
theorem adj_rotate {B : List ℕ} (hB : B.Nodup) {d v w a t K : ℕ} (h1 : B[d]? = some v) (h2 : B[d + 1]? = some w) (hK : B[K]? = some a) (hw : w ≠ a)
    (ht : t ∈ B) (hwt : w ≠ t) : v ∈ (B.rotate K).take ((B.rotate K).idxOf t) ↔ w ∈ (B.rotate K).take ((B.rotate K).idxOf t) := by
  have hR : (B.rotate K).Nodup := List.nodup_rotate.2 hB
  have lK := (List.getElem?_eq_some_iff.1 hK).1
  have l2 := (List.getElem?_eq_some_iff.1 h2).1
  have ne : d + 1 ≠ K := by rintro rfl; exact hw (Option.some.inj (h2.symm.trans hK))
  have ht' := List.getElem?_idxOf (List.mem_rotate.2 ht : t ∈ B.rotate K)
  by_cases h : K ≤ d
  · have e1 : (B.rotate K)[d - K]? = some v := by
      rw [List.getElem?_rotate (by omega), show d - K + K = d by omega, Nat.mod_eq_of_lt (by omega)]; exact h1
    have e2 : (B.rotate K)[d - K + 1]? = some w := by
      rw [List.getElem?_rotate (by omega), show d - K + 1 + K = d + 1 by omega, Nat.mod_eq_of_lt l2]; exact h2
    exact adj_take hR e1 e2 ht' hwt
  · have e1 : (B.rotate K)[d + B.length - K]? = some v := by
      rw [List.getElem?_rotate (by omega), show d + B.length - K + K = d + B.length by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; exact h1
    have e2 : (B.rotate K)[d + B.length - K + 1]? = some w := by
      rw [List.getElem?_rotate (by omega), show d + B.length - K + 1 + K = d + 1 + B.length by omega, Nat.add_mod_right, Nat.mod_eq_of_lt l2]; exact h2
    exact adj_take hR e1 e2 ht' hwt
end lists

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {m : MosaicMarks} {n b : S12.Address} {h i M : ℕ} {s : F14.Side}
  {T : ℕ → List (ℕ × ℕ)} {r : MosaicRequest}

/-- **A window with consecutive places on a rim** and a part of the rim which changes at no place of the window. -/
theorem Flat.part {j : ℕ} (H : Flat p ω h m n i s M (rimL (p.finite j ω) b) j) {c} (hc : mosaicCaller (p.finite j ω) b = some c) {l : List ℕ}
    (hl : ∀ v ∈ l, v ∈ c.disk.boundary) (adj : ∀ d v w, c.disk.boundary[d]? = some v → c.disk.boundary[d + 1]? = some w →
      v ∈ Win p ω h m n i s M j → w ∈ Win p ω h m n i s M j → (v ∈ l ↔ w ∈ l)) : Uni (Win p ω h m n i s M j) l := by
  obtain ⟨z, hz, H⟩ := H
  rcases H with H | ⟨c₀, τ, hτ, H⟩
  · refine .inl fun v ⟨z', hz', k, h1, h2, h3⟩ h4 => ?_
    cases hz.symm.trans hz'
    obtain ⟨d, hd⟩ := List.mem_iff_getElem?.1 (hl v h4)
    exact H k h1 h2 d ⟨k, v, d, rfl, rfl, h3, (mem_rimL hc).2 hd⟩
  · have get : ∀ k : ℤ, len' p ω h m n i s j - M ≤ k → k ≤ len' p ω h m n i s j + M → ∃ q v e : ℕ, (q : ℤ) = k ∧ (e : ℤ) = c₀ + τ * k ∧
        (z.frame.sideList s)[q]? = some v ∧ c.disk.boundary[e]? = some v ∧ v ∈ Win p ω h m n i s M j := by
      intro k h1 h2
      obtain ⟨q, v, e, h3, h4, h5, h6⟩ := H k h1 h2
      exact ⟨q, v, e, h3, h4, h5, (mem_rimL hc).1 h6, z, hz, q, by omega, by omega, h5⟩
    have C := chain (lo := len' p ω h m n i s j - M) (hi := len' p ω h m n i s j + M)
      (Q := fun k => ∃ q v : ℕ, (q : ℤ) = k ∧ (z.frame.sideList s)[q]? = some v ∧ v ∈ l) (by
        intro k h1 h2
        obtain ⟨q, v, e, a1, a2, a3, a4, a5⟩ := get k h1 (by omega)
        obtain ⟨q', v', e', b1, b2, b3, b4, b5⟩ := get (k + 1) (by omega) h2
        have hv : v ∈ l ↔ v' ∈ l := by
          rcases hτ with rfl | rfl
          · obtain rfl : e' = e + 1 := by omega
            exact adj e v v' a4 b4 a5 b5
          · obtain rfl : e = e' + 1 := by omega
            exact (adj e' v' v b4 a4 b5 a5).symm
        constructor
        · rintro ⟨q1, v1, c1, c2, c3⟩
          obtain rfl : q1 = q := by omega
          cases a3.symm.trans c2
          exact ⟨q', v', b1, b3, hv.1 c3⟩
        · rintro ⟨q1, v1, c1, c2, c3⟩
          obtain rfl : q1 = q' := by omega
          cases b3.symm.trans c2
          exact ⟨q, v, a1, a3, hv.2 c3⟩)
    refine C.imp (fun C v ⟨z', hz', k, h1, h2, h3⟩ h4 => ?_) fun C v ⟨z', hz', k, h1, h2, h3⟩ => ?_
    · cases hz.symm.trans hz'
      exact C k h1 h2 ⟨k, v, rfl, h3, h4⟩
    · cases hz.symm.trans hz'
      obtain ⟨q, v', h4, h5, h6⟩ := C k h1 h2
      obtain rfl : q = k := by exact_mod_cast h4
      cases h3.symm.trans h5
      exact h6

namespace Jmp
variable (A : Jmp p ω h m n i r s)
include A

/-- **The source of a caller at or above the window is not in it.** -/
theorem source_off (hb : b = n ∨ ∃ s', Under (P873.child b s') n) (M : ℕ) :
    ∀ᶠ j in atTop, ∀ c : FanCaller (ST1.representative (p.finite j ω).2.1.1.1), mosaicCaller (p.finite j ω) b = some c → c.active ∉ Win p ω h m n i s M j := by
  have E := A.spot.env
  have hn : Named (mosaicRequests h) b := by
    rcases hb with rfl | ⟨s', hu⟩
    · exact A.named
    · exact named_parent (A.occ.up hu)
  filter_upwards [trace_pos E hn, A.win_mem M, A.win_has M] with j ⟨c0, h1, h2⟩ ⟨c', z', k1, k2, k3, k4, k5⟩ k6 c hc hw
  cases h1.symm.trans hc
  obtain ⟨z, R, hd⟩ := rim_of h1 h2
  have ha : z.frame.active = c0.active := by
    have h3 := R.source.2.2
    rw [show (sourceAt (p.finite j ω) b).toNat = c0.sourceIndex by simp [sourceAt, h1]] at h3
    unfold FanCaller.active; rw [h3]; rfl
  obtain ⟨z1, hz1, -, -, hS, -⟩ := step_data h1 (List.getElem?_eq_getElem h2)
  cases R.state.symm.trans hz1
  rcases hb with rfl | ⟨s', hu⟩
  · rcases Nat.eq_zero_or_pos (stp p ω h m b (.beforeJump i) j) with h0 | h0
    · rw [h0] at k3
      cases R.state.symm.trans k3
      obtain ⟨u, hu⟩ := List.mem_iff_getElem?.1 (k5 _ hw).2
      exact active_side k4.2.1 hu ha.symm
    · exact active_gone h1 h0 R.state k3 (ha ▸ (k5 _ hw).1)
  · obtain ⟨d, hd, hdv⟩ := k6 _ hw
    obtain ⟨e, c'', h3, h4, h5, h6⟩ := below_birth hu k1
    rcases Nat.eq_zero_or_pos (birthStep (p.finite j ω) b s') with h0 | h0
    · rw [h0, List.getElem?_eq_getElem h2] at h4
      cases h4
      exact hS.slot d (.inl (h5 hd)) (hdv.trans ha.symm)
    · exact hS.slot d (.inr (later_after h0 h1 (List.getElem?_eq_getElem h2) (at_sub (h6 (h5 hd))))) (hdv.trans ha.symm)

/-- A part of the rim of a listed caller of at most the same depth. -/
theorem uni_part (hn : Named (mosaicRequests h) b) (hle : b.length ≤ n.length) (M : ℕ) :
    ∀ᶠ j in atTop, ∀ c : FanCaller (ST1.representative (p.finite j ω).2.1.1.1), mosaicCaller (p.finite j ω) b = some c → ∀ l : List ℕ, (∀ v ∈ l, v ∈ c.disk.boundary) →
      (∀ d v w, c.disk.boundary[d]? = some v → c.disk.boundary[d + 1]? = some w → w ≠ c.active →
        v ∈ Win p ω h m n i s M j → w ∈ Win p ω h m n i s M j → (v ∈ l ↔ w ∈ l)) → Uni (Win p ω h m n i s M j) l := by
  have E := A.spot.env
  have hh : Here p ω b := (trace_pos E hn).mono fun j ⟨c, h1, _⟩ => ⟨c, h1⟩
  have up : (b = n ∨ ∃ s', Under (P873.child b s') n) → (∀ᶠ j in atTop, Flat p ω h m n i s M (rimL (p.finite j ω) b) j) →
      ∀ᶠ j in atTop, ∀ c : FanCaller (ST1.representative (p.finite j ω).2.1.1.1), mosaicCaller (p.finite j ω) b = some c → ∀ l : List ℕ, (∀ v ∈ l, v ∈ c.disk.boundary) →
      (∀ d v w, c.disk.boundary[d]? = some v → c.disk.boundary[d + 1]? = some w → w ≠ c.active →
        v ∈ Win p ω h m n i s M j → w ∈ Win p ω h m n i s M j → (v ∈ l ↔ w ∈ l)) → Uni (Win p ω h m n i s M j) l := by
    intro hb F
    filter_upwards [F, A.source_off hb M] with j F h1 c hc l hl adj
    exact F.part hc hl fun d v w h2 h3 h4 h5 => adj d v w h2 h3 (fun h => h1 c hc (h ▸ h5)) h4 h5
  rcases A.place hn with rfl | ⟨s', hu⟩ | ⟨s', hu⟩ | hd
  · exact up (.inl rfl) (A.flat_rim (rimL_rimK E (clsOld E.set b _) hn (old_rim A.spot hh (early_start i))))
  · have R := rimL_rimK E (cls E.set b) hn (seen_rim E.set hh)
    have hu' : Under b n := .head ⟨s', rfl⟩ hu
    refine up (.inr ⟨s', hu⟩) (A.flat_rim (A.down hu' ?_ ⟨R.live, R.rim⟩))
    rintro rfl
    have := hu.length.1; rw [P873.child_length] at this; omega
  · have := hu.length.1; rw [P873.child_length] at this; omega
  · filter_upwards [hd, A.win_has M] with j h1 h2 c hc l hl _
    exact .inl fun v hv h => (h2 v hv).clash (mem_name hc (P874.requestState_zero hc) (hl v h)) h1

/-- **Marks.** -/
theorem uni_marks {k : ℕ} {r₁ : MosaicRequest} (hk : (mosaicRequests h)[k]? = some r₁) (hc : ¬ IsCentral r₁) (J M : ℕ) :
    ∀ᶠ j in atTop, poolBirth (p.finite j ω) r₁.address = r₁.address.take J → (r₁.address.take J).length ≤ n.length →
      ∀ c : FanCaller (ST1.representative (p.finite j ω).2.1.1.1), mosaicCaller (p.finite j ω) (r₁.address.take J) = some c →
        Uni (Win p ω h m n i s M j) (c.disk.boundary.take c.sourceIndex) ∧
        ∀ N t, targetPoolIndex (p.finite j ω) r₁.address = some N → c.targetAt (p.finite j ω).2.1 N = some t →
          Uni (Win p ω h m n i s M j) (c.originalRim.take (c.originalRim.idxOf t)) := by
  have E := A.spot.env
  by_cases hle : (r₁.address.take J).length ≤ n.length
  swap
  · exact .of_forall fun j _ h => absurd h hle
  have hn : Named (mosaicRequests h) (r₁.address.take J) := by
    rcases P1686.known_take (occurs_of hk hc) J with h | h
    · exact named_of_occurs h
    · exact .inl h
  filter_upwards [A.uni_part hn hle M, A.target_off hk hc M, trace_pos E hn, trace_pos E (named_of_occurs (occurs_of hk hc)), E.adm] with
    j U Ht ⟨c0, h1, h2⟩ ⟨ca, h3, _⟩ hA hb _ c hcc
  cases h1.symm.trans hcc
  have K := P964.clear_mosaic _ h1
  have hap := P1337.apart_of hA (List.mem_of_getElem? hk)
  -- the birth is fresh
  have hf : c0.fresh = true := by
    obtain ⟨J', b', a1, a2, -⟩ := P964.last_fresh _ h3
    have a3 := P964.poolBirth_eq h3 hap a1
    have a4 := a1.fresh
    rw [← a3, hb, h1] at a4
    simpa using a4
  obtain ⟨D, pos, rfl⟩ : ∃ D b, c0 = freshCaller (p.finite j ω).2.1 D b := by
    rcases K.shape with h | h
    · exact h.2
    · rw [hf] at h; cases h.1
  obtain ⟨z, R, -⟩ := rim_of h1 h2
  have hs := R.source.2.2
  set c := freshCaller (p.finite j ω).2.1 D pos with hcdef
  rw [show (sourceAt (p.finite j ω) (r₁.address.take J)).toNat = c.sourceIndex by simp [sourceAt, h1]] at hs
  have ha : c.disk.boundary[c.sourceIndex]? = some c.active := by unfold FanCaller.active; rw [hs]; rfl
  have hB : c.disk.boundary.Nodup := R.nodup
  refine ⟨U c h1 _ (fun v hv => List.mem_of_mem_take hv) fun d v w e1 e2 e3 _ _ => adj_take hB e1 e2 ha e3, fun N t hN ht => ?_⟩
  -- the target of the caller of the request
  have hta : ca.target (p.finite j ω).2.1 = some t := by
    obtain ⟨b', b1, b2, b3, -⟩ := P1337.birth_of hap h3
    rw [hb, h1] at b1
    cases b1
    unfold targetPoolIndex at hN
    simp only [h3] at hN
    split_ifs at hN with hx
    cases hN
    unfold FanCaller.target
    rw [dite_eq_left hx, P1337.targetAt_congr b2 b3]; exact ht
  have hoff := Ht ca t h3 hta
  have htR : t ∈ c.originalRim := by
    unfold FanCaller.targetAt at ht
    obtain ⟨i, -, hi⟩ := Option.bind_eq_some_iff.mp ht
    exact List.mem_of_getElem? hi
  have hrot : c.originalRim = c.disk.boundary.rotate c.sourceIndex := rfl
  rw [hrot] at htR ⊢
  exact U c h1 _ (fun v hv => List.mem_rotate.1 (List.mem_of_mem_take hv)) fun d v w e1 e2 e3 _ e5 =>
    adj_rotate hB e1 e2 ha e3 (List.mem_rotate.1 htR) fun h => hoff (h ▸ e5)

end Jmp
end CriticalFK.P1687
