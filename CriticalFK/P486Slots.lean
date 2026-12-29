import CriticalFK.P486Setup
import CriticalFK.P486Inst

/-! P486: the ring of a cut sphere goes to the ring of the cap at nearly the same slot. -/
noncomputable section
open Set Topology
open scoped Classical
namespace CriticalFK.P486
open ST1 S03 P84 P84.RingData

variable {n n' : ℕ+} {k l : ℕ}

theorem rk_const {m : ℕ} {w : Fin m → Bool} (hw : ∀ i, w i = true) : ∀ j, j ≤ m → rk w j true = j := by
  intro j
  induction j with
  | zero => intro _; exact rk_zero w true
  | succ j ih =>
    intro h
    have h1 := rk_succ w ⟨j, h⟩ true
    rw [ite_eq_left (hw _)] at h1
    change rk w (j+1) true = rk w j true + 1 at h1
    rw [h1, ih (by omega)]

/-- Slots at distance at most one. -/
theorem slot_near {X : Type} {p : Equiv.Perm X} {r b c d : X} (hk : 0 < k) (hper : Function.minimalPeriod p r = k) {σ : ℕ}
    (hd : p^[σ] r = d) (h1 : d = b ∨ d = p b) (h2 : c = b ∨ c = p b) :
    ∃ m ≤ 2, p^[(σ + k - 1 + m) % k] r = c := by
  have hmod : ∀ j, p^[j % k] r = p^[j] r := fun j => by
    rw [← hper]; exact Function.iterate_mod_minimalPeriod_eq
  have hadd : ∀ j, p^[j + k] r = p^[j] r := fun j => by
    rw [← hmod (j + k), Nat.add_mod_right, hmod]
  have same : d = c → ∃ m ≤ 2, p^[(σ + k - 1 + m) % k] r = c := fun h =>
    ⟨1, by norm_num, by rw [hmod, show σ + k - 1 + 1 = σ + k by omega, hadd, hd, h]⟩
  rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
  · exact same rfl
  · exact ⟨2, le_rfl, by rw [hmod, show σ + k - 1 + 2 = (σ + 1) + k by omega, hadd, Function.iterate_succ_apply', hd]⟩
  · refine ⟨0, by norm_num, p.injective ?_⟩
    rw [hmod, ← Function.iterate_succ_apply' (f := p), show (σ + k - 1 + 0).succ = σ + k by omega, hadd, hd]
  · exact same rfl

namespace CutOn
variable {s : Bool} {M : Decorated n} {M' : Decorated n'} {D : Disk k} {R I R' I' : Type} {G : RingData R I} {G' : RingData R' I'}
  [Finite I] [Finite I'] (C : CutOn s M D G) (C' : CutOn false M' D G')

theorem rel_point (hall : ∀ i, G'.w i = true) {t : Flag n} {p : Triangle} {z : FlagSphere M'.1.val} (h : Rel C.fan C'.fan t p z)
    {i : I} {x : Bool} (ht : t = C.rf i x) : ∃ b q c y, q ≤ C.len b + 1 ∧ i = G.s^[q] (C.ix b) ∧ (c = b ∨ c = nxD D b) ∧
      z ∈ range (flagInclusion M'.1.val (C'.fl (.inr (c, y)))) := by
  have hl : ∀ b, C'.len b = 0 := fun b => by
    by_contra h0
    have h1 := C'.len_red b (q := 1) le_rfl (by omega)
    rw [hall] at h1; cases h1
  cases h with
  | core a p => exact (C.inn_not ⟨a, rfl⟩ (by change C.Ring (C.fan.fl _); rw [ht]; exact C.ring_rf i x)).elim
  | side b y p hp =>
    change C.fl (.inr (b, y)) = _ at ht
    rw [← C.rf_fl] at ht
    refine ⟨b, 0, b, y, Nat.zero_le _, (C.rf_inj ht).1.symm, Or.inl rfl, ?_⟩
    rw [← range_inc false]; exact ⟨p, rfl⟩
  | fan b j hj σ ρ =>
    change C.arc b j = _ at ht
    change j ≤ 2 * C.len b + 1 at hj
    have hz : ∃ c y, (c = b ∨ c = nxD D b) ∧ C'.fan.sweep b ((j + σ.1) / (2 * C.fan.m b + 2)) ρ ∈ range (flagInclusion M'.1.val (C'.fl (.inr (c, y)))) := by
      obtain ⟨j', hj', σ', e'⟩ := C'.fan.sweep_cell b (param_mem (m := C.fan.m b) hj σ).1 (param_mem (m := C.fan.m b) hj σ).2
      rw [e', C'.fan.sweep_eq b hj']
      have hm : C'.fan.m b = 0 := hl b
      have h1 : j' = 0 ∨ j' = 2 * C'.fan.m b + 1 := by rw [hm] at hj' ⊢; omega
      rcases h1 with h1 | h1
      · refine ⟨b, true, Or.inl rfl, ?_⟩
        rw [← range_inc false, h1, C'.fan.first b]; exact ⟨_, rfl⟩
      · refine ⟨nxD D b, false, Or.inr rfl, ?_⟩
        rw [← range_inc false, h1, C'.fan.last b]; exact ⟨_, rfl⟩
    obtain ⟨c, y, h1, h2⟩ := hz
    rcases Nat.even_or_odd' j with ⟨q, rfl | rfl⟩
    · rw [C.arc_even] at ht
      exact ⟨b, q, c, y, by omega, (C.rf_inj ht).1.symm, h1, h2⟩
    · rw [C.arc_odd] at ht
      exact ⟨b, q+1, c, y, by omega, (C.rf_inj ht).1.symm, h1, h2⟩

/-- The base of the triangles of a run, for the function `b` of the ring. -/
theorem run_b (b : BD D) {q : ℕ} (h : q ≤ C.len b + 1) : G.b (G.s^[q] (C.ix b)) = C.emb b.1 ∨ G.b (G.s^[q] (C.ix b)) = C.emb (nxD D b).1 := by
  rcases Nat.eq_zero_or_pos q with rfl | h0
  · left; change G.b (C.ix b) = _
    rw [(G.b_true _ (C.ix_w b)).1, C.ix_base]
  · right
    obtain ⟨q, rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
    exact C.iter_b b (by omega)

end CutOn

section
variable {w : RingWord k l} {D : Disk k} {E : Disk l} {M : Decorated n} {G : RingData (DiskDart D ⊕ DiskDart E) (Fin (k+l))}

theorem rank_blue (C : CutOn false M D G) (he : C.emb = Sum.inl) (hw : G.w = w.val) (hs : G.s = cycP (k+l))
    (hb : ∀ i, ringBase w D E i = some (.inl (G.base i))) (hk : 0 < k) {r : DiskDart D}
    (hper : Function.minimalPeriod (dP D) r = k) (hr : ∀ i, boundaryDart D i = some ((dP D)^[i] r)) (i : Fin (k+l)) :
    G.b i = .inl ((dP D)^[rk w.val i.val true] r) := by
  have base : ∀ i, w.val i = true → G.b i = .inl ((dP D)^[rk w.val i.val true] r) := by
    intro i hi
    obtain ⟨d, h1, h2⟩ := base_blue (hb i) hi
    rw [hr, Option.some.injEq] at h1
    rw [(G.b_true i (by rw [hw]; exact hi)).1, h2, h1]
  obtain ⟨j, hj⟩ := (word_blue w).2 hk
  refine G.ind_bwd (Q := fun i => G.b i = .inl ((dP D)^[rk w.val i.val true] r)) (fun i hi => ?_) (base j hj) i
  cases hwi : w.val i
  · rw [G.b_false i (by rw [hw]; exact hwi), hs] at hi
    change G.b i = .inl ((dP D)^[rk w.val (cyclicNext i).val true] r) at hi
    rw [hi]
    rcases rk_next w i true with h | ⟨h, h'⟩
    · rw [h, hwi]; rfl
    · rw [hwi] at h'
      change rk w.val i.val true + 0 = k at h'
      rw [h, show rk w.val i.val true = k from h']
      have h2 := Function.iterate_minimalPeriod (f := dP D) (x := r)
      rw [hper] at h2
      rw [h2]; rfl
  · exact base i hwi

theorem rank_red (C : CutOn true M E (rev G)) (he : C.emb = Sum.inr) (hw : G.w = w.val) (hs : G.s = cycP (k+l))
    (hb : ∀ i, ringBase w D E i = some (.inl (G.base i))) (hl : 0 < l) {r : DiskDart E}
    (hper : Function.minimalPeriod (dP E) r = l) (hr : ∀ i, boundaryDart E i = some ((dP E)^[i] r)) (i : Fin (k+l)) :
    G.r i = .inr (dP E ((dP E)^[(l - rk w.val i.val false) % l] r)) := by
  have hp : ∀ d, G.p (.inr d) = .inr (dP E d) := fun d => by have := C.emb_p d; rw [he] at this; exact this
  have base : ∀ i, w.val i = false → G.r i = .inr (dP E ((dP E)^[(l - rk w.val i.val false) % l] r)) := by
    intro i hi
    obtain ⟨d, h1, h2⟩ := base_red (hb i) hi
    rw [hr, Option.some.injEq] at h1
    rw [← (G.r_false i (by rw [hw]; exact hi)).2, h2, hp, h1]
  obtain ⟨j, hj⟩ := (word_red w).2 hl
  refine G.ind_bwd (Q := fun i => G.r i = .inr (dP E ((dP E)^[(l - rk w.val i.val false) % l] r))) (fun i hi => ?_) (base j hj) i
  cases hwi : w.val i
  · exact base i hwi
  · rw [G.r_true i (by rw [hw]; exact hwi), hs] at hi
    change G.r i = .inr (dP E ((dP E)^[(l - rk w.val (cyclicNext i).val false) % l] r)) at hi
    rw [hi]
    rcases rk_next w i false with h | ⟨h, h'⟩
    · rw [h, hwi]; rfl
    · rw [hwi] at h'
      change rk w.val i.val false + 0 = l at h'
      rw [h, show rk w.val i.val false = l from h', Nat.sub_zero, Nat.mod_self, Nat.sub_self, Nat.zero_mod]

/-- The slot of a ring triangle is one of the two ends of its run. -/
theorem slot_blue (C : CutOn false M D G) (he : C.emb = Sum.inl) (hw : G.w = w.val) (hs : G.s = cycP (k+l))
    (hb : ∀ i, ringBase w D E i = some (.inl (G.base i))) (hk : 0 < k) {r : DiskDart D}
    (hper : Function.minimalPeriod (dP D) r = k) (hr : ∀ i, boundaryDart D i = some ((dP D)^[i] r)) (b : BD D) {q : ℕ}
    (hq : q ≤ C.len b + 1) :
    (dP D)^[rk w.val (G.s^[q] (C.ix b)).val true] r = b.1 ∨ (dP D)^[rk w.val (G.s^[q] (C.ix b)).val true] r = dP D b.1 := by
  have h := C.run_b b hq
  rw [rank_blue C he hw hs hb hk hper hr, he] at h
  exact h.imp Sum.inl.inj Sum.inl.inj

theorem slot_red (C : CutOn true M E (rev G)) (he : C.emb = Sum.inr) (hw : G.w = w.val) (hs : G.s = cycP (k+l))
    (hb : ∀ i, ringBase w D E i = some (.inl (G.base i))) (hl : 0 < l) {r : DiskDart E}
    (hper : Function.minimalPeriod (dP E) r = l) (hr : ∀ i, boundaryDart E i = some ((dP E)^[i] r)) (b : BD E) {q : ℕ}
    (hq : q ≤ C.len b + 1) :
    (dP E)^[(l - rk w.val ((rev G).s^[q] (C.ix b)).val false) % l] r = b.1 ∨
      (dP E)^[(l - rk w.val ((rev G).s^[q] (C.ix b)).val false) % l] r = dP E b.1 := by
  have key : ∀ i d, G.r i = .inr (dP E d) → (dP E)^[(l - rk w.val i.val false) % l] r = d := fun i d h => by
    rw [rank_red C he hw hs hb hl hper hr] at h
    exact (dP E).injective (Sum.inr.inj h)
  have h1 : ∀ b : BD E, (dP E)^[(l - rk w.val (C.ix b).val false) % l] r = b.1 := fun b => by
    have h3 : G.w (C.ix b) = false := by have := C.ix_w b; change (!G.w _) = true at this; simpa using this
    refine key _ _ ?_
    rw [← (G.r_false _ h3).2]
    have h4 : G.base (C.ix b) = _ := C.ix_base b
    have h5 : G.p (C.emb b.1) = _ := C.emb_p b.1
    rw [h4, h5, he]
  rcases Nat.eq_zero_or_pos q with rfl | h0
  · exact Or.inl (h1 b)
  · rcases hq.eq_or_lt with rfl | h2
    · right; rw [C.last_ix]; exact h1 _
    · left
      refine key _ _ ?_
      have h3 := C.iter_b b (q := q) (by omega)
      rw [Function.iterate_succ_apply'] at h3
      change G.r (G.s (G.s⁻¹ _)) = _ at h3
      rw [G.s_inv, he] at h3
      exact h3

end
end CriticalFK.P486
