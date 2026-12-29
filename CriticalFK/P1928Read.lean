import CriticalFK.P1930Read
import CriticalFK.P580Helper

/-! P1928, reading of a completion: buffers of a view with a helper, clause by clause, without inset (compare `P1930Read`,
the same for the ordinary sample), and the aperture seen from the outer cut. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1928
open I01 P1930

/-- The buffers of a sample with a helper. -/
structure Buff (e : PassageCase) (r P : ℝ) (w : PassageView) (q : Charge) : Prop where
  charge : w.charge = some q
  kind : w.aperture.kind = e.kind ∨ (e.kind = .negative ∧ w.aperture.kind = .survivor)
  central : ∀ (j : ℤ) (a : Fin 2), |j| ≤ innerCut e r →
    |((w.trace.path (w.base + j) a - w.trace.path w.base a : ℤ) : ℝ)| < (e.regime.v : ℝ)/5*P
  helper : ∀ (j : ℕ) (a : Fin 2), j ≤ helperInner e r → |(q.run.trace.path j a : ℝ)| < (e.regime.v : ℝ)/5*P
  shift : |(q.offset : ℝ)| < (e.regime.v : ℝ)/10*P
  clear : ∀ u, (if e.half.forward then w.base + outerCut e r true else w.aperture.step + 1) ≤ u →
    u ≤ (if e.half.forward then w.aperture.step else w.base - outerCut e r false) →
    (e.regime.exterior : ℝ)*P < ((w.trace.height u - w.trace.label w.base e.half.coordinate : ℤ) : ℝ) ∧
    (e.regime.exterior : ℝ)*P < ((w.trace.label w.base e.half.coordinate - w.trace.floor u : ℤ) : ℝ)
  ends : ∀ u, u = w.aperture.step ∨ (u = w.aperture.step + 1 ∧ w.aperture.kind ≠ .survivor) →
    (e.regime.exterior : ℝ)*P < |((w.trace.label w.base e.half.coordinate - w.trace.height u : ℤ) : ℝ)| ∧
    (e.regime.exterior : ℝ)*P < |((w.trace.label w.base e.half.coordinate - w.trace.floor u : ℤ) : ℝ)|
  width : ∀ u, w.base - outerCut e r false ≤ u → u ≤ w.base + outerCut e r true →
    (e.regime.exterior : ℝ)*P + 2*(recordBound e P : ℝ) < ((w.trace.height u - w.trace.floor u : ℤ) : ℝ)
  intact : ∀ b, (e.regime.D : ℝ)*P < q.before.margin (w.trace.fillingAt w.aperture.step) q.slot b
  inner : helperInner e r ≤ helperOuterCut e r
  long : helperOuterCut e r ≤ q.run.trace.steps.length
  helperWidth : ∀ u ≤ helperOuterCut e r,
    (e.regime.separation : ℝ)*P + 2*(recordBound e P : ℝ) < ((q.run.trace.height u - q.run.trace.floor u : ℤ) : ℝ)
  cuts : outerCut e r false < w.base ∧ w.base + outerCut e r true < w.trace.steps.length

theorem buff_of {e : PassageCase} {d : ℕ} (he : e.Valid d) (hh : e.hasHelper = true) {r P : ℝ} {w : PassageView} {grid : ℕ}
    (hy : S20.Buffered e.regime r P (buffersOf e r P grid w) true true false) : 0 < r ∧ 0 < P ∧ ∃ q, Buff e r P w q := by
  have hkind : e.kind = .positive ∨ e.kind = .negative := by simpa [PassageCase.hasHelper] using hh
  have hk0 : e.kind ≠ .none := by rcases hkind with h | h <;> rw [h] <;> decide
  have hk1 : e.kind ≠ .initialWall := by rcases hkind with h | h <;> rw [h] <;> decide
  have hv := he.1
  obtain ⟨-, -, -, -, v0, vD, Dx, Ds, i0, -⟩ := id hv
  have v0' : (0:ℝ) < e.regime.v := by exact_mod_cast v0
  have vD' : 20 * (e.regime.v:ℝ) < e.regime.D := by exact_mod_cast vD
  have Dx' : 10 * (e.regime.D:ℝ) < e.regime.exterior := by exact_mod_cast Dx
  have Ds' : 2 * (e.regime.D:ℝ) < e.regime.separation := by exact_mod_cast Ds
  have i0' : (0:ℝ) < e.regime.inset := by exact_mod_cast i0
  by_cases hf : w.Fits e
  swap
  · unfold buffersOf at hy
    rw [ite_eq_left hf] at hy
    have hP := hy.2.1
    exact absurd hy (failedBuffers_fail _ (by linarith) i0.le r P hP _ _ _)
  obtain ⟨hf1, hf2⟩ := id hf
  obtain ⟨q, hq⟩ := Option.isSome_iff_exists.1 (hf2 hh)
  unfold buffersOf at hy
  rw [ite_eq_right (not_not.2 hf)] at hy
  simp only [hh, ite_true, hq, Option.map_some, Option.getD_some, S20.Buffered, forall_const, Bool.false_eq_true, ite_false, sub_zero, add_zero] at hy
  obtain ⟨hr, hP, b1, ⟨b2, b3⟩, b4, ⟨b9, b8, b5⟩, -, b6, b7⟩ := hy
  have hiP : 0 < (e.regime.inset:ℝ) * P := mul_pos i0' hP
  have hsP : 0 < (e.regime.separation:ℝ) * P := mul_pos (by linarith) hP
  have hcut := cuts_le hv hr
  have hkA : w.aperture.kind = e.kind ∨ (e.kind = .negative ∧ w.aperture.kind = .survivor) := by
    change (if w.aperture.kind = .survivor then _ else w.aperture.kind) = _ at hf1
    split_ifs at hf1 with h
    · exact .inr ⟨hf1.symm, h⟩
    · exact .inl hf1
  have hkA1 : w.aperture.kind ≠ .initialWall := by
    rcases hkA with h | ⟨-, h⟩ <;> rw [h]
    · exact hk1
    · decide
  have hl : helperOuterCut e r ≤ q.run.trace.steps.length := by
    by_contra h
    rw [ite_eq_left (not_le.1 h)] at b5
    push_cast at b5
    nlinarith
  rw [ite_eq_right (not_lt.2 hl)] at b5
  have hz : ¬ (0 : Fin 4) = 3 := by decide
  have h13 : ¬ (1 : Fin 4) = 3 := by decide
  have h23 : ¬ (2 : Fin 4) = 3 := by decide
  have h20 : ¬ (2 : Fin 4) = 0 := by decide
  have h21 : ¬ (2 : Fin 4) = 1 := by decide
  refine ⟨hr, hP, q, ?_⟩
  exact {
    charge := hq
    kind := hkA
    central := fun j a hj => by
      have h1 := of_sup b1 (i := j) (Finset.mem_Icc.2 (abs_le.1 hj))
      have h2 := of_sup h1 (Finset.mem_univ a)
      rw [Nat.cast_natAbs, Int.cast_abs] at h2
      exact h2
    helper := fun j a hj => by
      have h1 := of_sup b2 (i := j) (Finset.mem_range.2 (by omega))
      have h2 := of_sup h1 (Finset.mem_univ a)
      rw [Nat.cast_natAbs, Int.cast_abs, P1504.run_path q.run q.tail (by omega)] at h2
      exact h2
    shift := b3
    clear := fun u h1 h2 => by
      have c0 := b4 0
      have c1 := b4 1
      simp only [Fin.isValue, hk0, ite_false, ite_true, one_ne_zero, hz, h13] at c0 c1
      have hlo : (if e.half.forward = true then w.base + outerCut e r true else
          if w.aperture.kind = .initialWall then 0 else w.aperture.step + 1) ≤ u := by
        rw [ite_eq_right (show ¬ w.aperture.kind = .initialWall from hkA1)]; exact h1
      have d0 := of_least c0 hlo h2
      have d1 := of_least c1 hlo h2
      exact ⟨d0, d1⟩
    ends := fun u hu => by
      have c2 := b4 2
      simp only [Fin.isValue, hk0, ite_false, h23, h20, h21,
        show ¬ w.aperture.kind = .initialWall from hkA1, false_or] at c2
      have key : (e.regime.exterior : ℝ)*P <
          ((min |w.trace.label w.base e.half.coordinate - w.trace.height u|
            |w.trace.label w.base e.half.coordinate - w.trace.floor u| : ℤ) : ℝ) := by
        by_cases hs : w.aperture.kind = .survivor
        · rw [ite_eq_left (show w.aperture.kind = .survivor from hs)] at c2
          obtain rfl : u = w.aperture.step := hu.elim id fun h => absurd hs h.2
          exact c2
        · rw [ite_eq_right (show ¬ w.aperture.kind = .survivor from hs)] at c2
          rcases hu with rfl | ⟨rfl, -⟩
          · exact c2.trans_le (by exact_mod_cast min_le_left _ _)
          · exact c2.trans_le (by exact_mod_cast min_le_right _ _)
      rw [Int.cast_min, lt_min_iff, Int.cast_abs, Int.cast_abs] at key
      exact ⟨key.1, key.2⟩
    width := fun u h1 h2 => by
      have c3 := b4 3
      simp only [Fin.isValue, ite_true] at c3
      have c4 : (e.regime.exterior : ℝ)*P + 2*(recordBound e P : ℝ) <
          (leastOn (w.base - outerCut e r false) (w.base + outerCut e r true)
            (fun u => w.trace.height u - w.trace.floor u) 0 : ℤ) := by
        push_cast at c3 ⊢; linarith
      have d := of_least c4 h1 h2
      exact d
    intact := fun b => by
      have hz : ¬ e.kind = .initialWall := hk1
      rw [ite_eq_right hz] at b8 b9
      cases b
      exacts [b9, b8]
    inner := hcut.2.2
    long := hl
    helperWidth := fun u hu => by
      have c5 : (e.regime.separation : ℝ)*P + 2*(recordBound e P : ℝ) <
          (leastOn 0 (helperOuterCut e r) (fun u => q.run.trace.height u - q.run.trace.floor u) 0 : ℤ) := by
        have h0 : (0:ℝ) < ((leastOn 0 (helperOuterCut e r) (fun u => q.run.trace.height u - q.run.trace.floor u) 0
            - 2 * recordBound e P).toNat : ℕ) := lt_trans (by nlinarith) b5
        have h1 : (((leastOn 0 (helperOuterCut e r) (fun u => q.run.trace.height u - q.run.trace.floor u) 0
            - 2 * recordBound e P).toNat : ℕ) : ℤ) = leastOn 0 (helperOuterCut e r)
              (fun u => q.run.trace.height u - q.run.trace.floor u) 0 - 2 * recordBound e P := by
          have : 0 < (leastOn 0 (helperOuterCut e r) (fun u => q.run.trace.height u - q.run.trace.floor u) 0
            - 2 * recordBound e P).toNat := by exact_mod_cast h0
          omega
        rw [← Int.cast_natCast, h1] at b5
        push_cast at b5 ⊢; linarith
      have d := of_least c5 (Nat.zero_le u) hu
      exact d
    cuts := by
      have g : ∀ {a : ℚ}, 0 ≤ a → (⌊(a:ℝ)*r⌋₊ : ℝ) ≤ a*r := fun h =>
        Nat.floor_le (mul_nonneg (by exact_mod_cast h) hr.le)
      have g0 : 0 ≤ e.regime.outerBefore := (hv.1.trans (hv.2.1.trans_le (min_le_left _ _))).le
      have g1 : 0 ≤ e.regime.outerAfter := (hv.1.trans (hv.2.1.trans_le (min_le_right _ _))).le
      have b6' : (e.regime.outerBefore : ℝ)*r < w.base := by
        simp only [Nat.cast_zero, zero_add, Int.cast_natCast] at b6; exact b6
      have b7' : (w.base : ℝ) + (e.regime.outerAfter : ℝ)*r < w.trace.steps.length := by
        simp only [Nat.cast_zero, add_zero, Int.cast_natCast] at b7; exact b7
      constructor
      · have : (outerCut e r false : ℝ) < w.base := (g g0).trans_lt b6'
        exact_mod_cast this
      · have : (w.base : ℝ) + outerCut e r true < w.trace.steps.length := by
          have := g g1
          change (outerCut e r true : ℝ) ≤ _ at this
          linarith
        exact_mod_cast this }

/-! ### The aperture -/

/-- What `Stage.Ok.past` and `Stage.Ok.future` ask of the aperture. -/
theorem past_read {T : SegmentTrace} {H : ℤ} {u : ℕ} (h : (T.aperture H true u).kind = .positive) :
    (T.aperture H true u).step + 1 ≤ u ∧ ¬ T.Inside H (T.aperture H true u).step ∧
      ∀ v, (T.aperture H true u).step < v → v ≤ u → T.Inside H v := by
  unfold SegmentTrace.aperture at h ⊢
  by_cases h0 : ¬ T.Inside H u ∨ T.steps.length < u
  · simp [h0] at h
  rw [ite_eq_right h0] at h ⊢
  dsimp only at h ⊢
  simp only [ite_true] at h ⊢
  by_cases hS : ((Finset.range u).filter fun v => ¬ T.Inside H v).Nonempty
  swap
  · rw [dite_eq_right hS] at h; cases h
  rw [dite_eq_left hS] at h ⊢
  have h1 := Finset.max'_mem _ hS
  have h2 : ∀ v ∈ (Finset.range u).filter fun v => ¬ T.Inside H v, v ≤ Finset.max' _ hS := fun v hv => Finset.le_max' _ v hv
  dsimp only
  generalize Finset.max' _ hS = m at h1 h2 ⊢
  obtain ⟨h3, h4⟩ := Finset.mem_filter.1 h1
  have h3 := Finset.mem_range.1 h3
  refine ⟨h3, h4, fun v h5 h6 => ?_⟩
  by_contra hv
  rcases h6.lt_or_eq with h6 | rfl
  · have := h2 v (Finset.mem_filter.2 ⟨Finset.mem_range.2 h6, hv⟩)
    omega
  · exact h0 (.inl hv)

theorem future_read {T : SegmentTrace} {H : ℤ} {u : ℕ} (h : (T.aperture H false u).kind = .negative ∨
      (T.aperture H false u).kind = .survivor) :
    u ≤ (T.aperture H false u).step ∧ (T.aperture H false u).step ≤ T.steps.length ∧
      (∀ v, u ≤ v → v ≤ (T.aperture H false u).step → T.Inside H v) ∧
      ((T.aperture H false u).step < T.steps.length → ¬ T.Inside H ((T.aperture H false u).step + 1)) ∧
      ((T.aperture H false u).kind = .survivor → (T.aperture H false u).step = T.steps.length) := by
  unfold SegmentTrace.aperture at h ⊢
  by_cases h0 : ¬ T.Inside H u ∨ T.steps.length < u
  · simp [h0] at h
  rw [ite_eq_right h0] at h ⊢
  dsimp only at h ⊢
  simp only [Bool.false_eq_true, ite_false] at h ⊢
  rw [not_or, not_not, not_lt] at h0
  by_cases hS : ((Finset.Ioc u T.steps.length).filter fun v => ¬ T.Inside H v).Nonempty
  · rw [dite_eq_left hS]
    have h1 := Finset.min'_mem _ hS
    have h2 : ∀ v ∈ (Finset.Ioc u T.steps.length).filter fun v => ¬ T.Inside H v, Finset.min' _ hS ≤ v := fun v hv => Finset.min'_le _ v hv
    dsimp only
    generalize Finset.min' _ hS = m at h1 h2 ⊢
    obtain ⟨h3, h4⟩ := Finset.mem_filter.1 h1
    obtain ⟨h3, h5⟩ := Finset.mem_Ioc.1 h3
    refine ⟨by omega, by omega, fun v h6 h7 => ?_, fun _ => ?_, fun h => by cases h⟩
    · by_contra hv
      rcases h6.lt_or_eq with h6 | rfl
      · have := h2 v (Finset.mem_filter.2 ⟨Finset.mem_Ioc.2 ⟨h6, by omega⟩, hv⟩)
        omega
      · exact hv h0.1
    · rw [show m - 1 + 1 = m by omega]; exact h4
  · rw [dite_eq_right hS]
    refine ⟨h0.2, le_rfl, fun v h6 h7 => ?_, fun h => absurd h (lt_irrefl _), fun _ => rfl⟩
    by_contra hv
    rcases h6.lt_or_eq with h6 | rfl
    · exact hS ⟨v, Finset.mem_filter.2 ⟨Finset.mem_Ioc.2 ⟨h6, h7⟩, hv⟩⟩
    · exact hv h0.1

/-! ### The slots around the label -/

/-- Slots are consecutive up to the margin. -/
theorem margin_place {Q : PolygonState} {J F : S08.Filling} {y a m : ℕ} {key : List ℕ} {b : Bool}
    (hy : Q.place y = some (key, a)) (hF : Q.polygon key = some F) (h0 : 0 < Q.margin J y b) (hm : m ≤ Q.margin J y b) :
    Q.place (if b then (y+m) % J.1 else (y+m*(J.1-1)) % J.1) = some (key, if b then (a+m) % F.1 else (a+m*(F.1-1)) % F.1) := by
  unfold PolygonState.margin at hm h0
  simp only [hy, hF] at hm h0
  exact Nat.findGreatest_of_ne_zero rfl h0.ne' m hm

theorem nat_add_mod {J y s : ℕ} : (((y : ℤ) + s) % (J : ℤ)).toNat = (y + s) % J := by
  rw [← Nat.cast_add, ← Int.natCast_mod, Int.toNat_natCast]

theorem nat_sub_mod {J y s : ℕ} (hJ : 0 < J) : (((y : ℤ) - s) % (J : ℤ)).toNat = (y + s*(J-1)) % J := by
  have h : ((y : ℤ) - s) % (J : ℤ) = ((y + s*(J-1) : ℕ) : ℤ) % (J : ℤ) := by
    push_cast [Nat.cast_sub hJ]
    rw [show (y : ℤ) + s*((J : ℤ) - 1) = (y - s) + J * s by ring, Int.add_mul_emod_self_left]
  rw [h, ← Int.natCast_mod, Int.toNat_natCast]

/-- The same with signed distances. -/
theorem place_int {Q : PolygonState} {J F : S08.Filling} {y a : ℕ} {key : List ℕ} (hy : Q.place y = some (key, a))
    (hF : Q.polygon key = some F) (hJ : 0 < J.1) (hF0 : 0 < F.1) {R : ℝ} (hR : 0 ≤ R) (h : ∀ b, R < Q.margin J y b)
    {k : ℤ} (hk : |(k : ℝ)| ≤ R) :
    Q.place (((y : ℤ) + k) % (J.1 : ℤ)).toNat = some (key, (((a : ℤ) + k) % (F.1 : ℤ)).toNat) := by
  have hm : ∀ b, k.natAbs ≤ Q.margin J y b := fun b => by
    have : ((k.natAbs : ℕ) : ℝ) < Q.margin J y b := by
      rw [Nat.cast_natAbs, Int.cast_abs]; exact hk.trans_lt (h b)
    exact_mod_cast this.le
  have h0 : ∀ b, 0 < Q.margin J y b := fun b => by exact_mod_cast hR.trans_lt (h b)
  rcases le_total 0 k with hk0 | hk0
  · have := margin_place hy hF (h0 true) (hm true)
    simp only [ite_true] at this
    rw [show k = (k.natAbs : ℤ) by omega, nat_add_mod, nat_add_mod]
    exact this
  · have := margin_place hy hF (h0 false) (hm false)
    simp only [Bool.false_eq_true, ite_false] at this
    rw [show k = -(k.natAbs : ℤ) by omega, ← sub_eq_add_neg, ← sub_eq_add_neg, nat_sub_mod hJ, nat_sub_mod hF0]
    exact this

theorem offset_mod (q : Charge) (h1 : q.position < q.run.filling.1) (h2 : q.run.slot < q.run.filling.1) :
    q.offset ≡ q.position - q.run.slot [ZMOD (q.run.filling.1 : ℤ)] := by
  have key : ∀ {a b F : ℕ}, b < F → (((a + F - b) % F : ℕ) : ℤ) ≡ a - b [ZMOD (F : ℤ)] := fun {a b F} h => by
    rw [Int.natCast_mod, Nat.cast_sub (by omega), Nat.cast_add]
    refine (Int.mod_modEq _ _).trans ?_
    rw [show (a : ℤ) + F - b = (a - b) + F by ring]
    exact Int.add_modEq_right
  unfold Charge.offset
  split_ifs
  · exact key h2
  · have := (key (a := q.run.slot) h1).neg
    rwa [neg_sub] at this

theorem anchor_read {q : Charge} {T : SegmentTrace} {L : ℤ} {b : Bool} (h : 0 < q.anchorDistance T L b)
    (h2 : q.run.slot < q.run.filling.1)
    (hb : ∀ s x, q.before.place s = some (q.run.key, x) → x < q.run.filling.1) :
    ∃ s x, T.apertureSlot q.aperture.step L = some s ∧ q.before.place s = some (q.run.key, x) ∧
      (x : ℤ) = (q.run.slot + if b then (q.anchorDistance T L b : ℤ) else -(q.anchorDistance T L b : ℤ)) % (q.run.filling.1 : ℤ) := by
  unfold Charge.anchorDistance at h ⊢
  cases h3 : (T.apertureSlot q.aperture.step L).bind q.before.place with
  | none => simp [h3] at h
  | some x =>
    obtain ⟨s, h4, h5⟩ := Option.bind_eq_some_iff.1 h3
    simp only [h3] at h ⊢
    by_cases h6 : x.1 = q.run.key
    swap
    · rw [ite_eq_right h6] at h; exact absurd h (lt_irrefl _)
    have h7 : q.before.place s = some (q.run.key, x.2) := by rw [h5, ← h6]
    have hx := hb s x.2 h7
    refine ⟨s, x.2, h4, h7, ?_⟩
    rw [ite_eq_left h6]
    cases b
    · simp only [ite_false, Bool.false_eq_true]
      rw [Int.natCast_mod, Nat.cast_sub (by omega), Nat.cast_add, ← sub_eq_add_neg, Int.sub_emod_emod,
        show (q.run.slot : ℤ) - (q.run.slot + q.run.filling.1 - x.2) = x.2 - q.run.filling.1 by ring, Int.sub_emod_right,
        Int.emod_eq_of_lt (by omega) (by omega)]
    · simp only [ite_true]
      rw [Int.natCast_mod, Nat.cast_sub (by omega), Nat.cast_add, Int.add_emod_emod,
        show (q.run.slot : ℤ) + (x.2 + q.run.filling.1 - q.run.slot) = x.2 + q.run.filling.1 by ring, Int.add_emod_right,
        Int.emod_eq_of_lt (by omega) (by omega)]

end CriticalFK.P1928
