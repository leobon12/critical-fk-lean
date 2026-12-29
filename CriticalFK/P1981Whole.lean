import CriticalFK.P1981One
import CriticalFK.P1981Double
import CriticalFK.P1647Main

/-! P1981. A disk which is kept whole as consumer: a birth reads its rim; a disk with the list of an earlier birth reads its rim from the first
slot up to its target, and from the end down to its target. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1981
open I01 S08 P799 P965 P1645 P872 P865 P1893
open P1647
open P1302 (callers childStep readsTarget)
open P1751 (requests)
open P873 (child)

variable {ch : FiniteChartCode} {Q : ℕ → ℝ} {M : ℕ → MosaicMarks} {X : ℕ → PalmSample} {n n' : S12.Address} {S : ℕ → List (ℕ × ℕ)}

/-- What a terminal at the start reads, by its formula. -/
def startInput (x : PalmSample) (c : FanCaller (ST1.representative x.2.1.1.1)) (k : ℕ) : List (ℕ × ℕ) :=
  let F := frameAt c.disk.boundary c.sourceIndex (c.disk.boundary.idxOf ((c.target x.2.1).getD c.active))
  ((if c.fresh = true then [c.disk.boundary.zipIdx] else [(F.active :: F.left.reverse ++ [F.target]).zipIdx, sideLabels F .right])[k]?).getD []

theorem start_input {x : PalmSample} {P : ℝ} {m : MosaicMarks} {i : ℕ} (hi : (requests ch)[i]? = some (.terminal n .start)) {c}
    (hc : mosaicCaller x n = some c) (k : ℕ) : chartInterface x P ch.key.requests m (i, false, k) = startInput x c k := by
  rw [interface_eq x P hi]
  change ((match mosaicState x n (requestStep x P (requests ch) m n .start) with
    | some w => if requestStep x P (requests ch) m n .start = 0 ∧ ((mosaicCaller x n).map fun c : FanCaller (ST1.representative x.2.1.1.1) => c.fresh).getD false = true then [w.disk.boundary.zipIdx] else
      [(w.frame.active :: w.frame.left.reverse ++ [w.frame.target]).zipIdx, sideLabels w.frame .right]
    | none => [])[k]?).getD [] = _
  have h0 : requestStep x P (requests ch) m n .start = 0 := rfl
  rw [h0, P874.requestState_zero hc, hc]
  simp only [true_and, Option.map_some, Option.getD_some, startInput]
  rfl

/-- A caller which is no birth: its source is the first slot, which lies on the rim of the birth. -/
theorem heir {x : PalmSample} {P : ℝ} {m : MosaicMarks} (D : Draft ch P m x) (hn : n ∈ callers ch) (hb : poolBirth x n ≠ n) {c}
    (hc : mosaicCaller x n = some c) : c.fresh = false ∧ c.sourceIndex = 0 ∧
      ∃ v, c.disk.boundary[0]? = some v ∧ c.active = v ∧ (c.target x.2.1 = none → v ∈ c.originalRim ∧ ∀ w ∈ c.disk.boundary, w ∈ c.originalRim → w = v) := by
  have hf : c.fresh = false := by
    cases hf : c.fresh with
    | false => rfl
    | true => exact absurd ((P1920.birth_iff (P1986.whole' D) hn).1 ((P1920.freshAt_eq hc).trans hf)) hb
  have h0 : c.sourceIndex = 0 := by
    have := (P1986.source_zero D hn hb).1
    simpa [sourceAt, hc] using this
  have K := kin D hn hc
  -- an entry of the list is left
  obtain ⟨t, ht⟩ : ∃ t, t ∈ c.eligible := by
    rcases P1921.kind (P1986.st' D) hn hc with ⟨D', b, rfl⟩ | ⟨s, l, d', e, sd, j, -, -, -, -, -, -, -, hs, -, hd, hd'⟩
    · cases hf
    · by_contra h
      have h1 : d'.eligible.filter (· ∈ e.child.boundary) = [] := by
        rw [hd] at h
        exact List.eq_nil_iff_forall_not_mem.2 fun t ht => h ⟨t, ht⟩
      have h2 : c.fresh = true := by
        rw [hd', detachedCaller, hs]; dsimp only
        rw [ite_eq_left h1]; rfl
      rw [hf] at h2; cases h2
  have hbd := K.valid.2.1 t ht
  have hl := List.length_pos_of_mem hbd
  refine ⟨hf, h0, _, List.getElem?_eq_getElem hl, by simp [FanCaller.active, h0, hl], fun hno => ?_⟩
  have ha : c.active = c.disk.boundary[0] := by simp [FanCaller.active, h0, hl]
  rw [← ha]
  have all : ∀ t ∈ c.eligible, t = c.active := by
    intro t ht
    by_contra hne
    have h1 := D.2.2.2.2.2.2.1 n hn c hc ⟨t, ht, hne⟩
    simp only [targetPoolIndex, hc] at h1
    split_ifs at h1 with hex
    · unfold FanCaller.target at hno
      rw [dite_eq_left hex] at hno
      obtain ⟨v, hv, -⟩ := Nat.find_spec hex
      rw [hv] at hno; cases hno
    · cases h1
  have hr := P1920.eligible_rim _ n rfl hc
  exact ⟨all t ht ▸ hr t ht, fun w h1 h2 => all w ((K.elig w h2).2 h1)⟩

theorem heir_target {x : PalmSample} {P : ℝ} {m : MosaicMarks} (D : Draft ch P m x) (hn : n ∈ callers ch) (hb : poolBirth x n ≠ n) {c}
    (hc : mosaicCaller x n = some c) : (c.target x.2.1 = none ∧ targetAt x n = 0 ∧ c.disk.boundary.idxOf ((c.target x.2.1).getD c.active) = 0) ∨
      ∃ T : ℕ, targetAt x n = T ∧ 0 < T ∧ T < c.disk.boundary.length ∧ c.disk.boundary.idxOf ((c.target x.2.1).getD c.active) = T := by
  obtain ⟨-, -, v, h1, h2, -⟩ := heir D hn hb hc
  have e : targetAt x n = c.disk.boundary.idxOf ((c.target x.2.1).getD c.active) := by simp [targetAt, hc]
  obtain ⟨B', hB⟩ : ∃ B', c.disk.boundary = v :: B' := by
    cases h : c.disk.boundary with
    | nil => simp [h] at h1
    | cons a l => exact ⟨l, by rw [h] at h1; rw [Option.some.inj h1]⟩
  cases ht : c.target x.2.1 with
  | none =>
    refine .inl ⟨rfl, ?_, ?_⟩
    · rw [e, ht, Option.getD_none, h2, hB]; simp
    · rw [Option.getD_none, h2, hB]; simp
  | some t =>
    obtain ⟨h3, h4⟩ := P656.target_spec ht
    refine .inr ⟨_, by rw [e, ht, Option.getD_some], ?_, List.idxOf_lt_length_iff.2 ((mosaic_valid hc).2.1 t h3), rfl⟩
    rw [hB, Nat.pos_iff_ne_zero]
    intro h5
    rw [List.idxOf_eq_zero_iff_eq_nil_or_head_eq] at h5
    rcases h5 with h5 | h5
    · cases h5
    · exact h4 (h2.trans (by simpa using h5)).symm

/-- **A birth which is kept whole.** -/
theorem use_birth (E : Env ch Q M X) (hn : n ∈ callers ch) (hb : poolBirth (X 0) n = n) {i : ℕ} (hi : (requests ch)[i]? = some (.terminal n .start)) (k : ℕ)
    (hA : Apart ch Q M X S n .start ∨ RimOK ch Q M X S n) (hS : ∀ᶠ j in atTop, (S j).Pairwise fun a b => a.2 < b.2) :
    Settled S fun j => chartInterface (X j) (Q j) ch.key.requests (M j) (i, false, k) := by
  have e : ∀ᶠ j in atTop, ∃ c, mosaicCaller (X j) n = some c ∧ chartInterface (X j) (Q j) ch.key.requests (M j) (i, false, k) = ([c.disk.boundary.zipIdx][k]?).getD [] := by
    refine .of_forall fun j => ?_
    obtain ⟨c, hc⟩ := caller (E.draft j) hn
    have hf : c.fresh = true := (P1920.freshAt_eq hc).symm.trans ((P1920.birth_iff (P1986.whole' (E.draft j)) hn).2 ((birth_eq E hn j).trans hb))
    exact ⟨c, hc, by rw [start_input hi hc, startInput]; rw [ite_eq_left hf]⟩
  rcases k with - | k
  · exact rim_fixed E hn hA hS e
  · exact empty_fixed (e.mono fun j ⟨c, h1, h2⟩ => h2)

/-- **A disk which is kept whole and has the list of an earlier birth.** -/
theorem use_heir (E : Env ch Q M X) (hn : n ∈ callers ch) (hr : ¬ readsTarget ch n) (hb : poolBirth (X 0) n ≠ n) {i : ℕ}
    (hi : (requests ch)[i]? = some (.terminal n .start)) (k : ℕ)
    (hA : Apart ch Q M X S n .start ∨ (RimOK ch Q M X S n ∧ Pure X S n)) (hS : ∀ᶠ j in atTop, (S j).Pairwise fun a b => a.2 < b.2)
    (hO : ∀ᶠ j in atTop, One (S j)) : Settled S fun j => chartInterface (X j) (Q j) ch.key.requests (M j) (i, false, k) := by
  have C := cls E hn
  have hb' : ∀ j, poolBirth (X j) n ≠ n := fun j => by rw [birth_eq E hn j]; exact hb
  have hT : ∀ y, KK ch Q M X n y → Sharp fun j => targetAt (X j) n - y j := E.loose n ⟨hn, hb, hr⟩
  have hN : KK ch Q M X n fun j => rimLen (X j) n := .rim n
  choose c hc using fun j => caller (E.draft j) hn
  have hi' : ∀ j, chartInterface (X j) (Q j) ch.key.requests (M j) (i, false, k) =
      ([((frameAt (c j).disk.boundary 0 ((c j).disk.boundary.idxOf (((c j).target (X j).2.1).getD (c j).active))).active ::
        (frameAt (c j).disk.boundary 0 ((c j).disk.boundary.idxOf (((c j).target (X j).2.1).getD (c j).active))).left.reverse ++
        [(frameAt (c j).disk.boundary 0 ((c j).disk.boundary.idxOf (((c j).target (X j).2.1).getD (c j).active))).target]).zipIdx,
        sideLabels (frameAt (c j).disk.boundary 0 ((c j).disk.boundary.idxOf (((c j).target (X j).2.1).getD (c j).active))) .right][k]?).getD [] := fun j => by
    obtain ⟨h1, h2, -⟩ := heir (E.draft j) hn (hb' j) (hc j)
    rw [start_input hi (hc j), startInput]
    rw [ite_eq_right (by rw [h1]; exact Bool.false_ne_true), h2]
  have hnd := fun j => P656.boundary_nodup _ (mosaic_valid (hc j)).1
  have hlen : ∀ j, rimLen (X j) n = (c j).disk.boundary.length := fun j => by simp [rimLen, hc j]
  by_cases hk : 2 ≤ k
  · refine empty_fixed (.of_forall fun j => ?_)
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [hi' j, Nat.add_comm]; rfl
  -- the labels on the rim
  obtain ⟨τ, hτ, hR⟩ : ∃ τ : ℤ, (τ = 1 ∨ τ = -1) ∧ Arcs3 (KK ch Q M X n) τ fun j k d => Rel (c j).disk.boundary (S j) k d := by
    rcases hA with hA | ⟨A, -⟩
    · refine ⟨1, .inl rfl, .none ?_⟩
      filter_upwards [hA] with j h1 k d ⟨p, v, e, _, _, h2, h3⟩
      exact h1 _ (P874.requestState_zero (hc j)) v (List.mem_map.2 ⟨_, h3, rfl⟩) (List.mem_of_getElem? h2)
    · obtain ⟨τ, hτ, a⟩ := A.rim
      have e : ∀ᶠ j in atTop, ∀ k d, (∃ c', mosaicCaller (X j) n = some c' ∧ Rel c'.disk.boundary (S j) k d) ↔ Rel (c j).disk.boundary (S j) k d := by
        refine .of_forall fun j k d => Iff.intro ?_ fun h => ⟨_, hc j, h⟩
        rintro ⟨c', h1, h2⟩
        cases (hc j).symm.trans h1
        exact h2
      exact ⟨τ, hτ, a.congr e⟩
  have h0 : (∀ᶠ j in atTop, targetAt (X j) n = 0) ∨ ∀ᶠ j in atTop, targetAt (X j) n ≠ 0 := by
    rcases hT _ (C.const 0) with ⟨z, hz⟩ | hz | hz
    · by_cases hz0 : z = 0
      · exact .inl (hz.mono fun j hj => by have hj : targetAt (X j) n - 0 = z := hj; omega)
      · exact .inr (hz.mono fun j hj => by have hj : targetAt (X j) n - 0 = z := hj; omega)
    · exact .inr ((hz.eventually_gt_atTop 0).mono fun j hj => by omega)
    · exact .inr ((hz.eventually_lt_atBot 0).mono fun j hj => by omega)
  rcases h0 with h0 | h0
  · -- no target
    have G : ∀ᶠ j in atTop, ∃ v, (c j).disk.boundary[0]? = some v ∧ (v ∈ (c j).originalRim ∧ ∀ w ∈ (c j).disk.boundary, w ∈ (c j).originalRim → w = v) ∧
        chartInterface (X j) (Q j) ch.key.requests (M j) (i, false, k) = ([((c j).disk.boundary ++ [v]).zipIdx, [(v, 0)]][k]?).getD [] := by
      filter_upwards [h0] with j h0
      obtain ⟨-, -, v, h3, -, h4⟩ := heir (E.draft j) hn (hb' j) (hc j)
      rcases heir_target (E.draft j) hn (hb' j) (hc j) with ⟨h5, -, h6⟩ | ⟨T, h5, h6, -⟩
      · refine ⟨v, h3, h4 h5, ?_⟩
        rw [hi' j, h6, (frame_zero h3).1, (frame_zero h3).2]
      · omega
    have hR0 : ∀ j (y : ℤ), Rel (c j).disk.boundary (S j) 0 y → ∀ v, (c j).disk.boundary[0]? = some v → ∃ e : ℕ, (e : ℤ) = y ∧ (v, e) ∈ S j := by
      rintro j y ⟨p, w, e, h1, h2, h3, h4⟩ v hv
      obtain rfl : p = 0 := by exact_mod_cast h1
      cases h3.symm.trans hv; exact ⟨e, h2, h4⟩
    have hk' : k = 0 ∨ k = 1 := by omega
    rcases hk' with rfl | rfl
    · rcases first_place C hR with ⟨y, hy, h1⟩ | h1
      · -- the first slot has a label
        refine double_fixed (y := y) (p := fun j => rimLen (X j) n) (C.sharp (C.neg hy)) (C.sharp (C.sub hN hy)) ?_
        rcases hA with hA | ⟨-, hP⟩
        · obtain ⟨j, h1, h2, v, h3, -⟩ := (h1.and (hA.and G)).exists
          obtain ⟨e, -, h4⟩ := hR0 j _ h1 v h3
          exact (h2 _ (P874.requestState_zero (hc j)) v (List.mem_map.2 ⟨_, h4, rfl⟩) (List.mem_of_getElem? h3)).elim
        filter_upwards [h1, G, hS, hO, hP] with j h1 ⟨v, h3, ⟨h4, h5⟩, h6⟩ h7 h8 h9
        obtain ⟨e, he, h10⟩ := hR0 j _ h1 v h3
        have hv := List.mem_of_getElem? h3
        have hv' : v ∈ Lb (S j) := List.mem_map.2 ⟨_, h10, rfl⟩
        have h11 := (h9 _ (hc j)).resolve_right fun h => h v hv' hv h4
        refine ⟨by rw [hlen]; exact_mod_cast List.length_pos_of_mem hv, fun r => ?_⟩
        rw [h6, hlen, ← he]
        exact double_values h7 h8 (hnd j) h3 h10 (fun w hw hw' => h5 w hw' (h11 w hw hw')) r
      · -- no label there: as if the first slot were not repeated
        have hS' : Settled S fun j => (c j).disk.boundary.zipIdx := by
          have := hR.comp C (.inl rfl) hτ (C.const 0)
          rw [mul_one] at this
          refine Arcs3.fixed C hτ hS (.of_forall fun j v b b' a a' => zipIdx_unique (hnd j) a a') (this.congr (.of_forall fun j d b => ?_))
          constructor
          · rintro ⟨k, ⟨q, v, e, rfl, rfl, h8, h9⟩, rfl⟩
            exact ⟨v, e, q, h9, List.mem_zipIdx_iff_getElem?.2 h8, rfl, by simp⟩
          · rintro ⟨v, e, q, h9, h8, rfl, rfl⟩
            exact ⟨q, ⟨q, v, e, rfl, rfl, List.mem_zipIdx_iff_getElem?.1 h8, h9⟩, by simp⟩
        refine Settled.congr' hS' ?_
        filter_upwards [h1, G] with j h1 ⟨v, h3, _, h6⟩ r
        refine values_congr (fun a ha => ?_) r
        rw [h6]
        have : a.1 ≠ v := by
          rintro rfl
          exact h1 a.2 ⟨0, a.1, a.2, rfl, rfl, h3, ha⟩
        change ((((c j).disk.boundary ++ [v]).zipIdx).filter _) = _
        rw [List.zipIdx_append, List.filter_append]
        simp [this.symm]
    · refine Arcs3.fixed C (.inl rfl) hS ?_ ((hR.point C (.inl rfl) hτ (C.const 0) (C.const 0)).congr ?_)
      · filter_upwards [G] with j ⟨v, h3, _, h6⟩ w b b' h7 h8
        rw [h6] at h7 h8
        have h7 := List.mem_singleton.1 h7; have h8 := List.mem_singleton.1 h8
        rw [Prod.mk.injEq] at h7 h8
        exact h7.2.trans h8.2.symm
      · filter_upwards [G] with j ⟨v, h3, _, h6⟩ d b
        rw [h6]
        constructor
        · rintro ⟨h7, rfl⟩
          obtain ⟨e, h8, h9⟩ := hR0 j d h7 v h3
          exact ⟨v, e, 0, h9, List.mem_singleton_self _, h8, rfl⟩
        · rintro ⟨w, e, b', h7, h8, rfl, rfl⟩
          have h8 := List.mem_singleton.1 h8
          rw [Prod.mk.injEq] at h8
          obtain ⟨rfl, rfl⟩ := h8
          exact ⟨⟨0, w, e, rfl, rfl, h3, h7⟩, rfl⟩
  · -- a target
    have G : ∀ᶠ j in atTop, ∃ T : ℕ, targetAt (X j) n = T ∧ 0 < T ∧ T < (c j).disk.boundary.length ∧
        chartInterface (X j) (Q j) ch.key.requests (M j) (i, false, k) =
          ([((c j).disk.boundary.take (T + 1)).zipIdx, sideLabels (frameAt (c j).disk.boundary 0 T) .right][k]?).getD [] := by
      filter_upwards [h0] with j h0
      rcases heir_target (E.draft j) hn (hb' j) (hc j) with ⟨-, h5, -⟩ | ⟨T, h5, h6, h7, h8⟩
      · exact (h0 h5).elim
      · exact ⟨T, h5, h6, h7, by rw [hi' j, h8, frame_left h6 h7]⟩
    have hk' : k = 0 ∨ k = 1 := by omega
    rcases hk' with rfl | rfl
    · refine cut_fixed C hT hτ (.inl rfl) (C.const 0) hS ?_ hR True False ?_
      · filter_upwards [G] with j ⟨T, _, _, _, h4⟩ v b b' h5 h6
        rw [h4] at h5 h6
        exact zipIdx_unique ((hnd j).sublist (List.take_sublist _ _)) h5 h6
      · filter_upwards [G] with j ⟨T, h1, h2, h3, h4⟩ d b
        rw [h4, h1]
        simp only [ite_true, false_and, or_false, zero_add, one_mul]
        change (∃ v d' b' : ℕ, (v, d') ∈ S j ∧ (v, b') ∈ ((c j).disk.boundary.take (T + 1)).zipIdx ∧ _) ↔ _
        constructor
        · rintro ⟨v, e, q, h9, h8, rfl, rfl⟩
          have h8 := List.mem_zipIdx_iff_getElem?.1 h8
          have h10 := (List.getElem?_eq_some_iff.1 h8).1
          rw [List.length_take] at h10
          rw [List.getElem?_take_of_lt (by omega)] at h8
          exact ⟨q, ⟨q, v, e, rfl, rfl, h8, h9⟩, by omega, rfl⟩
        · rintro ⟨k, ⟨q, v, e, rfl, rfl, h8, h9⟩, h10, rfl⟩
          exact ⟨v, e, q, h9, List.mem_zipIdx_iff_getElem?.2 (by rw [List.getElem?_take_of_lt (by omega)]; exact h8), rfl, rfl⟩
    · have mem : ∀ᶠ j in atTop, ∃ T : ℕ, targetAt (X j) n = T ∧ ∀ v b, (v, b) ∈ chartInterface (X j) (Q j) ch.key.requests (M j) (i, false, 1) ↔
          (∃ k, T < k ∧ (c j).disk.boundary[k]? = some v ∧ b + k = (c j).disk.boundary.length) ∨ ((c j).disk.boundary[0]? = some v ∧ b = 0) := by
        filter_upwards [G] with j ⟨T, h1, h2, h3, h4⟩
        refine ⟨T, h1, fun v b => ?_⟩
        rw [h4]; exact frame_right h2 h3 v b
      refine cut_fixed C hT hτ (.inr rfl) hN hS ?_ hR False True ?_
      · filter_upwards [mem] with j ⟨T, _, h4⟩ v b b' h5 h6
        have inj : ∀ {p q : ℕ}, (c j).disk.boundary[p]? = some v → (c j).disk.boundary[q]? = some v → p = q := fun {p q} a a' =>
          (List.Nodup.getElem?_inj (List.getElem?_eq_some_iff.1 a).1 (hnd j)).1 (a.trans a'.symm)
        rcases (h4 v b).1 h5 with ⟨p, a1, a2, a3⟩ | ⟨a2, a3⟩ <;> rcases (h4 v b').1 h6 with ⟨q, b1, b2, b3⟩ | ⟨b2, b3⟩ <;>
          have := inj a2 b2 <;> omega
      · filter_upwards [mem] with j ⟨T, h1, h4⟩ d b
        simp only [h4, h1, ite_false, true_and]
        constructor
        · rintro ⟨v, e, q, h9, ⟨p, a1, a2, a3⟩ | ⟨a2, rfl⟩, rfl, rfl⟩
          · exact .inl ⟨p, ⟨p, v, e, rfl, rfl, a2, h9⟩, by omega, by rw [hlen]; omega⟩
          · exact .inr ⟨⟨0, v, e, rfl, rfl, a2, h9⟩, rfl⟩
        · rintro (⟨k, ⟨q, v, e, rfl, rfl, h8, h9⟩, h10, rfl⟩ | ⟨⟨q, v, e, h7, rfl, h8, h9⟩, rfl⟩)
          · have := (List.getElem?_eq_some_iff.1 h8).1
            exact ⟨v, e, (c j).disk.boundary.length - q, h9, .inl ⟨q, by omega, h8, by omega⟩, rfl, by rw [hlen]; omega⟩
          · obtain rfl : q = 0 := by exact_mod_cast h7
            exact ⟨v, e, 0, h9, .inr ⟨h8, rfl⟩, rfl, rfl⟩

end CriticalFK.P1981
