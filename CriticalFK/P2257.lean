import CriticalFK.P2257Lone
import CriticalFK.P2257Jump
import CriticalFK.P2180Plan

/-! P2257: **`P2180.Gap4`**, jumps consume single slots. For a passage P and a negative jump or slice Q: either the active slot before the jump is no slot of P, and then at most the paired slot is common (`active_off`), or P ends at the jump,
and then the active slot has the number 0 in P and the paired slot has the size of the jump (`lone_jump`). -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped Classical ENNReal NNReal
namespace CriticalFK.P2257
open I01 S08 P799 P961 P965 P1645 P872 P865 P1514 P1647 P2180
open P873 (IsCentral)
open P1644 (Set3)

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {m : MosaicMarks} {n n' : S12.Address} {h : ℕ}

section
variable (E : Env p ω h m) (S : Set3 p ω m) {i0 : ℕ} {t u : MosaicTime} (hi : (mosaicRequests h)[i0]? = some (.sweep n t u)) (s0 : F14.Side)
  {i : ℕ} {r : MosaicRequest} (hi' : (mosaicRequests h)[i]? = some r) (ha : r.address = n') (hj : r.isJump = true)
include E S hi hi' ha hj

/-- **The active slot before a jump is no slot of the passage**, or the passage ends at the jump. -/
theorem active_off : (n' = n ∧ ∀ᶠ j in atTop, stp p ω h m n u j = stp p ω h m n (.beforeJump i) j) ∨
    ∀ᶠ j in atTop, ∀ y, mosaicState (p.finite j ω) n' (stp p ω h m n' (.beforeJump i) j) = some y → y.frame.active ∉ Lb (newLabels (p.finite j ω) (p.scale j) h m n t u s0) := by
  have T := typ_of E.set
  have hnc : ¬ IsCentral (.sweep n t u) := by rintro ⟨_, _, h⟩; cases h
  have h0 : ¬ IsCentral r := by rintro ⟨_, _, rfl⟩; cases hj
  have hn : Named (mosaicRequests h) n := named_of_occurs (occurs_of hi hnc)
  have hn' : Named (mosaicRequests h) n' := ha ▸ named_of_occurs (occurs_of hi' h0)
  have cu : IsCut h n u := .sweep_last (List.mem_of_getElem? hi)
  have mem : ∀ᶠ j in atTop, ∃ c z w, mosaicCaller (p.finite j ω) n = some c ∧ 0 < (mosaicTrace (p.finite j ω) n).length ∧ mosaicState (p.finite j ω) n (stp p ω h m n t j) = some z ∧
      mosaicState (p.finite j ω) n (stp p ω h m n u j) = some w ∧ stp p ω h m n t j < stp p ω h m n u j ∧
      ∀ v ∈ Lb (newLabels (p.finite j ω) (p.scale j) h m n t u s0), v ∈ w.disk.boundary ∧ v ∉ z.disk.boundary := by
    filter_upwards [sweep_states E hi] with j ⟨c, z, w, h1, h2, h3, h4, h5⟩
    refine ⟨c, z, w, h1, h2, h3, h4, h5, fun v hv => ?_⟩
    rw [newLabels_eq h3 h4] at hv
    obtain ⟨⟨v, d⟩, h6, rfl⟩ := List.mem_map.1 hv
    obtain ⟨h7, h8⟩ := List.mem_filter.1 h6
    refine ⟨(mem_boundary (valid_state h1 h2 h4)).2 ?_, by simpa using h8⟩
    rcases mem_sideLabels.1 h7 with ⟨-, h9⟩ | ⟨k, -, h9⟩
    · exact .inl h9
    · exact .inr (.inr ⟨s0, k, h9⟩)
  by_cases e1 : n' = n
  · subst e1
    have ev : ∀ᶠ j in atTop, vl p ω h m n' (.last i0) j = stp p ω h m n' u j ∧ vl p ω h m n' (.first i) j = stp p ω h m n' (.beforeJump i) j := by
      filter_upwards [jump_facts E hi' ha hj] with j ⟨_, _, _, _, _, _, _, _, _, k⟩
      exact ⟨by rw [vl, P1514.val, lastAt_eq hi]; rfl, by rw [vl, P1514.val, firstAt_eq hi']; exact k⟩
    rcases order T hn (u := .last i0) (w := .first i) ⟨_, hi, rfl, .inl rfl⟩ ⟨r, hi', ha, .inr (.inl hj)⟩ with k | k | k
    · refine .inr ?_
      filter_upwards [mem, fresh_active E hi' ha hj S cu (by filter_upwards [k, ev] with j a b; rwa [b.1, b.2] at a)] with j ⟨c, z, w, h1, h2, h3, h4, h5, h6⟩ k1 y hy hm
      exact k1 w y h4 hy (h6 _ hm).1
    · exact .inl ⟨rfl, by filter_upwards [k, ev] with j a b; rwa [b.1, b.2] at a⟩
    · refine .inr ?_
      filter_upwards [mem, k, ev] with j ⟨c, z, w, h1, h2, h3, h4, h5, h6⟩ a b y hy hm
      rw [b.1, b.2] at a
      exact active_gone h1 a hy h4 (h6 _ hm).1
  refine .inr ?_
  by_cases e2 : ∃ s, Under (P873.child n s) n'
  · filter_upwards [mem, fresh_active E hi' ha hj S .start (jump_pos E hi' ha hj), jump_facts E hi' ha hj, sit_ev T] with j ⟨c, z, w, h1, h2, h3, h4, h5, h6⟩ k1 ⟨c', y', e, k2, k3, _, _⟩ Q y hy hm
    have hs : mosaicState (p.finite j ω) n' 0 = some _ := P874.requestState_zero k2
    exact k1 _ y hs hy (none_above Q hn k2 hs hy (Nat.zero_le _) h4 (.inr e2) ((mem_boundary (valid_state k2 k3 hy)).2 (.inl rfl)) (h6 _ hm).1)
  · filter_upwards [mem, jump_facts E hi' ha hj, sit_ev T, E.adm] with j ⟨c, z, w, h1, h2, h3, h4, h5, h6⟩ ⟨c', y', e, k2, k3, _, _⟩ Q hA y hy hv
    have hm : y.frame.active ∈ y.disk.boundary := (mem_boundary (valid_state k2 k3 hy)).2 (.inl rfl)
    rcases nest Q (births_of Q (adm_of hA).unique) hn hn' with k | k | k | k
    · exact e1 k.symm
    · exact e2 k
    · exact (h6 _ hv).2 (none_above Q hn' h1 h3 h4 h5.le hy (.inr k) (h6 _ hv).1 hm)
    · obtain ⟨d, hd, e⟩ := mem_name h1 h4 (h6 _ hv).1
      obtain ⟨d', hd', e'⟩ := mem_name k2 hy hm
      obtain rfl := P656.sideNumber_injective (e.trans e'.symm)
      exact Set.disjoint_left.mp k hd hd'

/-- **The contacts of a passage and a jump are single.** -/
theorem lone_jump (k : ℕ) : Lone (fun j => newLabels (p.finite j ω) (p.scale j) h m n t u s0) fun j => chartInterface (p.finite j ω) (p.scale j) h m (i,false,k) := by
  intro N
  have G := sweep_states E hi
  have R := jump_reads E hi' ha hj k
  have one : ∀ᶠ j in atTop, One (newLabels (p.finite j ω) (p.scale j) h m n t u s0) := by
    filter_upwards [G] with j ⟨c, z, w, h1, h2, h3, h4, h5⟩
    rw [newLabels_eq h3 h4]
    exact (one_side (valid_state h1 h2 h4).2.1 s0).filter _
  have pair : ∀ {j : ℕ} {z e} {v v' : ℕ}, (∃ s q, e.step = .bridge s q ∧ (z.frame.sideList s)[(e.after.frame.sideList s).length + 1]? = some v) →
      (∃ s q, e.step = .bridge s q ∧ ((z : PeelState (ST1.representative (p.finite j ω).2.1.1.1)).frame.sideList s)[((e : PeelEvent (ST1.representative (p.finite j ω).2.1.1.1)).after.frame.sideList s).length + 1]? = some v') → v = v' := by
    rintro j z e v v' ⟨s, q, k1, k2⟩ ⟨s', q', k1', k2'⟩
    rw [k1] at k1'; cases k1'
    exact Option.some.inj (k2.symm.trans k2')
  rcases active_off E S hi s0 hi' ha hj with ⟨rfl, hu⟩ | off
  · filter_upwards [G, R, one, hu, bridge_large E hi' ha hj (N + 1)] with j ⟨c, z, w, h1, h2, h3, h4, h5⟩ ⟨c', y, e, k1, k2, k3, k4⟩ o hu big d d' b b' ⟨v, q1, q2⟩ ⟨v', q1', q2'⟩
    obtain ⟨b0, r1⟩ := k4 v b q2
    obtain ⟨-, r2⟩ := k4 v' b' q2'
    refine ⟨b0, ?_⟩
    have hy : mosaicState (p.finite j ω) n' (stp p ω h m n' (.beforeJump i) j) = some y := k3.1
    rw [← hu] at hy
    cases h4.symm.trans hy
    obtain ⟨-, m1, m2, -⟩ := sweep_side h1 h2 h5.le h3 h4 s0 (newLabels_eq h3 h4)
    -- the active slot has the number 0, the paired one a large number
    have far : ∀ {v v' d d' : ℕ}, (v,d) ∈ newLabels (p.finite j ω) (p.scale j) h m n' t u s0 → (v',d') ∈ newLabels (p.finite j ω) (p.scale j) h m n' t u s0 → v = w.frame.active →
        (∃ s q, e.step = .bridge s q ∧ (w.frame.sideList s)[(e.after.frame.sideList s).length + 1]? = some v') → d = 0 ∧ N < d' := by
      rintro v v' d d' g1 g2 rfl ⟨s, q, g3, g4⟩
      have g5 := ((m2 d).1 ⟨d, rfl, g1⟩).1
      obtain ⟨rfl, -, -, g6⟩ := (m1 s _ d').1 ⟨_, v', d', rfl, rfl, g4, g2⟩
      have g7 := (bridge_eats k1 k2 k3.1 k3.2 g3).2.1
      have g8 := big w e s q k3 g3
      rw [sideLen_eq h4] at g6
      omega
    rcases r1 with r1 | r1 <;> rcases r2 with r2 | r2
    · subst r1; subst r2; exact .inl (o _ _ _ q1 q1')
    · obtain ⟨x1, x2⟩ := far q1 q1' r1 r2
      exact .inr (by rw [lt_abs]; omega)
    · obtain ⟨x1, x2⟩ := far q1' q1 r2 r1
      exact .inr (by rw [lt_abs]; omega)
    · obtain rfl := pair r1 r2; exact .inl (o _ _ _ q1 q1')
  · filter_upwards [R, one, off] with j ⟨c', y, e, k1, k2, k3, k4⟩ o off d d' b b' ⟨v, q1, q2⟩ ⟨v', q1', q2'⟩
    have no : ∀ {v d : ℕ}, (v,d) ∈ newLabels (p.finite j ω) (p.scale j) h m n t u s0 → v ≠ y.frame.active := by
      rintro v d g rfl; exact off y k3.1 (List.mem_map.2 ⟨_, g, rfl⟩)
    obtain ⟨b0, r1⟩ := k4 v b q2
    obtain ⟨-, r2⟩ := k4 v' b' q2'
    obtain rfl := pair (r1.resolve_left (no q1)) (r2.resolve_left (no q1'))
    exact ⟨b0, .inl (o _ _ _ q1 q1')⟩
end

/-- **`P2180.Gap4`.** The two hypotheses are the named steps of `P2180.Gap5_plan`. -/
theorem Gap4_of (hT : CriticalFK.S48.TreeExists) (hF : CriticalFK.S48.FanTheorem) : CriticalFK.P2180.Gap4 := by
  intro Ω _ _ y hy q _ K W _ _
  have hp : IsMarkedPrimaryExtraction y.primary := P591.marked_of_surface .free y hy
  have : SFinite mosaicMarkLaw := P599.marks_sfinite
  have hS : ∀ᵐ ω ∂y.primary.law, ∀ᵐ u ∂mosaicMarkLaw, Set3 y.primary ω u := Measure.ae_ae_of_ae_prod (p := fun z => Set3 y.primary z.1 z.2) (P1644.set3_ae hT hF (.inl hp.1) hp.2)
  refine ⟨_, univ, (envs hT hF (.inl hp.1) hp.2).and hS, .of_forall fun _ => trivial, fun ω hω r _ _ => ?_⟩
  filter_upwards [hω.1, hω.2] with u h1 S e J π ok a i P s j Q sp sq hP hQ k hk l _
  have E : Env y.primary ω e.1.key.requests u := h1 _ (P2176.ok_admitted ok)
  have rP := P2176.spot_reads ok sp
  have rQ := P2176.spot_reads ok sq
  obtain ⟨A, t, t', hi⟩ : ∃ A t t', (mosaicRequests e.1.key.requests)[i]? = some (.sweep A t t') := by
    cases P with
    | sweep a c d => obtain ⟨A, t, t', h, -⟩ := rP; exact ⟨A, t, t', h⟩
    | _ => exact hP.elim
  obtain ⟨r', hj, hr⟩ : ∃ r', (mosaicRequests e.1.key.requests)[j]? = some r' ∧ r'.isJump = true := by
    cases Q with
    | bridge a c => obtain ⟨A, ε, h, -⟩ := rQ; exact ⟨_, h, rfl⟩
    | slice a c d f => obtain ⟨A, ε, t, t', h, -⟩ := rQ; exact ⟨_, h, rfl⟩
    | _ => exact hQ.elim
  obtain ⟨s0, hs⟩ : ∃ s0, ∀ x P, chartInterface x P e.1.key.requests u (i,true,k) = newLabels x P e.1.key.requests u A t t' s0 := by
    have e1 : ∀ x P, chartInterface x P e.1.key.requests u (i,true,k) = ((match mosaicState x A (requestStep x P (mosaicRequests e.1.key.requests) u A t), mosaicState x A (requestStep x P (mosaicRequests e.1.key.requests) u A t') with
        | some z, some w => w.freshSides z.disk.boundary
        | _, _ => [])[k]?).getD [] := fun x P => by rw [interface_eq x P hi]; rfl
    refine ⟨if k = 0 then .left else .right, fun x P => ?_⟩
    rw [e1, newLabels]
    interval_cases k <;> cases mosaicState x A (requestStep x P (mosaicRequests e.1.key.requests) u A t) <;> cases mosaicState x A (requestStep x P (mosaicRequests e.1.key.requests) u A t') <;> rfl
  have F := lone_jump E S hi s0 hj rfl hr l
  simp only [← hs] at F
  exact lone_drawn E.set.ready.base.scale (all_runny E hi hk j l) F

end CriticalFK.P2257
#print axioms CriticalFK.P2257.Gap4_of
#check (CriticalFK.P2257.Gap4_of : CriticalFK.S48.TreeExists → CriticalFK.S48.FanTheorem → CriticalFK.P2180.Gap4)
