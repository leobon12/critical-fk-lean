import CriticalFK.P2017Band

/-! P2017. **A loose caller has many slots to choose from** (`room : Room`): the places which it may take are an interval of its rim, whose distances
to the two ends of the rim do not use the size of the bridge at which it was cut off. -/
noncomputable section
open Set Filter Topology
open scoped Classical
namespace CriticalFK.P2017
open I01 S03 S08 P965 P873 P1893 P1920 P1649 P1988
open P1986 (Run Comb RR ins Outside Move)
open P1302 (callers childStep readsTarget)
open P1751 (requests)
open P1514 (birthStep)

variable {c : FiniteChartCode} {Q : ℕ → ℝ} {M : ℕ → MosaicMarks} {X : ℕ → PalmSample} {s : ChartScales} {i₀ : ℕ} {n : S12.Address}

/-- The ends of the interval, without the size of the bridge number i₀. -/
def Slack (c : FiniteChartCode) (Q : ℕ → ℝ) (M : ℕ → MosaicMarks) (X : ℕ → PalmSample) (i₀ : ℕ) (n : S12.Address) (u v : ℕ → ℤ) : Prop :=
  Cf c Q M X (ins c (Q 0) (M 0) (X 0) n) i₀ u ∧ Cf c Q M X (ins c (Q 0) (M 0) (X 0) n) i₀ v ∧ (∀ᶠ j in atTop, SlackAt (X j) n (u j) (v j)) ∧
    (poolBirth (X 0) n = n → u = 0 ∧ v = 0)

/-- **One generation.** -/
theorem slack_step (H : Run c Q M X s) {t : ℕ} (hs : child n t ∈ callers c) (hf : poolBirth (X 0) (child n t) ≠ child n t) {i r σ}
    (K : ∀ j, P1981.Kid c (Q j) (M j) (X j) n t i r)
    (B : ∀ᶠ j in atTop, ∃ z e k, BornAt (X j) (Q j) c.key.requests (M j) n (child n t) i z e ∧ (mosaicTrace (X j) n)[birthStep (X j) n t]? = some e ∧
      e.step = .bridge σ k ∧ stp c (Q j) (M j) (X j) n (.afterJump i) = birthStep (X j) n t + 1 ∧ rimLen (X j) (child n t) = k)
    (hN : Spare c (Q 0) (M 0) (X 0) n (stp c (Q 0) (M 0) (X 0) n (.beforeJump i)) i₀) {u v : ℕ → ℤ} (S : Slack c Q M X i₀ n u v) :
    ∃ u' v', Slack c Q M X i₀ (child n t) u' v' := by
  have E := H.firm
  have hn := P1981.kid_reads (H.draft 0) hs
  have hm := P1920.reads_mem hn
  obtain ⟨S1, S2, S3, S4⟩ := S
  have cb : IsCut c.key.requests n (.beforeJump i) := .before (K 0).get (K 0).addr (K 0).jump
  have hA : Outside c n (ins c (Q 0) (M 0) (X 0) n) := P1986.outside_ins _ _
  have b1 := fun τ => side_cb' H hm hA τ hN _ (.beforeJump i) cb le_rfl rfl
  have b2 := fun τ => low_cb' H hm hA τ hN .start _ (.beforeJump i) cb le_rfl (Nat.zero_le _) rfl
  have w1 := (b1 σ).sub (b2 σ)
  have hf' : ∀ j, poolBirth (X j) (child n t) ≠ child n t := fun j => by rw [(E.alike 0 j).birth _ hs]; exact hf
  have hb : ∀ j, poolBirth (X j) n = poolBirth (X 0) n := fun j => (E.alike 0 j).birth _ hm
  have src : ∀ j, poolBirth (X j) n ≠ n → sourceAt (X j) n = 0 := fun j h => (span_ex E hm (by rw [← hb j]; exact h)).1 j
  have e1 : ∀ j, stp c (Q j) (M j) (X j) n (.beforeJump i) = birthStep (X j) n t := fun j => (K j).step
  rw [← ins_child (H.draft 0) hs hf] at S1 S2 b1 w1
  have mx : ∀ {y y' : ℕ → ℤ}, Cf c Q M X (ins c (Q 0) (M 0) (X 0) (child n t)) i₀ y → Cf c Q M X (ins c (Q 0) (M 0) (X 0) (child n t)) i₀ y' →
      Cf c Q M X (ins c (Q 0) (M 0) (X 0) (child n t)) i₀ fun j => max (y j) (y' j) := fun h h' =>
    ((h.neg.min (H.free _) h'.neg).neg).congr (.of_forall fun j => by omega)
  cases σ with
  | left =>
    refine ⟨_, _, mx w1 ((S1.add (b1 .left)).subc 1), .const _ _ 0, ?_, fun h => absurd h hf⟩
    filter_upwards [S3, B] with j h ⟨z, e, k, _, b2, b3, _⟩
    have h := slack_child (H.draft j) hs (hf' j) h (src j) (fun h => by obtain ⟨h1, h2⟩ := S4 ((hb j).symm.trans h); rw [h1, h2]; exact ⟨rfl, rfl⟩) b2 b3
    simp only [ite_true] at h
    convert h using 1
    rw [e1]
    change max ((_ : ℤ) - _ - (P965.low (X j) n 0 _ _ - _)) _ = _
    congr 1 <;> ring
  | right =>
    refine ⟨_, _, .const _ _ 0, mx w1 ((b1 .right).add S2), ?_, fun h => absurd h hf⟩
    filter_upwards [S3, B] with j h ⟨z, e, k, _, b2, b3, _⟩
    have h := slack_child (H.draft j) hs (hf' j) h (src j) (fun h => by obtain ⟨h1, h2⟩ := S4 ((hb j).symm.trans h); rw [h1, h2]; exact ⟨rfl, rfl⟩) b2 b3
    simp only [reduceCtorEq, ite_false] at h
    convert h using 1
    rw [e1]
    change max ((_ : ℤ) - _ - (P965.low (X j) n 0 _ _ - _)) _ = _
    congr 1; ring

/-- All callers above the one which is cut at the bridge number i₀. -/
theorem slack_all (H : Run c Q M X s) {r₀} (h0 : (requests c)[i₀]? = some r₀) : ∀ (k : ℕ) (n : S12.Address), n.length = k → n ∈ callers c →
    n.length ≤ r₀.address.length → ∃ u v, Slack c Q M X i₀ n u v := by
  have E := H.firm
  have fr : ∀ n ∈ callers c, poolBirth (X 0) n = n → ∃ u v, Slack c Q M X i₀ n u v := fun n hn hf =>
    ⟨0, 0, .const _ _ 0, .const _ _ 0, .of_forall fun j => slack_fresh (H.draft j) hn (by rw [(E.alike 0 j).birth _ hn]; exact hf), fun _ => ⟨rfl, rfl⟩⟩
  intro k
  induction k with
  | zero =>
    intro n h hn _
    obtain rfl := List.eq_nil_of_length_eq_zero h
    refine fr _ hn ?_
    by_contra hf
    exact (birth_parent (E.draft 0).2 hn hf).1 rfl
  | succ k ih =>
    intro n h hn hle
    by_cases hf : poolBirth (X 0) n = n
    · exact fr n hn hf
    obtain ⟨p1, p2, -⟩ := birth_parent (E.draft 0).2 hn hf
    obtain ⟨t, ht⟩ := P1596.child_of p1 p2
    have hl : n.dropLast.length = k := by rw [List.length_dropLast]; omega
    obtain ⟨u, v, S⟩ := ih n.dropLast hl (P1596.drop_mem hn p1 p2) (by omega)
    rw [ht] at hn hf ⊢
    obtain ⟨i, r, σ, K, B⟩ := bridge_at E hn hf
    refine slack_step H hn hf K B (fun i' t' u' hm _ e => ?_) S
    subst e
    have : r₀.address = n.dropLast := by
      cases hm with
      | sweep h => cases h0.symm.trans h; rfl
      | jump h h' _ => cases h0.symm.trans h; exact h'
    rw [this] at hle; omega

/-- **Many slots.** -/
theorem room : Room := by
  intro c Q M X s H a hl
  have E := H.firm
  obtain ⟨ha, hf, -⟩ := hl
  obtain ⟨p1, p2, -⟩ := birth_parent (E.draft 0).2 ha hf
  obtain ⟨t, ht⟩ := P1596.child_of p1 p2
  have hn := P1596.drop_mem ha p1 p2
  rw [ht] at ha hf ⊢
  set n := a.dropLast
  obtain ⟨i, r, σ, K, B⟩ := bridge_at E ha hf
  obtain ⟨u, v, S⟩ := slack_all H (K 0).get _ n rfl hn (by rw [(K 0).addr])
  obtain ⟨u, v, S1, S2, S3, -⟩ := slack_step H ha hf K B (fun i' t' u' hm hle e => by
    subst e
    cases hm with
    | sweep h => have := (K 0).jump; cases (K 0).get.symm.trans h; simp [MosaicRequest.isJump] at this
    | jump h h' h'' =>
      have := (P1986.move_lt (H.draft 0) (Move.jump h h' h'')).1
      omega) S
  -- the size of the bridge is a coordinate
  obtain ⟨n', ε, rfl⟩ := by_bridge (H.draft 0) ha hf (K 0)
  obtain ⟨q, hq⟩ := P1960.keyForm_one (P1960.bridge_mem (K 0).get)
  set A := ins c (Q 0) (M 0) (X 0) (child n t)
  have hR : ∀ᶠ j in atTop, rimLen (X j) (child n t) = RR c Q M X A (.inl q) j := by
    filter_upwards [B] with j ⟨z, e, k, b1, b2, b3, b4, b5⟩
    obtain ⟨z', e', g1, g2, -⟩ := P1986.jump_see (H.draft j) (K 0).get rfl
    rw [show (MosaicRequest.bridge n' ε).address = n from (K 0).addr] at g1
    cases b1.1.2.symm.trans g1.2
    have : P865.cutAt (X j) (Q j) (M j) c.key.requests i = k := P865.cutAt_eq (K 0).get g2 b3
    rw [b5, ← this]
    simp only [RR, P1986.rawOf, hq, P1986.corr, add_zero, chartCoordinates]; rfl
  obtain ⟨L, hL, hlim⟩ := Comb.not_fixed (y := fun j => rimLen (X j) (child n t) - v j - u j) (H.free A) (i := (.inl q : P1986.Ix c)) (E := Fb c i) ⟨q, rfl, hq⟩
    (one_ne_zero (α := ℤ)) ((S2.neg.sub S1).congr (hR.mono fun j hj => by rw [hj]; ring))
  obtain ⟨d, -, hD⟩ := shift_ex E ha hf
  have h0 := (span_ex E ha hf).1
  have hf' : ∀ j, poolBirth (X j) (child n t) ≠ child n t := fun j => by rw [(E.alike 0 j).birth _ ha]; exact hf
  have pos : ∀ᶠ j in atTop, 0 < rimLen (X j) (child n t) - v j - u j := by
    filter_upwards [S3] with j ⟨g1, g2, g3⟩
    obtain ⟨w, hw⟩ := elig_ex (H.draft j) ha (hf' j)
    obtain ⟨p, hp⟩ := hw.rim
    have := (g3 p (P1988.rim_lt hp)).1 ⟨w, hp, hw⟩
    omega
  have hQ : ∀ j, 0 < Q j := fun j => by linarith [H.one j]
  have hL0 : 0 < L := lt_of_le_of_ne (ge_of_tendsto hlim (pos.mono fun j h => div_nonneg (by exact_mod_cast h.le) (hQ j).le)) (Ne.symm hL)
  refine ⟨L / 2, by positivity, ?_⟩
  filter_upwards [S3, hD, hlim.eventually (lt_mem_nhds (show L / 2 + L / 4 < L by linarith)), H.scale.eventually_ge_atTop (4 / L)] with j ⟨g1, g2, g3⟩ hD h1 h2
  obtain ⟨e, he⟩ := P1981.caller (H.draft j) ha
  set S : Set ℕ := {w | P1925.May (X j) (poolBirth (X j) (child n t)) (child n t) w} with hS
  have fin : S.Finite := (finite_lt_nat e.originalRim.length).subset fun w hw => by
    obtain ⟨t, h, -⟩ := (may_own (H.draft j) ha he w).1 hw
    exact (List.getElem?_eq_some_iff.1 h).1
  have mem : ∀ p ∈ Finset.Ico (u j + 1).toNat (rimLen (X j) (child n t) - v j).toNat, ∃ w ∈ S, (w : ℤ) = p + d j := by
    intro p hp
    rw [Finset.mem_Ico] at hp
    have hpl : (p : ℤ) < rimLen (X j) (child n t) := by omega
    obtain ⟨w, hw, hE⟩ := (g3 p hpl).2 ⟨by omega, by omega⟩
    obtain ⟨e', he', w', h3, h4⟩ := hD p w hw hE
    cases he.symm.trans he'
    exact ⟨w', (may_own (H.draft j) ha he w').2 ⟨w, h4, (may_iff (h0 j) hw).2 ⟨by omega, w, hw, hE⟩⟩, h3⟩
  choose! f f1 f2 using mem
  have card : (Finset.Ico (u j + 1).toNat (rimLen (X j) (child n t) - v j).toNat).card ≤ S.ncard := by
    rw [← Set.ncard_coe_finset]
    refine Set.ncard_le_ncard_of_injOn f (fun p hp => f1 p hp) (fun p hp p' hp' e => ?_) fin
    have := f2 p hp; have := f2 p' hp'
    omega
  rw [Nat.card_Ico] at card
  have h3 : ((rimLen (X j) (child n t) - v j - u j : ℤ) : ℝ) ≤ S.ncard + 1 := by
    have : rimLen (X j) (child n t) - v j - u j ≤ (S.ncard : ℤ) + 1 := by omega
    exact_mod_cast this
  rw [lt_div_iff₀ (hQ j)] at h1
  have h4 : 1 ≤ L / 4 * Q j := by
    have := mul_le_mul_of_nonneg_left h2 (show 0 ≤ L / 4 by positivity)
    rwa [show L / 4 * (4 / L) = 1 by field_simp] at this
  linarith

end CriticalFK.P2017
