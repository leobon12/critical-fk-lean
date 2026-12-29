import CriticalFK.P1645Plan

/-! P1674: `P1645.Gap1`, the limits of the side minima. A cut of the caller is matched with its limit cut (`Fit`): a time without a jump, or the
step at a jump (bit `false`), or the step after it (bit `true`). The limit time of a designated jump is `rankTime`. Then the least length over a
window converges to the infimum over the window of the limit path. Premises: the named statements `S48.TreeExists`, `S48.FanTheorem`. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1674
open I01 S08 P965 P1153 P1374 P1644 P1645

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {m : MosaicMarks} {n a : S12.Address} {v : S12.PrimaryNode} {h : ℕ}

/-! The time of a rank. -/

theorem rank_unique {w : S12.SidePath} {κ : ℚ} {f : Bool} {r : ℕ} {τ τ' : ℝ≥0} (h : IsRank w κ f r τ) (h' : IsRank w κ f r τ') : τ = τ' := by
  have key : ∀ {τ τ' : ℝ≥0}, IsRank w κ f r τ → IsRank w κ f r τ' → ¬ τ < τ' := by
    intro τ τ' h h' hlt
    have hκ : (0:ℝ) < κ := by exact_mod_cast h.1
    have hfin : {σ | σ < τ' ∧ (κ : ℝ) < |G w σ| ∧ decide (0 < G w σ) = f}.Finite :=
      (finite_big w τ' hκ).subset fun σ hσ => ⟨hσ.1.le, hσ.2.1.le⟩
    have hss : {σ | σ < τ ∧ (κ : ℝ) < |G w σ| ∧ decide (0 < G w σ) = f} ⊂ {σ | σ < τ' ∧ (κ : ℝ) < |G w σ| ∧ decide (0 < G w σ) = f} := by
      refine ⟨fun σ hσ => ⟨hσ.1.trans hlt, hσ.2⟩, fun hs => ?_⟩
      have h1 : τ ∈ {σ | σ < τ' ∧ (κ : ℝ) < |G w σ| ∧ decide (0 < G w σ) = f} := ⟨hlt, h.2.1, h.2.2.1⟩
      exact lt_irrefl _ (hs h1).1
    have := ncard_lt_ncard hss hfin
    rw [h.2.2.2, h'.2.2.2] at this
    exact lt_irrefl _ this
  exact le_antisymm (not_lt.1 (key h' h)) (not_lt.1 (key h h'))

theorem rankTime_eq {w : S12.SidePath} {κ : ℚ} {f : Bool} {r : ℕ} {τ : ℝ≥0} (h : IsRank w κ f r τ) : rankTime w κ f r = τ := by
  have hex : ∃ τ, IsRank w κ f r τ := ⟨τ, h⟩
  rw [rankTime, dite_eq_left hex]
  exact rank_unique hex.choose_spec h

/-- `P1374.jump_selected` with the rank of the limit time. -/
theorem rank_selected (g : Base p ω) (hv : (p.limit ω).tree a = .inr v) {κ : ℚ} (hκ : 0 < κ)
    {f : Bool} {r : ℕ} (h : ∃ᶠ j in atTop, ((jumpIndices (p.finite j ω) a (p.scale j) κ f)[r]?).isSome) :
    ∃ (I : ℕ → ℕ) (τ : ℝ≥0), IsRank (path v) κ f r τ ∧ At p ω a v I τ ∧
      ∀ᶠ j in atTop, (jumpIndices (p.finite j ω) a (p.scale j) κ f)[r]? = some (I j) := by
  have hκ' : (0:ℝ) < κ := by exact_mod_cast hκ
  have hfin : ∀ η : ℝ, 0 < η → {τ | τ ≤ top v ∧ η ≤ |G (path v) τ|}.Finite := fun η hη => finite_big _ _ hη
  obtain ⟨J, ε₀, hε₀, hS⟩ := sep_exists hfin hκ' fun τ _ => (g.free a v hv κ hκ τ).1
  obtain ⟨τ, hτ, hd, hr⟩ : ∃ τ ∈ J, decide (0 < G (path v) τ) = f ∧ rk (G (path v)) J τ = r := by
    obtain ⟨j, hj, ⟨R, M⟩, hP⟩ :=
      (h.and_eventually ((base_ev g hv hε₀).and (g.scale.eventually_gt_atTop 0))).exists
    obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp hj
    obtain ⟨τ, h1, -, h2, h3⟩ := of_rank M (hS _ le_rfl) hP hi
    exact ⟨τ, h1, h2, h3⟩
  have mem := (hS _ le_rfl).mem
  obtain ⟨h1, h2⟩ := (mem τ).1 hτ
  refine ⟨_, τ, ⟨hκ, h2, hd, ?_⟩, at_of g hε₀ hS hτ, ?_⟩
  · rw [← hr, rk, ← ncard_coe_finset]
    congr 1
    ext σ
    simp only [Finset.coe_filter, mem_ofPred_eq, mem, hd]
    exact ⟨fun h => ⟨⟨h.1.le.trans h1, h.2.1⟩, h.1, h.2.2⟩, fun h => ⟨h.2.1, h.1.2, h.2.2⟩⟩
  · filter_upwards [base_ev g hv hε₀, g.scale.eventually_gt_atTop 0] with j ⟨R, M⟩ hP
    obtain ⟨i, hi⟩ := M.find τ h1 ((hS _ le_rfl).small.trans h2)
    have := jump_rank M (hS _ le_rfl) hP hi hτ
    rw [hd, hr] at this ⊢
    rw [this]; rfl

/-- The name of a designated jump. -/
theorem spec_asks {q : MosaicRequests} (hq : Positive q) {x : PalmSample} {P : ℝ} {i : ℕ} (h : (designatedStep x P q m n i).isSome) :
    ∃ (ε : ℚ) (f : Bool), 0 < ε ∧ (∀ b, jumpSpec q m i b = .inr (ε, f, m.2[i]?.getD 0, b)) ∧
      ∀ (x : PalmSample) (P : ℝ), designatedStep x P q m n i = (mosaicJumpIndices x n P ε f)[m.2[i]?.getD 0]? := by
  unfold designatedStep at h ⊢
  unfold jumpSpec
  cases hr : q[i]? with
  | none => simp [hr] at h
  | some r =>
    have hm := List.mem_of_getElem? hr
    cases r <;> simp only [hr, Option.isSome_none, Bool.false_eq_true] at h
    · split_ifs at h with hb
      · subst hb
        exact ⟨_, false, hq _ hm _ _ (.inl rfl), fun b => rfl, fun x P => by simp⟩
      · simp at h
    · split_ifs at h with hb
      · subst hb
        exact ⟨_, true, hq _ hm _ _ (.inr (.inl rfl)), fun b => rfl, fun x P => by simp⟩
      · simp at h
    · split_ifs at h with hb
      · subst hb
        exact ⟨_, true, hq _ hm _ _ (.inr (.inr ⟨_, _, rfl⟩)), fun b => rfl, fun x P => by simp⟩
      · simp at h

/-- **The limit time of a designated jump is the time of its rank.** -/
theorem designated_rank (g : Base p ω) (hv : (p.limit ω).tree a = .inr v) (hf : P873.Follows p ω n a) {q : MosaicRequests} (hq : Positive q)
    {i : ℕ} (h : ∀ᶠ j in atTop, (designatedStep (p.finite j ω) (p.scale j) q m n i).isSome) :
    ∃ (I : ℕ → ℕ) (τ : ℝ≥0), G (path v) τ ≠ 0 ∧ At p ω a v I τ ∧
      (∀ b, cutOf (path v) (jumpSpec q m i b) = (τ, b) ∧ GoodSpec (path v) (jumpSpec q m i b)) ∧
      ∀ᶠ j in atTop, designatedStep (p.finite j ω) (p.scale j) q m n i = some (I j) := by
  obtain ⟨j₀, h0⟩ := h.exists
  obtain ⟨κ, f, hκ, hs, hD⟩ := spec_asks hq h0
  obtain ⟨I, τ, h1, h3, h4⟩ := rank_selected g hv hκ (f := f) (r := m.2[i]?.getD 0)
    ((h.and hf).frequently.mono fun j ⟨h1, h2⟩ => by rw [hD, jumps_same h2] at h1; exact h1)
  refine ⟨I, τ, fun h0 => ?_, h3, fun b => ?_, ?_⟩
  · have h5 := h1.2.1
    have h6 : (0:ℝ) < κ := by exact_mod_cast hκ
    rw [h0, abs_zero] at h5
    linarith
  · rw [hs b]
    exact ⟨by simp only [cutOf, rankTime_eq h1], hκ, τ, h1⟩
  · filter_upwards [h4, hf] with j h5 hj
    rw [hD, jumps_same hj, h5]

/-! Cuts and limit cuts. -/

/-- The steps `f` belong to the limit cut `c`. -/
structure Fit (p : PrimaryData Ω) (ω : Ω) (a : S12.Address) (v : S12.PrimaryNode) (f : ℕ → ℕ) (c : P1645.Cut) : Prop where
  cut : P1644.Cut p ω a v f c.1
  flat : G (path v) c.1 = 0 → c.2 = true
  jump : G (path v) c.1 ≠ 0 → ∃ I, At p ω a v I c.1 ∧ ∀ᶠ j in atTop, f j = I j + if c.2 = true then 1 else 0

theorem positive_of (hV : ∀ᶠ j in atTop, ∀ q ∈ finiteMosaicPieces (p.finite j ω) (p.scale j) h m, q.Valid (p.scale j) (mosaicRequests h) m) :
    Positive (mosaicRequests h) := by
  intro r hr b ε hk
  obtain ⟨i, hi⟩ := List.getElem?_of_mem hr
  obtain ⟨j, hj⟩ := hV.exists
  obtain ⟨-, -, -, hj⟩ := hj _ (P1311.piece_mem hi)
  rw [P562.readMosaicPiece_request] at hj
  rcases hk with rfl | rfl | ⟨t, u, rfl⟩
  · exact hj.1
  · exact hj.1
  · exact hj.1

/-- Every cut is a valid time. -/
theorem cut_valid (hV : ∀ᶠ j in atTop, ∀ q ∈ finiteMosaicPieces (p.finite j ω) (p.scale j) h m, q.Valid (p.scale j) (mosaicRequests h) m)
    {t : MosaicTime} (ht : IsCut h n t) : ∀ᶠ j in atTop, ValidTime (p.finite j ω) (p.scale j) (mosaicRequests h) m n t := by
  have hp : ∀ {i r}, (mosaicRequests h)[i]? = some r → ∀ᶠ j in atTop,
      (readMosaicPiece (p.finite j ω) (p.scale j) (mosaicRequests h) m i r).Valid (p.scale j) (mosaicRequests h) m :=
    fun hr => hV.mono fun j hj => hj _ (P1311.piece_mem hr)
  cases ht with
  | start => exact .of_forall fun j => ⟨trivial, by simp, fun i hi => by simp at hi⟩
  | sweep_first hr => obtain ⟨i, hi⟩ := List.getElem?_of_mem hr; exact (hp hi).mono fun j hj => hj.2.2.2.1
  | sweep_last hr => obtain ⟨i, hi⟩ := List.getElem?_of_mem hr; exact (hp hi).mono fun j hj => hj.2.2.2.2.1
  | stop hr => obtain ⟨i, hi⟩ := List.getElem?_of_mem hr; exact (hp hi).mono fun j hj => hj.2.2.2.1
  | @before i r hr ha hj =>
    refine (hp hr).mono fun j hV => ⟨trivial, by simp, fun i' hi' => ?_⟩
    obtain ⟨k, h2, -⟩ := jump_ok hr ha hj hV
    obtain rfl : i = i' := by simpa using hi'
    rw [h2]; rfl
  | @after i r hr ha hj =>
    refine (hp hr).mono fun j hV => ⟨trivial, by simp, fun i' hi' => ?_⟩
    obtain ⟨k, h2, -⟩ := jump_ok hr ha hj hV
    obtain rfl : i = i' := by simpa using hi'
    rw [h2]; rfl

/-- **Every cut of a caller fits to its limit cut**, and this one is good. -/
theorem fit_all (S : Set3 p ω m) (hv : (p.limit ω).tree a = .inr v) (hf : P873.Follows p ω n a) (hadm : eventuallyAdmissible p ω h m)
    {t : MosaicTime} (ht : IsCut h n t) :
    ∃ f, Fit p ω a v f (cutOf (path v) (specOf (mosaicRequests h) m t)) ∧ GoodSpec (path v) (specOf (mosaicRequests h) m t) ∧
      ∀ᶠ j in atTop, requestStep (p.finite j ω) (p.scale j) (mosaicRequests h) m n t = f j ∧ f j ≤ (mosaicTrace (p.finite j ω) n).length := by
  have g := S.ready.base
  have hc : ∀ᶠ j in atTop, ∃ c, mosaicCaller (p.finite j ω) n = some c := by
    filter_upwards [hf, call_ev g hv] with j h1 ⟨c, hc⟩ using ⟨c, h1.trans hc⟩
  have hV := hadm.mono fun j hj => hj.2.1
  have hq := positive_of hV
  have hval := cut_valid hV ht
  obtain ⟨f, x, C, e⟩ := cut_all S hv hf hc hV ht
  have tx := C.fin.tendsto g hv
  have tot_pos : 0 < tot (path v) x := by
    have h1 : ∀ s : Fin 2, 0 < sw v s x := fun s => by
      by_contra hn
      obtain ⟨s', hs', -⟩ := other s
      exact S.fine a v hv x x 0 C.lt ⟨s, s', hs', .inr (.inl (.inl (not_lt.1 hn)))⟩
    exact add_pos (h1 0) (h1 1)
  -- a jump cut
  have jump : ∀ i b, (t = .beforeJump i ∨ t = .afterJump i) → (∀ᶠ j in atTop, ∀ k, designatedStep (p.finite j ω) (p.scale j) (mosaicRequests h) m n i = some k →
      requestStep (p.finite j ω) (p.scale j) (mosaicRequests h) m n t = k + if b = true then 1 else 0) →
      Fit p ω a v f (cutOf (path v) (jumpSpec (mosaicRequests h) m i b)) ∧ GoodSpec (path v) (jumpSpec (mosaicRequests h) m i b) := by
    intro i b hi hb
    obtain ⟨I, τ, h0, hI, hs, hD⟩ := designated_rank g hv hf hq (i := i) (hval.mono fun j hj => hj.2.2 i hi)
    have hfI : ∀ᶠ j in atTop, f j = I j + if b = true then 1 else 0 := by
      filter_upwards [e, hD, hb] with j q1 q2 q3
      rw [← q1.1, q3 _ q2]
    have r4 := (at_tendsto g hv hI).add ((tendsto_const_nhds (x := (((if b = true then 1 else 0 : ℕ)) : ℝ))).div_atTop (T_atTop g.scale))
    rw [add_zero] at r4
    obtain rfl : x = τ := NNReal.coe_injective (tendsto_nhds_unique tx (r4.congr' (hfI.mono fun j hj => by simp only [hj, Nat.cast_add, add_div])))
    rw [(hs b).1]
    exact ⟨⟨C, fun h => absurd h h0, fun _ => ⟨I, hI, hfI⟩⟩, (hs b).2⟩
  -- a fixed time
  have fixed : ∀ y : ℝ≥0, x = y → G (path v) y = 0 → Fit p ω a v f (y, true) ∧ 0 < tot (path v) y := by
    rintro y rfl h0
    exact ⟨⟨C, fun _ => rfl, fun h => absurd h0 h⟩, tot_pos⟩
  refine ⟨f, and_assoc.1 ⟨?_, e⟩⟩
  cases t with
  | start =>
    refine fixed 0 (NNReal.coe_injective (tendsto_nhds_unique tx (tendsto_const_nhds.congr' (e.mono fun j hj => ?_)))) (G_zero _)
    change ((0 : ℝ≥0) : ℝ) = (f j : ℝ) / T p j
    rw [← hj.1]; simp [requestStep]
  | stop => obtain ⟨j, hj⟩ := hval.exists; exact absurd rfl hj.2.1
  | beforeJump i =>
    exact jump i false (.inl rfl) (.of_forall fun j k hk => by simp [requestStep, hk])
  | afterJump i =>
    exact jump i true (.inr rfl) (.of_forall fun j k hk => by simp [requestStep, hk])
  | mark lo hi k =>
    obtain ⟨j, hj⟩ := hval.exists
    obtain ⟨b1, b2, b3, -⟩ := hj.1
    have h6 := floor_time g (mosaicTime m (.mark lo hi k)).toNNReal
    refine fixed _ (NNReal.coe_injective (tendsto_nhds_unique tx (h6.congr' (e.mono fun j hj => ?_)))) (S.ready.quiet lo hi k b2 a v hv).1
    change _ = (f j : ℝ) / T p j
    rw [← hj.1, Real.coe_toNNReal _ (b1.trans b3.le)]; rfl

end CriticalFK.P1674
#print axioms CriticalFK.P1674.fit_all
