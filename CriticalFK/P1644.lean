import CriticalFK.P1644Compare
import CriticalFK.P1644Marks
import CriticalFK.P965Plan

/-! P1644: `P965.Gap3`. Two least lengths of one side of one caller differ by an eventual constant or by a number which tends to
infinity. The premises are the named statements `S48.TreeExists`, `S48.FanTheorem`. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1644
open I01 S08 P1153 P1374 P1160 P965

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {m : MosaicMarks} {n a : S12.Address} {v : S12.PrimaryNode}

/-- A valid time with a state is a cut before the lifetime. -/
theorem cut_time (S : Set3 p ω m) (hv : (p.limit ω).tree a = .inr v) (hf : P873.Follows p ω n a) {q : MosaicRequests}
    (hq : P1374.Positive q) {t : MosaicTime} (h1 : ∀ᶠ j in atTop, ValidTime (p.finite j ω) (p.scale j) q m n t)
    (h2 : ∀ᶠ j in atTop, (mosaicState (p.finite j ω) n (requestStep (p.finite j ω) (p.scale j) q m n t)).isSome) :
    ∃ f s, Cut p ω a v f s ∧ ∀ᶠ j in atTop, requestStep (p.finite j ω) (p.scale j) q m n t = f j ∧ f j ≤ (mosaicTrace (p.finite j ω) n).length := by
  have g := S.ready.base
  obtain ⟨f, s, hs, hne, h3⟩ := P1160.end_of g S.ready.conv.good hv hf hq S.ready.quiet h1
  have h4 : ∀ᶠ j in atTop, f j ≤ (mosaicTrace (p.finite j ω) n).length := by
    filter_upwards [h2, h3] with j q1 q2
    rw [← q2]; exact state_length q1
  have ts := hs.tendsto g hv
  refine ⟨f, s, ⟨hs, ?_, fun h0 hp => ?_⟩, h3.and h4⟩
  · have h5 : (s : ℝ) ≤ (life v).toReal := by
      refine le_of_tendsto_of_tendsto ts (node_parts g.scale hv (g.node a) (g.life a v hv)).2.1 ?_
      filter_upwards [h4, hf, (T_atTop g.scale).eventually_gt_atTop 0] with j q1 q2 q3
      rw [P1374.trace_same q2] at q1
      exact div_le_div_of_nonneg_right (by exact_mod_cast q1) q3.le
    rw [← ENNReal.toReal_lt_toReal ENNReal.coe_ne_top (g.life a v hv), ENNReal.coe_toReal]
    exact lt_of_le_of_ne h5 hne
  · have jump : ∀ i, (t = .beforeJump i ∨ t = .afterJump i) → False := fun i hi => by
      obtain ⟨I, τ, -, r1, r2, r3⟩ := designated_limit g hv hf hq (i := i) (h1.mono fun j hj => hj.2.2 i hi)
      obtain ⟨c, hc⟩ : ∃ c : ℕ, ∀ᶠ j in atTop, f j = I j + c := by
        rcases hi with rfl | rfl
        · exact ⟨0, by filter_upwards [h3, r3] with j q1 q2; rw [← q1]; simp [requestStep, q2]⟩
        · exact ⟨1, by filter_upwards [h3, r3] with j q1 q2; rw [← q1]; simp [requestStep, q2]⟩
      have r4 := (at_tendsto g hv r2).add ((tendsto_const_nhds (x := (c:ℝ))).div_atTop (T_atTop g.scale))
      rw [add_zero] at r4
      have r5 := tendsto_nhds_unique ts (r4.congr' (hc.mono fun j hj => by simp only [hj, Nat.cast_add, add_div]))
      exact r1 (NNReal.coe_injective r5 ▸ h0)
    cases t with
    | start =>
      have : (s : ℝ) = 0 := tendsto_nhds_unique ts (tendsto_const_nhds.congr' (h3.mono fun j hj => by
        change (0:ℝ) = (f j : ℝ) / T p j
        rw [← hj]; simp [requestStep]))
      exact absurd hp (by rw [NNReal.coe_eq_zero.1 this]; exact lt_irrefl _)
    | stop => obtain ⟨j, hj⟩ := h1.exists; exact absurd rfl hj.2.1
    | beforeJump i => exact (jump i (.inl rfl)).elim
    | afterJump i => exact (jump i (.inr rfl)).elim
    | mark lo hi k =>
      obtain ⟨j, hj⟩ := h1.exists
      obtain ⟨b1, b2, b3, -⟩ := hj.1
      have h6 := floor_time g (mosaicTime m (.mark lo hi k)).toNNReal
      rw [Real.coe_toNNReal _ (b1.trans b3.le)] at h6
      have : (s : ℝ) = mosaicTime m (.mark lo hi k) := tendsto_nhds_unique ts (h6.congr' (h3.mono fun j hj => by
        change _ = (f j : ℝ) / T p j
        rw [← hj]; rfl))
      rw [this]
      exact S.marks lo hi k b2 a v hv

/-- The designated jump of a valid jump request. -/
theorem jump_ok {x : PalmSample} {P : ℝ} {q : MosaicRequests} {i : ℕ} {r : MosaicRequest} (hr : q[i]? = some r) (ha : r.address = n)
    (hj : r.isJump = true) (hV : (readMosaicPiece x P q m i r).Valid P q m) :
    ∃ k, designatedStep x P q m n i = some k ∧ k < (mosaicTrace x n).length := by
  have key : ∀ {ε f}, (mosaicJump x n P ε f (m.2[i]?.getD 0)).isSome →
      ∃ k, (mosaicJumpIndices x n P ε f)[m.2[i]?.getD 0]? = some k ∧ k < (mosaicTrace x n).length := by
    intro ε f h
    obtain ⟨⟨k, e⟩, h1⟩ := Option.isSome_iff_exists.1 h
    obtain ⟨k', h2, h3⟩ := Option.bind_eq_some_iff.1 h1
    obtain ⟨e', h4, -⟩ := Option.bind_eq_some_iff.1 h3
    exact ⟨k', h2, (List.getElem?_eq_some_iff.1 h4).1⟩
  cases r with
  | bridge b ε => cases ha; simpa [designatedStep, hr, MosaicRequest.address] using key (P1311.jump_piece (r := .bridge b ε) rfl hV)
  | face b ε => cases ha; simpa [designatedStep, hr, MosaicRequest.address] using key (P1311.jump_piece (r := .face b ε) rfl hV)
  | chunk b ε t u => cases ha; simpa [designatedStep, hr, MosaicRequest.address] using key (P1311.jump_piece (r := .chunk b ε t u) rfl hV)
  | _ => cases hj

/-- **Every cut of a caller which exists.** -/
theorem cut_all (S : Set3 p ω m) (hv : (p.limit ω).tree a = .inr v) (hf : P873.Follows p ω n a) {h : ℕ}
    (hc : ∀ᶠ j in atTop, ∃ c, mosaicCaller (p.finite j ω) n = some c)
    (hV : ∀ᶠ j in atTop, ∀ q ∈ finiteMosaicPieces (p.finite j ω) (p.scale j) h m, q.Valid (p.scale j) (mosaicRequests h) m)
    {t : MosaicTime} (ht : IsCut h n t) :
    ∃ f s, Cut p ω a v f s ∧ ∀ᶠ j in atTop, requestStep (p.finite j ω) (p.scale j) (mosaicRequests h) m n t = f j ∧
      f j ≤ (mosaicTrace (p.finite j ω) n).length := by
  have hq : P1374.Positive (mosaicRequests h) := by
    intro r hr b ε hk
    obtain ⟨i, hi⟩ := List.getElem?_of_mem hr
    obtain ⟨j, hj⟩ := hV.exists
    obtain ⟨-, -, -, hj⟩ := hj _ (P1311.piece_mem hi)
    rw [P562.readMosaicPiece_request] at hj
    rcases hk with rfl | rfl | ⟨t, u, rfl⟩
    · exact hj.1
    · exact hj.1
    · exact hj.1
  have hp : ∀ {i r}, (mosaicRequests h)[i]? = some r → ∀ᶠ j in atTop,
      (readMosaicPiece (p.finite j ω) (p.scale j) (mosaicRequests h) m i r).Valid (p.scale j) (mosaicRequests h) m :=
    fun hr => hV.mono fun j hj => hj _ (P1311.piece_mem hr)
  cases ht with
  | start =>
    refine cut_time S hv hf hq (.of_forall fun j => ⟨trivial, by simp, fun i hi => by simp at hi⟩) ?_
    filter_upwards [hc] with j ⟨c, hj⟩ using P1513.state_isSome hj (Nat.zero_le _)
  | sweep_first hr =>
    obtain ⟨i, hi⟩ := List.getElem?_of_mem hr
    exact cut_time S hv hf hq ((hp hi).mono fun j hj => hj.2.2.2.1) ((hp hi).mono fun j hj => hj.2.1)
  | sweep_last hr =>
    obtain ⟨i, hi⟩ := List.getElem?_of_mem hr
    exact cut_time S hv hf hq ((hp hi).mono fun j hj => hj.2.2.2.2.1) ((hp hi).mono fun j hj => hj.2.2.1)
  | stop hr =>
    obtain ⟨i, hi⟩ := List.getElem?_of_mem hr
    exact cut_time S hv hf hq ((hp hi).mono fun j hj => hj.2.2.2.1) ((hp hi).mono fun j hj => hj.2.1)
  | @before i r hr ha hj =>
    have h1 := (hp hr).mono fun j hV => jump_ok hr ha hj hV
    refine cut_time S hv hf hq (h1.mono fun j ⟨k, h2, _⟩ => ⟨trivial, by simp, fun i' hi' => ?_⟩) ?_
    · obtain rfl : i = i' := by simpa using hi'
      rw [h2]; rfl
    · filter_upwards [h1, hc] with j ⟨k, h2, h3⟩ ⟨c, h4⟩
      refine P1513.state_isSome h4 ?_
      simp only [requestStep, h2, Option.getD_some]; exact h3.le
  | @after i r hr ha hj =>
    have h1 := (hp hr).mono fun j hV => jump_ok hr ha hj hV
    refine cut_time S hv hf hq (h1.mono fun j ⟨k, h2, _⟩ => ⟨trivial, by simp, fun i' hi' => ?_⟩) ?_
    · obtain rfl : i = i' := by simpa using hi'
      rw [h2]; rfl
    · filter_upwards [h1, hc] with j ⟨k, h2, h3⟩ ⟨c, h4⟩
      refine P1513.state_isSome h4 ?_
      simp only [requestStep, h2, Option.map_some, Option.getD_some]; exact h3

/-- The number of a side. -/
def num : F14.Side → Fin 2
  | .left => 0
  | .right => 1

theorem sideLen_eq {j i : ℕ} {c} (hc : mosaicCaller (p.finite j ω) n = some c) (hf : mosaicCaller (p.finite j ω) n = finiteCaller (p.finite j ω) a)
    (hi : i ≤ (mosaicTrace (p.finite j ω) n).length) (s : F14.Side) : sideLen (p.finite j ω) n i s = len p ω a j i (num s) := by
  obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 (P1513.state_isSome hc hi)
  rw [len, ← P1311.state_sides hf hz, sideLen, hz]
  cases s <;> rfl

theorem low_mn {j : ℕ} {f f' : ℕ → ℕ} {c} (hc : mosaicCaller (p.finite j ω) n = some c)
    (hf : mosaicCaller (p.finite j ω) n = finiteCaller (p.finite j ω) a) (hi : f' j ≤ (mosaicTrace (p.finite j ω) n).length) (s : F14.Side) :
    low (p.finite j ω) n (f j) (f' j) s = mn p ω a f f' (num s) j := by
  unfold low mn
  congr 1
  ext k
  simp only [mem_ofPred_eq]
  refine exists_congr fun i => and_congr_right fun _ => and_congr_right fun h2 => ?_
  rw [sideLen_eq hc hf (h2.trans hi) s]

/-- Two natural sequences with limits after division by the scale. -/
theorem sharp_of {P : ℕ → ℝ} (hP : Tendsto P atTop atTop) {A B : ℕ → ℕ} {x y : ℝ} (hA : Tendsto (fun j => (A j : ℝ) / P j) atTop (𝓝 x))
    (hB : Tendsto (fun j => (B j : ℝ) / P j) atTop (𝓝 y)) (h : x = y → ∀ᶠ j in atTop, A j = B j) : Sharp fun j => (A j : ℤ) - B j := by
  have h1 : (fun j => ((A j : ℝ) / P j - B j / P j) * P j) =ᶠ[atTop] fun j => (((A j : ℤ) - B j : ℤ) : ℝ) := by
    filter_upwards [hP.eventually_gt_atTop 0] with j hj
    push_cast
    field_simp
  rcases lt_trichotomy x y with h2 | h2 | h2
  · right; right
    exact tendsto_intCast_atBot_iff.1 (((hA.sub hB).neg_mul_atTop (sub_neg.2 h2) hP).congr' h1)
  · left
    exact ⟨0, (h h2).mono fun j hj => by simp [hj]⟩
  · right; left
    exact tendsto_intCast_atTop_iff.1 (((hA.sub hB).pos_mul_atTop (sub_pos.2 h2) hP).congr' h1)

/-- **Two windows, in any order of their ends.** -/
theorem sharp_mn (g : Base p ω) (hv : (p.limit ω).tree a = .inr v) (hF : Fine (side (path v), life v)) {f₁ f₁' f₂ f₂' : ℕ → ℕ}
    {x₁ y₁ x₂ y₂ : ℝ≥0} (c₁ : Cut p ω a v f₁ x₁) (c₁' : Cut p ω a v f₁' y₁) (c₂ : Cut p ω a v f₂ x₂) (c₂' : Cut p ω a v f₂' y₂) (s : Fin 2) :
    Sharp fun j => (mn p ω a f₁ f₁' s j : ℤ) - mn p ω a f₂ f₂' s j := by
  have key : ∀ {f f' : ℕ → ℕ} {x y : ℝ≥0}, Cut p ω a v f x → Cut p ω a v f' y →
      (∀ᶠ j in atTop, mn p ω a f f' s j = 0) ∨ Win p ω a v f f' x y := by
    intro f f' x y c c'
    by_cases h : ∃ᶠ j in atTop, f' j < f j
    · left
      filter_upwards [P1513.order_persist g hv c'.fin c.fin h] with j hj
      refine Nat.sInf_eq_zero.2 (.inr (eq_empty_of_forall_notMem ?_))
      rintro k ⟨i, h1, h2, -⟩
      omega
    · exact .inr ⟨c, c', (not_frequently.1 h).mono fun j hj => not_lt.1 hj⟩
  have zero : ∀ {f f' : ℕ → ℕ}, (∀ᶠ j in atTop, mn p ω a f f' s j = 0) →
      Tendsto (fun j => (mn p ω a f f' s j : ℝ) / p.scale j) atTop (𝓝 0) := fun h =>
    tendsto_const_nhds.congr' (h.mono fun j hj => by simp [hj])
  rcases key c₁ c₁' with h₁ | W₁ <;> rcases key c₂ c₂' with h₂ | W₂
  · exact sharp_of g.scale (zero h₁) (zero h₂) fun _ => by filter_upwards [h₁, h₂] with j q1 q2; rw [q1, q2]
  · obtain ⟨m, m0, hm⟩ := mn_limit g hv hF W₂ s
    exact sharp_of g.scale (zero h₁) hm fun e => absurd e m0.ne
  · obtain ⟨m, m0, hm⟩ := mn_limit g hv hF W₁ s
    exact sharp_of g.scale hm (zero h₂) fun e => absurd e m0.ne'
  · obtain ⟨m₁, -, hm₁⟩ := mn_limit g hv hF W₁ s
    obtain ⟨m₂, -, hm₂⟩ := mn_limit g hv hF W₂ s
    refine sharp_of g.scale hm₁ hm₂ fun e => ?_
    subst e
    filter_upwards [not_frequently.1 (no_less g hv hF W₁ W₂ s hm₁ hm₂), not_frequently.1 (no_less g hv hF W₂ W₁ s hm₂ hm₁)] with j q1 q2
    omega

/-- **`P965.Gap3`.** -/
theorem Gap3_of (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) : CriticalFK.P965.Gap3 := by
  intro Ω _ p hp hm h
  filter_upwards [set3_ae h1 h3 hp hm] with z S hadm n s t u t' u' ht hu ht' hu'
  have g := S.ready.base
  by_cases hc : ∃ᶠ j in atTop, ∃ c, mosaicCaller (p.finite j z.1) n = some c
  · have hc' := P1513.persist g n hc
    obtain ⟨a, v, hv, hf⟩ := follow g n hc'
    have hV := hadm.mono fun j hj => hj.2.1
    obtain ⟨f₁, x₁, C₁, e₁⟩ := cut_all S hv hf hc' hV ht
    obtain ⟨f₁', y₁, C₁', e₁'⟩ := cut_all S hv hf hc' hV hu
    obtain ⟨f₂, x₂, C₂, e₂⟩ := cut_all S hv hf hc' hV ht'
    obtain ⟨f₂', y₂, C₂', e₂'⟩ := cut_all S hv hf hc' hV hu'
    have key := sharp_mn g hv (S.fine a v hv) C₁ C₁' C₂ C₂' (num s)
    have ev : (fun j => (mn p z.1 a f₁ f₁' (num s) j : ℤ) - mn p z.1 a f₂ f₂' (num s) j) =ᶠ[atTop]
        fun j => lowAt (fun j => p.finite j z.1) p.scale h z.2 n t u s j - lowAt (fun j => p.finite j z.1) p.scale h z.2 n t' u' s j := by
      filter_upwards [hc', hf, e₁, e₁', e₂, e₂'] with j ⟨c, r0⟩ r r1 r2 r3 r4
      simp only [lowAt, r1.1, r2.1, r3.1, r4.1]
      rw [low_mn r0 r r2.2 s, low_mn r0 r r4.2 s]
    rcases key with ⟨c, hk⟩ | hk | hk
    · exact .inl ⟨c, by filter_upwards [hk, ev] with j q1 q2; rw [← q2, q1]⟩
    · exact .inr (.inl (hk.congr' ev))
    · exact .inr (.inr (hk.congr' ev))
  · refine .inl ⟨0, (not_frequently.1 hc).mono fun j hj => ?_⟩
    have h0 : ∀ i, sideLen (p.finite j z.1) n i s = 0 := fun i => by
      cases hs : mosaicState (p.finite j z.1) n i with
      | none => simp [sideLen, hs]
      | some w => exact absurd (P1311.state_caller (by rw [hs]; rfl)) hj
    have h2 : ∀ l r, low (p.finite j z.1) n l r s = 0 := fun l r => by
      refine Nat.sInf_eq_zero.2 ?_
      by_cases hlr : l ≤ r
      · exact .inl ⟨l, le_rfl, hlr, (h0 l).symm⟩
      · refine .inr (eq_empty_of_forall_notMem ?_)
        rintro k ⟨i, q1, q2, -⟩
        omega
    simp [lowAt, h2]

end CriticalFK.P1644
#print axioms CriticalFK.P1644.Gap3_of
