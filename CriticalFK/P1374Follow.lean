import CriticalFK.P1374Base

/-! P1374: chronological names lead to primary callers; the step designated by a request. The proofs are those of
`P1311Node`, `P1311Times` over the weaker structure `Base`. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1374
open S08 I01 P1153

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω}

/-- A cutoff in the unit `palmBlue` selects the same steps as a cutoff in the unit of the scale. -/
theorem blue_same (g : Base p ω) {a : S12.Address} {v} (hv : (p.limit ω).tree a = .inr v) {q : ℚ} (hq : 0 < q) :
    ∃ κ : ℚ, 0 < κ ∧ ∀ᶠ j in atTop, ∀ f,
      jumpIndices (p.finite j ω) a (palmBlue (p.finite j ω)) q f =
        jumpIndices (p.finite j ω) a (p.scale j) κ f := by
  set L := (p.limit ω).perimeter []
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  have hqL : 0 < q * L := mul_pos hq' g.len
  obtain ⟨J, ε₀, hε₀, hS⟩ := sep_exists (g := G (path v)) (K := top v) (fun η hη => finite_big _ _ hη) hqL
    fun τ _ => (g.free a v hv q hq τ).2
  have S := hS _ le_rfl
  obtain ⟨κ, k1, k2⟩ := exists_rat_btwn (show q * L - ε₀ / 4 < q * L by linarith)
  have hκ : (0:ℝ) < κ := by linarith [S.small]
  refine ⟨κ, by exact_mod_cast hκ, ?_⟩
  have hb := g.blue.const_mul (q : ℝ)
  filter_upwards [base_ev g hv (show 0 < ε₀ / 4 by positivity),
    hb.eventually_const_lt (show q * L - ε₀ / 4 < q * L by linarith),
    hb.eventually_lt_const (show q * L < q * L + ε₀ / 4 by linarith), g.scale.eventually_gt_atTop 0]
    with j ⟨R, M⟩ h1 h2 hP f
  refine P873.jumpIndices_congr (fun e he => ?_) f
  obtain ⟨i, hi⟩ := List.getElem?_of_mem he
  obtain ⟨τ, hτ⟩ := M.all i (List.getElem?_eq_some_iff.mp hi).1
  have h3 := abs_le.mp (M.size hτ hi)
  have h4 := S.gap τ (M.dom hτ).2
  rw [← mul_div_assoc] at h1 h2
  rw [← div_lt_div_iff_of_pos_right hP, ← div_lt_div_iff_of_pos_right hP (a := (κ : ℝ) * p.scale j),
    mul_div_cancel_right₀ _ hP.ne']
  rcases lt_abs.mp h4 with h5 | h5 <;> constructor <;> intro h6 <;> linarith

/-- One letter of a chronological name. -/
theorem descend_letter {x : PalmSample} {d c : FanCaller (ST1.representative x.2.1.1.1)} {s : ℕ}
    (h : descendMosaicCaller x d [s] = some c) : ∃ f κ r, Encodable.decode (α := Bool × ℚ × ℕ) s = some (f, κ, r) ∧
      0 < κ ∧ ∀ a, finiteCaller x a = some d → ∃ i e, (jumpIndices x a (palmBlue x) κ f)[r]? = some i ∧
        (requestTrace x a)[i]? = some e ∧ c = detachedCaller x.2.1 d e := by
  simp only [descendMosaicCaller, Bind.bind] at h
  obtain ⟨⟨f, κ, r⟩, h1, h⟩ := Option.bind_eq_some_iff.mp h
  dsimp only at h
  split_ifs at h with hκ
  obtain ⟨i, h2, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨e, h3, h⟩ := Option.bind_eq_some_iff.mp h
  refine ⟨f, κ, r, h1, not_le.mp hκ, fun a ha => ⟨i, e, ?_, ?_, (Option.some.inj h).symm⟩⟩
  · have ht : requestTrace x a = callerTrace x.2.1 d := by simp [requestTrace, ha]
    unfold jumpIndices
    rw [ht]; exact h2
  · have ht : requestTrace x a = callerTrace x.2.1 d := by simp [requestTrace, ha]
    rw [ht]; exact h3

/-- One step down. -/
theorem follow_child (g : Base p ω) {n : S12.Address} {s : ℕ} {a : S12.Address} {v}
    (hv : (p.limit ω).tree a = .inr v) (hf : P873.Follows p ω n a)
    (h : ∀ᶠ j in atTop, ∃ c, mosaicCaller (p.finite j ω) (P873.child n s) = some c) :
    ∃ a' v', (p.limit ω).tree a' = .inr v' ∧ P873.Follows p ω (P873.child n s) a' := by
  have h' : ∀ᶠ j in atTop, ∃ d c, finiteCaller (p.finite j ω) a = some d ∧
      descendMosaicCaller (p.finite j ω) d [s] = some c ∧ mosaicCaller (p.finite j ω) (P873.child n s) = some c := by
    filter_upwards [h, hf] with j ⟨c, hc⟩ hj
    have hc' := hc
    rw [P873.mosaicCaller_child, hj] at hc
    obtain ⟨d, h1, h2⟩ := Option.bind_eq_some_iff.mp hc
    exact ⟨d, c, h1, h2, hc'⟩
  obtain ⟨j₀, d₀, c₀, -, h1, -⟩ := h'.exists
  obtain ⟨f, κ, r, hdec, hκ, -⟩ := descend_letter h1
  obtain ⟨κ₂, hκ₂, hsame⟩ := blue_same g hv hκ
  have key : ∀ᶠ j in atTop, ∃ d i e, finiteCaller (p.finite j ω) a = some d ∧
      (jumpIndices (p.finite j ω) a (p.scale j) κ₂ f)[r]? = some i ∧
      (requestTrace (p.finite j ω) a)[i]? = some e ∧
      mosaicCaller (p.finite j ω) (P873.child n s) = some (detachedCaller (p.finite j ω).2.1 d e) := by
    filter_upwards [h', hsame] with j ⟨d, c, q1, q2, q3⟩ hj
    obtain ⟨f', κ', r', q4, -, q5⟩ := descend_letter q2
    cases hdec.symm.trans q4
    obtain ⟨i, e, q6, q7, rfl⟩ := q5 a q1
    exact ⟨d, i, e, q1, hj f ▸ q6, q7, q3⟩
  obtain ⟨I, τ, hτ, h0, hI, hsel⟩ := jump_selected g hv hκ₂ (f := f) (r := r)
    (key.frequently.mono fun j ⟨d, i, e, _, q, _⟩ => by rw [q]; rfl)
  obtain ⟨I', m, hI', hm⟩ := jump_kid g hv hτ h0
  have hev : ∀ᶠ j in atTop, mosaicCaller (p.finite j ω) (P873.child n s) =
      finiteCaller (p.finite j ω) (P873.child a m) := by
    filter_upwards [key, hsel, hm, hI.same g hv hI'] with j ⟨d, i, e, q1, q2, q3, q4⟩ r1 ⟨e', c', r2, r3, r4⟩ r5
    cases q1.symm.trans r3
    cases q2.symm.trans r1
    rw [r5] at q3
    cases q3.symm.trans r2
    rw [q4, r4]
  obtain ⟨v', hv'⟩ := present g (a := P873.child a m)
    ((h.and hev).frequently.mono fun j ⟨⟨c, hc⟩, he⟩ => ⟨c, he ▸ hc⟩)
  exact ⟨_, v', hv', hev⟩

/-- **Chronological names lead to primary callers.** -/
theorem follow (g : Base p ω) (n : S12.Address)
    (h : ∀ᶠ j in atTop, ∃ c, mosaicCaller (p.finite j ω) n = some c) :
    ∃ a v, (p.limit ω).tree a = .inr v ∧ P873.Follows p ω n a := by
  induction n using List.reverseRecOn with
  | nil =>
    have h1 : P873.Follows p ω [] [] := (P873.follows_root p ω).1
    obtain ⟨v, hv⟩ := present g (a := []) ((h.and h1).frequently.mono fun j ⟨⟨c, hc⟩, he⟩ => ⟨c, he ▸ hc⟩)
    exact ⟨[], v, hv, h1⟩
  | append_singleton l s ih =>
    rcases eq_or_ne l [] with rfl | hl
    · rcases s with - | s
      · have h1 : P873.Follows p ω [0] [0] := (P873.follows_root p ω).2
        obtain ⟨v, hv⟩ := present g (a := [0]) ((h.and h1).frequently.mono fun j ⟨⟨c, hc⟩, he⟩ => ⟨c, he ▸ hc⟩)
        exact ⟨[0], v, hv, h1⟩
      · have e : ([] : S12.Address) ++ [s + 1] = P873.child [] s := by simp [P873.child]
        rw [e] at h ⊢
        obtain ⟨a, v, hv, hf⟩ := ih (h.mono fun j ⟨c, hc⟩ => by
          rw [P873.mosaicCaller_child] at hc
          obtain ⟨d, hd, -⟩ := Option.bind_eq_some_iff.mp hc
          exact ⟨d, hd⟩)
        exact follow_child g hv hf h
    · have e : l ++ [s] = P873.child l s := by simp [P873.child, hl]
      rw [e] at h ⊢
      obtain ⟨a, v, hv, hf⟩ := ih (h.mono fun j ⟨c, hc⟩ => by
        rw [P873.mosaicCaller_child] at hc
        obtain ⟨d, hd, -⟩ := Option.bind_eq_some_iff.mp hc
        exact ⟨d, hd⟩)
      exact follow_child g hv hf h

theorem trace_same {x : PalmSample} {n a : S12.Address} (hf : mosaicCaller x n = finiteCaller x a) :
    mosaicTrace x n = requestTrace x a := by simp only [mosaicTrace, requestTrace, hf]

theorem jumps_same {x : PalmSample} {n a : S12.Address} (hf : mosaicCaller x n = finiteCaller x a)
    (P : ℝ) (κ : ℚ) (f : Bool) : mosaicJumpIndices x n P κ f = jumpIndices x a P κ f := by
  unfold mosaicJumpIndices jumpIndices
  rw [trace_same hf]

/-- The cutoffs of all jump requests are positive. -/
def Positive (q : MosaicRequests) : Prop :=
  ∀ r ∈ q, ∀ b ε, (r = .bridge b ε ∨ r = .face b ε ∨ ∃ t u, r = .chunk b ε t u) → 0 < ε

theorem designated_asks {x : PalmSample} {P : ℝ} {q : MosaicRequests} (hq : Positive q) {m : MosaicMarks}
    {n : S12.Address} {i : ℕ} (h : (designatedStep x P q m n i).isSome) : ∃ (ε : ℚ) (f : Bool), 0 < ε ∧
      ∀ (x : PalmSample) (P : ℝ), designatedStep x P q m n i = (mosaicJumpIndices x n P ε f)[m.2[i]?.getD 0]? := by
  unfold designatedStep at h ⊢
  cases hr : q[i]? with
  | none => simp [hr] at h
  | some r =>
    have hm := List.mem_of_getElem? hr
    cases r <;> simp only [hr, Option.isSome_none, Bool.false_eq_true] at h
    · split_ifs at h with hb
      · subst hb
        exact ⟨_, false, hq _ hm _ _ (.inl rfl), fun x P => by simp⟩
      · simp at h
    · split_ifs at h with hb
      · subst hb
        exact ⟨_, true, hq _ hm _ _ (.inr (.inl rfl)), fun x P => by simp⟩
      · simp at h
    · split_ifs at h with hb
      · subst hb
        exact ⟨_, true, hq _ hm _ _ (.inr (.inr ⟨_, _, rfl⟩)), fun x P => by simp⟩
      · simp at h

/-- **The jump designated by a request.** -/
theorem designated_limit (g : Base p ω) {n a : S12.Address} {v} (hv : (p.limit ω).tree a = .inr v)
    (hf : P873.Follows p ω n a) {q : MosaicRequests} (hq : Positive q) {m : MosaicMarks} {i : ℕ}
    (h : ∀ᶠ j in atTop, (designatedStep (p.finite j ω) (p.scale j) q m n i).isSome) :
    ∃ (I : ℕ → ℕ) (τ : ℝ≥0), τ ≤ top v ∧ G (path v) τ ≠ 0 ∧ At p ω a v I τ ∧
      ∀ᶠ j in atTop, designatedStep (p.finite j ω) (p.scale j) q m n i = some (I j) := by
  obtain ⟨j₀, h0⟩ := h.exists
  obtain ⟨κ, f, hκ, hD⟩ := designated_asks hq h0
  obtain ⟨I, τ, h1, h2, h3, h4⟩ := jump_selected g hv hκ (f := f) (r := m.2[i]?.getD 0)
    ((h.and hf).frequently.mono fun j ⟨h1, h2⟩ => by rw [hD, jumps_same h2] at h1; exact h1)
  refine ⟨I, τ, h1, h2, h3, ?_⟩
  filter_upwards [h4, hf] with j h5 hj
  rw [hD, jumps_same hj, h5]

end CriticalFK.P1374
#print axioms CriticalFK.P1374.follow
#print axioms CriticalFK.P1374.designated_limit
