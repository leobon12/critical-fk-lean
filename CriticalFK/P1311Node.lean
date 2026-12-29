import CriticalFK.P1153
import CriticalFK.P1311Match
import CriticalFK.P874Names

/-! P1311: at one good sample the jump of a fixed rank above a fixed cutoff converges with both side
lengths, and its child has a fixed primary number; chronological names lead to primary callers. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1311
open S08 I01 P1153

/-- What is used of the extraction at one sample. The last clause says that no jump of the limit has the size of a
rational cutoff, in either of the two units. -/
structure Good {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω) (ω : Ω) : Prop where
  scale : Tendsto p.scale atTop atTop
  node : ∀ a, Tendsto (fun j => finitePrimary (p.finite j ω) (p.scale j) (pairAreaUnit (p.scale j)) a)
    atTop (𝓝 ((p.limit ω).tree a))
  src : ∀ a, Tendsto (fun j => finitePrimarySource (p.finite j ω) a) atTop
    (𝓝 ((p.limit ω).sources (Encodable.encode a)))
  tgt : ∀ a i, Tendsto (fun j => finitePrimaryTarget (p.finite j ω) a i) atTop (𝓝 ((p.limit ω).targets a i))
  ring : RingBalance p ω
  slice : SliceBalance p ω
  life : ∀ a v, (p.limit ω).tree a = .inr v → life v ≠ ⊤
  len : 0 < (p.limit ω).perimeter []
  blue : Tendsto (fun j => (palmBlue (p.finite j ω) : ℝ) / p.scale j) atTop (𝓝 ((p.limit ω).perimeter []))
  req : ∀ a i, (∃ᶠ j in atTop, ∃ c, finiteCaller (p.finite j ω) (P873.child a i) = some c) → Requested p ω a i
  free : ∀ a v, (p.limit ω).tree a = .inr v → ∀ κ : ℚ, 0 < κ → ∀ τ,
    |G (path v) τ| ≠ κ ∧ |G (path v) τ| ≠ κ * (p.limit ω).perimeter []

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω}

theorem present (g : Good p ω) {a : S12.Address}
    (h : ∃ᶠ j in atTop, ∃ c, finiteCaller (p.finite j ω) a = some c) : ∃ v, (p.limit ω).tree a = .inr v := by
  rcases ht : (p.limit ω).tree a with ⟨⟩ | v
  · obtain ⟨j, ⟨c, hc⟩, hj⟩ := (h.and_eventually ((P872.present_ae (g.node a)).1 ht)).exists
    rw [hc] at hj; cases hj
  · exact ⟨v, rfl⟩

/-- `P1153.matched_ev` with both side lengths. -/
theorem linked_ev (g : Good p ω) {a : S12.Address} {v} (hv : (p.limit ω).tree a = .inr v) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∃ R, Matched (p.finite j ω) a (p.scale j) (G (path v)) ((life v).toReal + 2).toNNReal ε R ∧
      ∀ i τ c, R i τ → finiteCaller (p.finite j ω) a = some c → ∀ s,
        |(sd (P661.callerSides (p.finite j ω).2.1 c (i + 1)) s : ℝ) / p.scale j - cd (path v) s τ| ≤ ε ∧
        |(sd (P661.callerSides (p.finite j ω).2.1 c i) s : ℝ) / p.scale j -
          Function.leftLim (cd (path v) s) τ| ≤ ε := by
  obtain ⟨h1, h2, h3⟩ := node_parts g.scale hv (g.node a) (g.life a v hv)
  set δ : ℝ := min (ε / 10) (1 / 2) with hδd
  have hδ : 0 < δ := lt_min (by positivity) (by norm_num)
  have hδ1 : δ ≤ ε / 10 := min_le_left _ _
  have hδ2 : δ ≤ 1 / 2 := min_le_right _ _
  have h4 : ∀ᶠ j in atTop, 4 / p.scale j < ε / 2 :=
    ((tendsto_const_nhds (x := (4:ℝ))).div_atTop g.scale).eventually_lt_const (by positivity)
  have h5 : ∀ᶠ j in atTop, 1 / T p j ≤ δ :=
    (((tendsto_const_nhds (x := (1:ℝ))).div_atTop (T_atTop g.scale)).eventually_lt_const hδ).mono
      fun _ h => h.le
  filter_upwards [h1, h2.eventually_lt_const (show (life v).toReal < (life v).toReal + 1 by linarith),
    h3 δ hδ ((life v).toReal + 2).toNNReal, h4, h5, g.ring a δ hδ, g.scale.eventually_gt_atTop 1]
    with j ⟨c, hc⟩ h2 h3 h4 h5 h6 h7
  obtain ⟨l, l1, l2⟩ := h3 c hc
  refine ⟨_, matched_link hc h7 hδ (by linarith) l1 h5 l2 ?_ h6, fun i τ c' hR hc' s => ?_⟩
  · rw [Real.coe_toNNReal _ (by positivity)]
    linarith
  · cases hc.symm.trans hc'
    obtain ⟨q1, q2⟩ := link_sides h7 l2 hR s
    exact ⟨q1.trans (by linarith), q2.trans (by linarith)⟩

/-- **The jump of a fixed rank**: size, kind, side lengths on both sides of it, number of its child. -/
theorem jump_limit (g : Good p ω) {a : S12.Address} {v} (hv : (p.limit ω).tree a = .inr v) {κ : ℚ} (hκ : 0 < κ)
    {f : Bool} {r : ℕ} (h : ∃ᶠ j in atTop, ((jumpIndices (p.finite j ω) a (p.scale j) κ f)[r]?).isSome) :
    ∃ (τ : ℝ≥0) (n : ℕ), ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∃ i e c,
      (jumpIndices (p.finite j ω) a (p.scale j) κ f)[r]? = some i ∧
      (requestTrace (p.finite j ω) a)[i]? = some e ∧ finiteCaller (p.finite j ω) a = some c ∧
      finiteCaller (p.finite j ω) (P873.child a n) = some (detachedCaller (p.finite j ω).2.1 c e) ∧
      abs ((stepSize e.step : ℝ) / p.scale j - |G (path v) τ|) ≤ ε ∧ isFace e.step = f ∧
      ∀ s, |(sd (P661.callerSides (p.finite j ω).2.1 c (i + 1)) s : ℝ) / p.scale j - cd (path v) s τ| ≤ ε ∧
        |(sd (P661.callerSides (p.finite j ω).2.1 c i) s : ℝ) / p.scale j -
          Function.leftLim (cd (path v) s) τ| ≤ ε := by
  have hκ' : (0:ℝ) < κ := by exact_mod_cast hκ
  set K : ℝ≥0 := ((life v).toReal + 2).toNNReal
  have hfin : ∀ η : ℝ, 0 < η → {τ | τ ≤ K ∧ η ≤ |G (path v) τ|}.Finite := fun η hη => finite_big _ K hη
  obtain ⟨J, ε₀, hε₀, hS⟩ := sep_exists hfin hκ' fun τ _ => (g.free a v hv κ hκ τ).1
  have C : Ctx p ω a (G (path v)) K κ J ε₀ :=
    ⟨g.scale, fun ε hε => matched_ev g.scale hv (g.node a) (g.life a v hv) g.ring hε, hε₀, hS⟩
  obtain ⟨τ, hτ, hd, hr⟩ : ∃ τ ∈ J, decide (0 < G (path v) τ) = f ∧ rk (G (path v)) J τ = r := by
    obtain ⟨j, hj, ⟨R, M⟩, hP⟩ :=
      (h.and_eventually ((C.ev ε₀ hε₀).and (g.scale.eventually_gt_atTop 0))).exists
    obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp hj
    obtain ⟨τ, h1, -, h2, h3⟩ := of_rank M (hS _ le_rfl) hP hi
    exact ⟨τ, h1, h2, h3⟩
  obtain ⟨n, hn⟩ := kid_exists C hfin hκ' g.ring (node_parts g.scale hv (g.node a) (g.life a v hv)).1
    (g.req a) hτ
  refine ⟨τ, n, fun ε hε => ?_⟩
  filter_upwards [hn, linked_ev g hv (lt_min hε hε₀), g.scale.eventually_gt_atTop 0]
    with j ⟨i, e, c, q1, q2, q3, q4⟩ ⟨R, M, hR⟩ hP
  have S := hS _ (min_le_right ε ε₀)
  rw [hd, hr] at q1
  obtain ⟨τ', h1, h2, h3, h4⟩ := of_rank M S hP q1
  obtain rfl := rk_inj h1 hτ (h3.trans hd.symm) (h4.trans hr.symm)
  have hm : min ε ε₀ ≤ ε := min_le_left _ _
  refine ⟨i, e, c, q1, q2, q3, q4, (M.size h2 q2).trans hm, ?_, fun s => ?_⟩
  · rw [M.kind h2 q2 (S.small.trans ((S.mem _).mp h1).2), hd]
  · obtain ⟨q5, q6⟩ := hR i _ c h2 q3 s
    exact ⟨q5.trans hm, q6.trans hm⟩

/-- A cutoff in the unit `palmBlue` selects the same steps as a cutoff in the unit of the scale. -/
theorem blue_same (g : Good p ω) {a : S12.Address} {v} (hv : (p.limit ω).tree a = .inr v) {q : ℚ} (hq : 0 < q) :
    ∃ κ : ℚ, 0 < κ ∧ ∀ᶠ j in atTop, ∀ f,
      jumpIndices (p.finite j ω) a (palmBlue (p.finite j ω)) q f =
        jumpIndices (p.finite j ω) a (p.scale j) κ f := by
  set L := (p.limit ω).perimeter []
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  have hqL : 0 < q * L := mul_pos hq' g.len
  set K : ℝ≥0 := ((life v).toReal + 2).toNNReal
  obtain ⟨J, ε₀, hε₀, hS⟩ := sep_exists (g := G (path v)) (K := K) (fun η hη => finite_big _ K hη) hqL
    fun τ _ => (g.free a v hv q hq τ).2
  have S := hS _ le_rfl
  obtain ⟨κ, k1, k2⟩ := exists_rat_btwn (show q * L - ε₀ / 4 < q * L by linarith)
  have hκ : (0:ℝ) < κ := by linarith [S.small]
  refine ⟨κ, by exact_mod_cast hκ, ?_⟩
  have hb := g.blue.const_mul (q : ℝ)
  filter_upwards [matched_ev g.scale hv (g.node a) (g.life a v hv) g.ring (show 0 < ε₀ / 4 by positivity),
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
theorem follow_child (g : Good p ω) {n : S12.Address} {s : ℕ} {a : S12.Address} {v}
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
  obtain ⟨τ, m, hm⟩ := jump_limit g hv hκ₂ (f := f) (r := r)
    (key.frequently.mono fun j ⟨d, i, e, _, q, _⟩ => by rw [q]; rfl)
  have hev : ∀ᶠ j in atTop, mosaicCaller (p.finite j ω) (P873.child n s) =
      finiteCaller (p.finite j ω) (P873.child a m) := by
    filter_upwards [key, hm 1 one_pos] with j ⟨d, i, e, q1, q2, q3, q4⟩ ⟨i', e', c', r1, r2, r3, r4, _⟩
    cases q1.symm.trans r3
    cases q2.symm.trans r1
    cases q3.symm.trans r2
    rw [q4, r4]
  obtain ⟨v', hv'⟩ := present g (a := P873.child a m)
    ((h.and hev).frequently.mono fun j ⟨⟨c, hc⟩, he⟩ => ⟨c, he ▸ hc⟩)
  exact ⟨_, v', hv', hev⟩

/-- **Chronological names lead to primary callers.** -/
theorem follow (g : Good p ω) (n : S12.Address)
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

end CriticalFK.P1311
