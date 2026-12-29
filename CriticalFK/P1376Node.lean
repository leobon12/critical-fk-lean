import CriticalFK.P1311Node
import CriticalFK.P1376Free

/-! P1376: at one good sample the jump of a fixed rank above a fixed cutoff belongs to a fixed jump
of the limit path; chronological names lead to primary callers. As `P1311Node`, but nothing is
asked of sources, targets and slices of rings. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1376
open S08 I01 P1153

/-- What is used of the extraction at one sample. -/
structure Good {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω) (ω : Ω) : Prop where
  scale : Tendsto p.scale atTop atTop
  node : ∀ a, Tendsto (fun j => finitePrimary (p.finite j ω) (p.scale j) (pairAreaUnit (p.scale j)) a)
    atTop (𝓝 ((p.limit ω).tree a))
  ring : RingBalance p ω
  life : ∀ a v, (p.limit ω).tree a = .inr v → life v ≠ ⊤
  len : 0 < (p.limit ω).perimeter []
  blue : Tendsto (fun j => (palmBlue (p.finite j ω) : ℝ) / p.scale j) atTop (𝓝 ((p.limit ω).perimeter []))
  req : ∀ a i, (∃ᶠ j in atTop, ∃ c, finiteCaller (p.finite j ω) (P873.child a i) = some c) → Requested p ω a i
  free : ∀ a v, (p.limit ω).tree a = .inr v → ∀ κ : ℚ, 0 < κ → ∀ τ,
    |G (path v) τ| ≠ κ ∧ |G (path v) τ| ≠ κ * (p.limit ω).perimeter []
  dense : ∀ a v, (p.limit ω).tree a = .inr v → ∀ u τ : ℝ≥0, u < τ → G (path v) τ ≠ 0 →
    ∃ σ ∈ Ioo u τ, G (path v) σ ≠ 0
  sweep : SweepMesh p ω
  flags : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ t r r', dist (p.placement ω j (ST1.flagInclusion _ t r))
    (p.placement ω j (ST1.flagInclusion _ t r')) < ε
  near : ∀ a (ε : ℝ), 0 < ε → ∀ᶠ j in atTop, ∀ y ∈ finitePrimaryCell p ω j a,
    ∃ w ∈ (p.limit ω).cell a, dist y w < ε
  small : ∀ a (ε : ℝ), 0 < ε → {i | ¬ Small ε ((p.limit ω).cell (P873.child a i))}.Finite

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω}

theorem present (g : Good p ω) {a : S12.Address}
    (h : ∃ᶠ j in atTop, ∃ c, finiteCaller (p.finite j ω) a = some c) : ∃ v, (p.limit ω).tree a = .inr v := by
  rcases ht : (p.limit ω).tree a with ⟨⟩ | v
  · obtain ⟨j, ⟨c, hc⟩, hj⟩ := (h.and_eventually ((P872.present_ae (g.node a)).1 ht)).exists
    rw [hc] at hj; cases hj
  · exact ⟨v, rfl⟩

/-- The time up to which the path of a node is read. -/
def upTo (v : S12.PrimaryNode) : ℝ≥0 := ((life v).toReal + 2).toNNReal

theorem Good.big (v : S12.PrimaryNode) : ∀ η : ℝ, 0 < η → {τ | τ ≤ upTo v ∧ η ≤ |G (path v) τ|}.Finite :=
  fun _ hη => finite_big _ _ hη

/-- The large jumps above a cutoff which is no size of a jump. -/
theorem ctx (g : Good p ω) {a : S12.Address} {v} (hv : (p.limit ω).tree a = .inr v) {κ : ℚ} (hκ : 0 < κ)
    (hne : ∀ τ ≤ upTo v, |G (path v) τ| ≠ κ) :
    ∃ J ε₀, Ctx p ω a (G (path v)) (upTo v) κ J ε₀ := by
  obtain ⟨J, ε₀, hε₀, hS⟩ := sep_exists (Good.big v) (show (0:ℝ) < κ by exact_mod_cast hκ) hne
  exact ⟨J, ε₀, g.scale, fun ε hε => matched_ev g.scale hv (g.node a) (g.life a v hv) g.ring hε, hε₀, hS⟩

/-- A jump rank which occurs again and again belongs to one jump of the limit. -/
theorem jump_time {a : S12.Address} {v} {κ : ℚ}
    {J ε₀} (C : Ctx p ω a (G (path v)) (upTo v) κ J ε₀) {f : Bool} {r : ℕ}
    (h : ∃ᶠ j in atTop, ((jumpIndices (p.finite j ω) a (p.scale j) κ f)[r]?).isSome) :
    ∃ τ ∈ J, decide (0 < G (path v) τ) = f ∧ rk (G (path v)) J τ = r := by
  obtain ⟨j, hj, ⟨R, M⟩, hP⟩ :=
    (h.and_eventually ((C.ev ε₀ C.pos).and (C.scale.eventually_gt_atTop 0))).exists
  obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp hj
  obtain ⟨τ, h1, -, h2, h3⟩ := of_rank M (C.sep _ le_rfl) hP hi
  exact ⟨τ, h1, h2, h3⟩

/-- The child behind a fixed large jump. -/
theorem kid (g : Good p ω) {a : S12.Address} {v} (hv : (p.limit ω).tree a = .inr v) {κ : ℚ} (hκ : 0 < κ)
    {J ε₀} (C : Ctx p ω a (G (path v)) (upTo v) κ J ε₀) {τ : ℝ≥0} (hτ : τ ∈ J) :
    ∃ n, ∀ᶠ j in atTop, ∃ i e c,
      (jumpIndices (p.finite j ω) a (p.scale j) κ (decide (0 < G (path v) τ)))[rk (G (path v)) J τ]? = some i ∧
      (requestTrace (p.finite j ω) a)[i]? = some e ∧ finiteCaller (p.finite j ω) a = some c ∧
      finiteCaller (p.finite j ω) (P873.child a n) = some (detachedCaller (p.finite j ω).2.1 c e) :=
  kid_exists C (Good.big v) (by exact_mod_cast hκ) g.ring
    (node_parts g.scale hv (g.node a) (g.life a v hv)).1 (g.req a) hτ

theorem jump_child (g : Good p ω) {a : S12.Address} {v} (hv : (p.limit ω).tree a = .inr v) {κ : ℚ} (hκ : 0 < κ)
    {f : Bool} {r : ℕ} (h : ∃ᶠ j in atTop, ((jumpIndices (p.finite j ω) a (p.scale j) κ f)[r]?).isSome) :
    ∃ n : ℕ, ∀ᶠ j in atTop, ∃ i e c,
      (jumpIndices (p.finite j ω) a (p.scale j) κ f)[r]? = some i ∧
      (requestTrace (p.finite j ω) a)[i]? = some e ∧ finiteCaller (p.finite j ω) a = some c ∧
      finiteCaller (p.finite j ω) (P873.child a n) = some (detachedCaller (p.finite j ω).2.1 c e) := by
  obtain ⟨J, ε₀, C⟩ := ctx g hv hκ fun τ _ => (g.free a v hv κ hκ τ).1
  obtain ⟨τ, hτ, rfl, rfl⟩ := jump_time C h
  exact kid g hv hκ C hτ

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
  obtain ⟨f, κ, r, hdec, hκ, -⟩ := P1311.descend_letter h1
  obtain ⟨κ₂, hκ₂, hsame⟩ := blue_same g hv hκ
  have key : ∀ᶠ j in atTop, ∃ d i e, finiteCaller (p.finite j ω) a = some d ∧
      (jumpIndices (p.finite j ω) a (p.scale j) κ₂ f)[r]? = some i ∧
      (requestTrace (p.finite j ω) a)[i]? = some e ∧
      mosaicCaller (p.finite j ω) (P873.child n s) = some (detachedCaller (p.finite j ω).2.1 d e) := by
    filter_upwards [h', hsame] with j ⟨d, c, q1, q2, q3⟩ hj
    obtain ⟨f', κ', r', q4, -, q5⟩ := P1311.descend_letter q2
    cases hdec.symm.trans q4
    obtain ⟨i, e, q6, q7, rfl⟩ := q5 a q1
    exact ⟨d, i, e, q1, hj f ▸ q6, q7, q3⟩
  obtain ⟨m, hm⟩ := jump_child g hv hκ₂ (f := f) (r := r)
    (key.frequently.mono fun j ⟨d, i, e, _, q, _⟩ => by rw [q]; rfl)
  have hev : ∀ᶠ j in atTop, mosaicCaller (p.finite j ω) (P873.child n s) =
      finiteCaller (p.finite j ω) (P873.child a m) := by
    filter_upwards [key, hm] with j ⟨d, i, e, q1, q2, q3, q4⟩ ⟨i', e', c', r1, r2, r3, r4⟩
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

end CriticalFK.P1376
#print axioms CriticalFK.P1376.follow
