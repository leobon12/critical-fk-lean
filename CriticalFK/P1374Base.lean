import CriticalFK.P1153
import CriticalFK.P1311Match
import CriticalFK.P874Names

/-! P1374: steps of the finite trace at the jumps of the limit path (from `P1153`, `P1311Node`, without
the clauses on sources, targets and slices), and chronological names. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1374
open S08 I01 P1153

/-- What is used at one sample. -/
structure Base {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω) (ω : Ω) : Prop where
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

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω}

theorem present (g : Base p ω) {a : S12.Address}
    (h : ∃ᶠ j in atTop, ∃ c, finiteCaller (p.finite j ω) a = some c) : ∃ v, (p.limit ω).tree a = .inr v := by
  rcases ht : (p.limit ω).tree a with ⟨⟩ | v
  · obtain ⟨j, ⟨c, hc⟩, hj⟩ := (h.and_eventually ((P872.present_ae (g.node a)).1 ht)).exists
    rw [hc] at hj; cases hj
  · exact ⟨v, rfl⟩

/-- The time up to which steps and jumps are matched. -/
def top (v : S12.PrimaryNode) : ℝ≥0 := ((life v).toReal + 2).toNNReal

theorem base_ev (g : Base p ω) {a : S12.Address} {v} (hv : (p.limit ω).tree a = .inr v) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∃ R, Matched (p.finite j ω) a (p.scale j) (G (path v)) (top v) ε R :=
  matched_ev g.scale hv (g.node a) (g.life a v hv) g.ring hε

theorem call_ev (g : Base p ω) {a : S12.Address} {v} (hv : (p.limit ω).tree a = .inr v) :
    ∀ᶠ j in atTop, ∃ c, finiteCaller (p.finite j ω) a = some c :=
  (node_parts g.scale hv (g.node a) (g.life a v hv)).1

/-- The step number `I j` is the image of the time `τ` of the limit path, in every close matching. -/
def At (p : PrimaryData Ω) (ω : Ω) (a : S12.Address) (v : S12.PrimaryNode) (I : ℕ → ℕ) (τ : ℝ≥0) : Prop :=
  ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε ≤ ε₀, ∀ᶠ j in atTop, ∀ R,
    Matched (p.finite j ω) a (p.scale j) (G (path v)) (top v) ε R → R (I j) τ

theorem At.near (g : Base p ω) {a : S12.Address} {v} (hv : (p.limit ω).tree a = .inr v) {I τ} (h : At p ω a v I τ)
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ j in atTop, |(I j : ℝ) / F05.peelingTime (p.scale j) - τ| ≤ ε := by
  obtain ⟨ε₀, h0, h⟩ := h
  filter_upwards [h _ (min_le_left ε₀ ε), base_ev g hv (lt_min h0 hε)] with j h1 ⟨R, M⟩
  exact (M.near (h1 R M)).trans (min_le_right _ _)

theorem At.size (g : Base p ω) {a : S12.Address} {v} (hv : (p.limit ω).tree a = .inr v) {I τ} (h : At p ω a v I τ)
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ j in atTop, ∀ e, (requestTrace (p.finite j ω) a)[I j]? = some e →
      abs ((stepSize e.step : ℝ) / p.scale j - |G (path v) τ|) ≤ ε := by
  obtain ⟨ε₀, h0, h⟩ := h
  filter_upwards [h _ (min_le_left ε₀ ε), base_ev g hv (lt_min h0 hε)] with j h1 ⟨R, M⟩ e he
  exact (M.size (h1 R M) he).trans (min_le_right _ _)

theorem At.same (g : Base p ω) {a : S12.Address} {v} (hv : (p.limit ω).tree a = .inr v) {I I' τ}
    (h : At p ω a v I τ) (h' : At p ω a v I' τ) : ∀ᶠ j in atTop, I j = I' j := by
  obtain ⟨ε₀, h0, h⟩ := h
  obtain ⟨ε₁, h1, h'⟩ := h'
  filter_upwards [h _ (min_le_left ε₀ ε₁), h' _ (min_le_right ε₀ ε₁), base_ev g hv (lt_min h0 h1)] with j h2 h3 ⟨R, M⟩
  exact M.right (h2 R M) (h3 R M)

/-- The step selected by a rank, from the matching. -/
theorem at_of (g : Base p ω) {a : S12.Address} {v} {κ : ℚ} {J : Finset ℝ≥0} {ε₀ : ℝ} (h0 : 0 < ε₀)
    (hS : ∀ ε ≤ ε₀, Sep (G (path v)) (top v) κ J ε) {τ : ℝ≥0} (hτ : τ ∈ J) :
    At p ω a v (fun j => ((jumpIndices (p.finite j ω) a (p.scale j) κ (decide (0 < G (path v) τ)))[
      rk (G (path v)) J τ]?).getD 0) τ := by
  refine ⟨ε₀, h0, fun ε hε => ?_⟩
  filter_upwards [g.scale.eventually_gt_atTop 0] with j hP R M
  have S := hS ε hε
  obtain ⟨h1, h2⟩ := (S.mem τ).1 hτ
  obtain ⟨i, hi⟩ := M.find τ h1 (S.small.trans h2)
  rwa [jump_rank M S hP hi hτ]

/-- **The child at a jump of the limit**: its step and its number. -/
theorem jump_kid (g : Base p ω) {a : S12.Address} {v} (hv : (p.limit ω).tree a = .inr v) {τ : ℝ≥0}
    (hτ : τ ≤ top v) (h0 : G (path v) τ ≠ 0) :
    ∃ (I : ℕ → ℕ) (n : ℕ), At p ω a v I τ ∧ ∀ᶠ j in atTop, ∃ e c,
      (requestTrace (p.finite j ω) a)[I j]? = some e ∧ finiteCaller (p.finite j ω) a = some c ∧
      finiteCaller (p.finite j ω) (P873.child a n) = some (detachedCaller (p.finite j ω).2.1 c e) := by
  have hfin : ∀ η : ℝ, 0 < η → {τ | τ ≤ top v ∧ η ≤ |G (path v) τ|}.Finite := fun η hη => finite_big _ _ hη
  have hpos := abs_pos.2 h0
  obtain ⟨κ, hκ, hle, hne⟩ := cutoff_exists hfin (half_pos hpos)
  have hκ' : (0:ℝ) < κ := by exact_mod_cast hκ
  obtain ⟨J, ε₀, hε₀, hS⟩ := sep_exists hfin hκ' hne
  have hJ : τ ∈ J := ((hS _ le_rfl).mem τ).2 ⟨hτ, by linarith⟩
  have C : Ctx p ω a (G (path v)) (top v) κ J ε₀ := ⟨g.scale, fun ε hε => base_ev g hv hε, hε₀, hS⟩
  obtain ⟨n, hn⟩ := kid_exists C hfin hκ' g.ring (call_ev g hv) (g.req a) hJ
  refine ⟨_, n, at_of g hε₀ hS hJ, hn.mono ?_⟩
  rintro j ⟨i, e, c, q1, q2, q3, q4⟩
  exact ⟨e, c, by simpa only [q1, Option.getD_some] using q2, q3, q4⟩

/-- The jump behind a selector of the finite traces. -/
theorem jump_selected (g : Base p ω) {a : S12.Address} {v} (hv : (p.limit ω).tree a = .inr v) {κ : ℚ} (hκ : 0 < κ)
    {f : Bool} {r : ℕ} (h : ∃ᶠ j in atTop, ((jumpIndices (p.finite j ω) a (p.scale j) κ f)[r]?).isSome) :
    ∃ (I : ℕ → ℕ) (τ : ℝ≥0), τ ≤ top v ∧ G (path v) τ ≠ 0 ∧ At p ω a v I τ ∧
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
  obtain ⟨h1, h2⟩ := ((hS _ le_rfl).mem τ).1 hτ
  refine ⟨_, τ, h1, abs_pos.1 (hκ'.trans h2), at_of g hε₀ hS hτ, ?_⟩
  filter_upwards [base_ev g hv hε₀, g.scale.eventually_gt_atTop 0] with j ⟨R, M⟩ hP
  obtain ⟨i, hi⟩ := M.find τ h1 ((hS _ le_rfl).small.trans h2)
  have := jump_rank M (hS _ le_rfl) hP hi hτ
  rw [hd, hr] at this ⊢
  rw [this]; rfl

/-- **A large step near a time** is the step at the jump at this time. -/
theorem big_near (g : Base p ω) {a : S12.Address} {v} (hv : (p.limit ω).tree a = .inr v) {s δ : ℝ} (hs : 0 < s)
    (hδ : 0 < δ) {θ : ℝ≥0} (hno : ∀ τ ≤ top v, τ ≠ θ → |(τ : ℝ) - θ| ≤ 2 * δ → |G (path v) τ| < s / 2)
    {I : ℕ → ℕ} (hI : G (path v) θ ≠ 0 → At p ω a v I θ) :
    ∀ᶠ j in atTop, ∀ (i : ℕ) e, (requestTrace (p.finite j ω) a)[i]? = some e →
      |(i : ℝ) / F05.peelingTime (p.scale j) - θ| ≤ δ → s * p.scale j < stepSize e.step →
      G (path v) θ ≠ 0 ∧ i = I j := by
  obtain ⟨ε₀, h0, hA⟩ : ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε ≤ ε₀, ∀ᶠ j in atTop, ∀ R, G (path v) θ ≠ 0 →
      Matched (p.finite j ω) a (p.scale j) (G (path v)) (top v) ε R → R (I j) θ := by
    by_cases h : G (path v) θ = 0
    · exact ⟨1, one_pos, fun ε _ => Eventually.of_forall fun j R h' => absurd h h'⟩
    · obtain ⟨ε₀, h0, h1⟩ := hI h
      exact ⟨ε₀, h0, fun ε hε => (h1 ε hε).mono fun j h2 R _ M => h2 R M⟩
  have m3 := min_le_left ε₀ (min (s/2) δ)
  have m0 := min_le_right ε₀ (min (s/2) δ)
  have m1 := m0.trans (min_le_left (s/2) δ)
  have m2 := m0.trans (min_le_right (s/2) δ)
  filter_upwards [base_ev g hv (lt_min h0 (lt_min (half_pos hs) hδ)), g.scale.eventually_gt_atTop 0, hA _ m3]
    with j ⟨R, M⟩ hP hA i e he h1 h2
  obtain ⟨τ, hR⟩ := M.all i (List.getElem?_eq_some_iff.mp he).1
  have h3 := abs_le.1 (M.size hR he)
  have h4 := abs_le.1 (M.near hR)
  have h5 := abs_le.1 h1
  rw [← lt_div_iff₀ hP] at h2
  have h6 : s / 2 < |G (path v) τ| := by linarith [h3.2]
  obtain rfl : τ = θ := by
    by_contra hne
    exact absurd (hno τ (M.dom hR).2 hne (abs_le.2 ⟨by linarith [h4.2], by linarith [h4.1]⟩)) (not_lt.2 h6.le)
  have h7 : G (path v) τ ≠ 0 := fun h => by rw [h, abs_zero] at h6; linarith
  exact ⟨h7, M.right hR (hA R h7 M)⟩

/-- Near every time there are no other large jumps. -/
theorem isolate (v : S12.PrimaryNode) (θ : ℝ≥0) {s : ℝ} (hs : 0 < s) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ τ ≤ top v, τ ≠ θ → |(τ : ℝ) - θ| ≤ 2 * δ → |G (path v) τ| < s := by
  have hF := finite_big (path v) (top v) hs
  obtain ⟨ε, h1, h2⟩ := margin hF.toFinset fun τ => |(τ : ℝ) - θ|
  refine ⟨ε / 2, by positivity, fun τ hτ hne h => ?_⟩
  by_contra hc
  have := h2 τ (hF.mem_toFinset.2 ⟨hτ, not_lt.1 hc⟩) (abs_pos.2 (sub_ne_zero.2 fun h => hne (NNReal.coe_injective h)))
  linarith

end CriticalFK.P1374
