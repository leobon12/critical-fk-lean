import CriticalFK.P1649Tops
import CriticalFK.P1647Settle
import CriticalFK.P1649Own
import CriticalFK.P873Node

/-! P1649: names of the callers at which something is done, one name for the inside of each designated ring, and `Ctx` at a late sample. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1649
open I01 S08 P965 P873 P872 P865 P1514 P1153 P1374
open P1645 (Here)

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {m : MosaicMarks} {n : S12.Address} {h : ℕ} {t u : MosaicTime}

/-- `n` is a root, or there is a working piece at `n` or below. -/
def Base0 (h : ℕ) (n : S12.Address) : Prop := n = [] ∨ n = [0] ∨
  ∃ (i : ℕ) (r : MosaicRequest), (mosaicRequests h)[i]? = some r ∧ ¬ IsCentral r ∧ (∀ a, r ≠ .fresh a) ∧ P865.Under n r.address

/-- The child `s` of `n` is cut off at the designated jump number `i`. -/
def Kid (p : PrimaryData Ω) (ω : Ω) (h : ℕ) (m : MosaicMarks) (n : S12.Address) (i s : ℕ) : Prop :=
  ∀ᶠ j in atTop, (∃ c, mosaicCaller (p.finite j ω) (P873.child n s) = some c) ∧
    designatedStep (p.finite j ω) (p.scale j) (mosaicRequests h) m n i = some (birthStep (p.finite j ω) n s)

/-- One name for the inside of the ring number `i`; a name from `Base0` if there is one. -/
def kid (p : PrimaryData Ω) (ω : Ω) (h : ℕ) (m : MosaicMarks) (n : S12.Address) (i : ℕ) : ℕ :=
  Classical.epsilon fun s => Kid p ω h m n i s ∧ ∀ s', Kid p ω h m n i s' → Base0 h (P873.child n s') → Base0 h (P873.child n s)

/-- The names. -/
def Names (p : PrimaryData Ω) (ω : Ω) (h : ℕ) (m : MosaicMarks) : Set S12.Address :=
  {n | Base0 h n ∨ ∃ (i : ℕ) (r : MosaicRequest), (mosaicRequests h)[i]? = some r ∧ r.isJump = true ∧ Base0 h r.address ∧ n = P873.child r.address (kid p ω h m r.address i)}

theorem Base0.named (H : Base0 h n) : Named (mosaicRequests h) n := by
  rcases H with h1 | h1 | ⟨i, r, hi, h0, -, hu⟩
  · exact .inl h1
  · exact .inr (.inl h1)
  · exact .inr (.inr ⟨r, List.mem_of_getElem? hi, h0, hu⟩)

theorem Base0.of {i : ℕ} {r : MosaicRequest} (hi : (mosaicRequests h)[i]? = some r) (h0 : ¬ IsCentral r) (hf : ∀ a, r ≠ .fresh a) : Base0 h r.address :=
  .inr (.inr ⟨i, r, hi, h0, hf, .refl⟩)

theorem root_ne (n : S12.Address) (s : ℕ) : P873.child n s ≠ [] ∧ P873.child n s ≠ [0] := by
  obtain ⟨i, h1, h2⟩ := P873.child_eq_append n s
  rw [h1]; exact ⟨by simp, h2⟩

theorem child_cases (n : S12.Address) : n = [] ∨ n = [0] ∨ ∃ b s, n = P873.child b s :=
  P964.name_induction (C := fun n => n = [] ∨ n = [0] ∨ ∃ b s, n = P873.child b s) (.inl rfl) (.inr (.inl rfl)) (fun n s _ => .inr (.inr ⟨n, s, rfl⟩)) n

theorem Base0.parent {s : ℕ} (H : Base0 h (P873.child n s)) : (∃ (i : ℕ) (r : MosaicRequest), (mosaicRequests h)[i]? = some r ∧ ¬ IsCentral r ∧ (∀ a, r ≠ .fresh a) ∧
    P865.Under (P873.child n s) r.address) ∧ Base0 h n := by
  have key : ∃ (i : ℕ) (r : MosaicRequest), (mosaicRequests h)[i]? = some r ∧ ¬ IsCentral r ∧ (∀ a, r ≠ .fresh a) ∧ P865.Under (P873.child n s) r.address := by
    rcases H with h1 | h1 | h1
    · exact absurd h1 (root_ne n s).1
    · exact absurd h1 (root_ne n s).2
    · exact h1
  obtain ⟨i, r, h1, h2, h3, h4⟩ := key
  exact ⟨⟨i, r, h1, h2, h3, h4⟩, .inr (.inr ⟨i, r, h1, h2, h3, .head ⟨s, rfl⟩ h4⟩)⟩

theorem Late.here0 (L : Late p ω m h) (H : Base0 h n) : Here p ω n := caller_ev L.typ H.named

theorem kid_spec {i s : ℕ} (H : Kid p ω h m n i s) : Kid p ω h m n i (kid p ω h m n i) ∧
    ∀ s', Kid p ω h m n i s' → Base0 h (P873.child n s') → Base0 h (P873.child n (kid p ω h m n i)) := by
  refine Classical.epsilon_spec (p := fun s => Kid p ω h m n i s ∧ ∀ s', Kid p ω h m n i s' → Base0 h (P873.child n s') → Base0 h (P873.child n s)) ?_
  by_cases h1 : ∃ s', Kid p ω h m n i s' ∧ Base0 h (P873.child n s')
  · obtain ⟨s', h2, h3⟩ := h1; exact ⟨s', h2, fun _ _ _ => h3⟩
  · exact ⟨s, H, fun s' h2 h3 => absurd ⟨s', h2, h3⟩ h1⟩

theorem mem_jump {x : PalmSample} {a : S12.Address} {P : ℝ} {κ : ℚ} {i : ℕ} {e} (he : (requestTrace x a)[i]? = some e) :
    (∃ f, i ∈ jumpIndices x a P κ f) ↔ (κ : ℝ) * P < stepSize e.step := by
  have hl := (List.getElem?_eq_some_iff.1 he).1
  unfold jumpIndices
  simp only [List.mem_filter, List.mem_range, hl, true_and, he, Option.map_some]
  cases hs : e.step with
  | bridge s k =>
    simp only [stepSize]
    constructor
    · rintro ⟨f, h⟩; have := of_decide_eq_true h; exact this.2
    · intro h; exact ⟨false, by simpa using h⟩
  | face s r =>
    simp only [stepSize]
    constructor
    · rintro ⟨f, h⟩; have := of_decide_eq_true h; exact_mod_cast this.2
    · intro h; exact ⟨true, by simpa using h⟩

/-- **A designated jump has a child with a name.** -/
theorem Late.kid_exists (L : Late p ω m h) (hn : Here p ω n) {i : ℕ} {r : MosaicRequest} (hi : (mosaicRequests h)[i]? = some r) (ha : r.address = n)
    (hj : r.isJump = true) : ∃ s, Kid p ω h m n i s := by
  have g := L.set.ready.base
  obtain ⟨a, v, hv, hf⟩ := follow g n hn
  have hd0 : ∀ᶠ j in atTop, (designatedStep (p.finite j ω) (p.scale j) (mosaicRequests h) m n i).isSome :=
    (L.legal.at hi).mono fun j hV => by obtain ⟨k, h1, -⟩ := P1644.jump_ok hi ha hj hV; rw [h1]; rfl
  obtain ⟨I, τ, hτ, h0, hI, hd⟩ := designated_limit g hv hf L.legal.positive hd0
  have hG := abs_pos.2 h0
  have hl := g.len
  obtain ⟨q, q1, q2⟩ := exists_rat_btwn (show (0 : ℝ) < |G (path v) τ| / 2 / (p.limit ω).perimeter [] by positivity)
  have hq : 0 < q := by exact_mod_cast q1
  rw [lt_div_iff₀ hl] at q2
  obtain ⟨κ, hκ, hsame⟩ := blue_same g hv hq
  have hκ' : (0:ℝ) < κ := by exact_mod_cast hκ
  -- the jump is selected by the cutoff
  have hP := g.scale
  have bsz : ∀ᶠ j in atTop, ∀ e, (requestTrace (p.finite j ω) a)[I j]? = some e → (q : ℝ) * palmBlue (p.finite j ω) < stepSize e.step := by
    filter_upwards [hI.size g hv (show 0 < |G (path v) τ| / 4 by positivity), (g.blue.const_mul (q : ℝ)).eventually (gt_mem_nhds q2), hP.eventually_gt_atTop 0]
      with j h1 h2 h3 e he
    have h4 := (abs_le.1 (h1 e he)).1
    rw [← mul_div_assoc] at h2
    rw [← div_lt_div_iff_of_pos_right h3]
    linarith
  obtain ⟨J, ε₀, hε₀, hS⟩ := sep_exists (g := G (path v)) (K := P1374.top v) (fun η hη => finite_big _ _ hη) hκ' fun τ _ => (g.free a v hv κ hκ τ).1
  have tr : ∀ᶠ j in atTop, ∃ e, (requestTrace (p.finite j ω) a)[I j]? = some e := by
    obtain ⟨ε₁, k1, k2⟩ := hI
    filter_upwards [k2 _ le_rfl, base_ev g hv k1] with j h1 ⟨R, M⟩
    exact ⟨_, List.getElem?_eq_getElem (M.dom (h1 R M)).1⟩
  have mem : ∀ᶠ j in atTop, ∃ f, I j ∈ jumpIndices (p.finite j ω) a (p.scale j) κ f := by
    filter_upwards [bsz, tr, hsame] with j h1 ⟨e, he⟩ h2
    obtain ⟨f, h3⟩ := (mem_jump he).2 (h1 e he)
    exact ⟨f, h2 f ▸ h3⟩
  have hJ : τ ∈ J := by
    refine ((hS _ le_rfl).mem τ).2 ⟨hτ, ?_⟩
    by_contra hn
    have hlt := lt_of_le_of_ne (not_lt.1 hn) (g.free a v hv κ hκ τ).1
    obtain ⟨j, ⟨f, h1⟩, h2, ⟨e, h3⟩, h4⟩ := (mem.and ((hI.size g hv (half_pos (sub_pos.2 hlt))).and (tr.and (hP.eventually_gt_atTop 0)))).exists
    have h5 := (abs_le.1 (h2 e h3)).2
    have h6 := (mem_jump h3).1 ⟨f, h1⟩
    rw [← lt_div_iff₀ h4] at h6
    linarith
  have sel : ∀ᶠ j in atTop, (jumpIndices (p.finite j ω) a (p.scale j) κ (decide (0 < G (path v) τ)))[rk (G (path v)) J τ]? = some (I j) := by
    obtain ⟨ε₁, k1, k2⟩ := hI
    filter_upwards [k2 _ (min_le_left _ ε₀), base_ev g hv (lt_min k1 hε₀), hP.eventually_gt_atTop 0] with j h1 ⟨R, M⟩ h3
    exact jump_rank M (hS _ (min_le_right _ _)) h3 (h1 R M) hJ
  refine ⟨Encodable.encode (decide (0 < G (path v) τ), q, rk (G (path v)) J τ), ?_⟩
  filter_upwards [sel, hsame, hf, hn, hd, tr] with j h1 h2 h3 ⟨c, hc⟩ h5 ⟨e, he⟩
  rw [← h2, ← P1374.jumps_same h3] at h1
  refine ⟨⟨_, mosaicCaller_jump hc hq h1 (by rw [P1374.trace_same h3]; exact he)⟩, ?_⟩
  rw [h5]
  simp [birthStep, Encodable.encodek, h1]

end CriticalFK.P1649
