import CriticalFK.P2124Rank
import CriticalFK.P2124Count
import CriticalFK.P2124Sample
import CriticalFK.P1693Index
import CriticalFK.P1693Rank
import CriticalFK.P910Trace

/-! P2124: one entry of a sweep at one sample, with all its numbers; the choice of the jump with rank r. -/
noncomputable section
open Set
open scoped NNReal Classical
namespace CriticalFK.P2124
open I01 S08 P1153 P1192 P1693

variable {c : FiniteChartCode} {x : PalmSample} {P : ℝ} {m : MosaicMarks}

/-- The word of the sweep number k. -/
def wordOf (c : FiniteChartCode) (x : PalmSample) (P : ℝ) (m : MosaicMarks) (k : ℕ) : List RawMove := (actualSweep x P c.key.requests m k).map Prod.fst

/-- **An entry of a sweep.** -/
theorem entry_data (hR : c.Realized x P m) {i : ℕ} {a u v} (hi : requestAt c i = some (.sweep a u v)) :
    ∃ q d z, (finiteMosaicPieces x P c.key.requests m)[i]? = some q ∧
      pieceWithSweep (finiteMosaicPieces x P c.key.requests m) (sweepRank (mosaicRequests c.key.requests) i) = some q ∧
      mosaicCaller x q.request.address = some d ∧ q.before = some z ∧
      entries x P c.key.requests m (sweepRank (mosaicRequests c.key.requests) i) = q.events.map (fun e => some (detachedCaller x.2.1 d e)) ∧
      wordOf c x P m (sweepRank (mosaicRequests c.key.requests) i) = (q.events.map (·.step)).map forgetStep ∧
      q.events.length ≤ q.last - q.first ∧
      (∀ n < q.events.length, (runLengths z.frame.lengths ((q.events.map (·.step)).take n)).isSome) ∧
      ∀ e ∈ q.events, (∀ s j, e.step = .bridge s j → j = e.child.filling.1) ∧ ∀ s runs, e.step = .face s runs → runs.sum = e.child.filling.1 := by
  have hq := P1159.piece_at (x := x) (P := P) (m := m) hi
  have hk := P1159.sweep_piece (x := x) (P := P) (m := m) hi rfl
  set q := readMosaicPiece x P (mosaicRequests c.key.requests) m i (.sweep a u v) with hqd
  obtain ⟨r1, r2, r3⟩ := sweep_parts hq hi
  obtain ⟨-, h3, -⟩ := hR.1.2.1 q (List.mem_of_getElem? hq)
  obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 h3
  obtain ⟨d, hd⟩ : ∃ d, mosaicCaller x a = some d := P1311.state_caller (r2 ▸ h3)
  have hd' : mosaicCaller x q.request.address = some d := by rw [r1]; exact hd
  refine ⟨q, d, z, hq, hk, hd', hz, ?_, ?_, ?_, fun n hn => ?_, fun e he => ?_⟩
  · rw [entries, hk, Option.map_some, Option.getD_some]
    refine range_map_get _ _ _ fun n e he => ?_
    simp only [sweepEntry, hd', he, Option.bind_eq_bind, Option.bind_some]
  · unfold wordOf actualSweep
    rw [hk]
    simp only [Option.map_some, Option.getD_some, List.map_map]
    rfl
  · rw [r3]; exact List.length_take_le _ _
  · obtain ⟨e, he⟩ : ∃ e, q.events[n]? = some e := ⟨_, List.getElem?_eq_getElem hn⟩
    rw [r3, List.getElem?_take] at he
    split_ifs at he with h4
    rw [List.getElem?_drop] at he
    have hz' : mosaicState x a q.first = some z := by rw [← r2]; exact hz
    obtain ⟨e0, he0⟩ : ∃ e0, (mosaicTrace x a)[q.first]? = some e0 :=
      ⟨_, List.getElem?_eq_getElem (by have := (List.getElem?_eq_some_iff.1 he).1; omega)⟩
    obtain ⟨-, -, -, fuel, z4⟩ := start_state hd hz' he0
    rw [r3, z4, List.map_take, List.take_take]
    refine run_prefix _ _ ((peelTrace x.2.1 fuel z).map (·.step)).length _ ?_ ?_
    · rw [r3, z4, List.length_take] at hn
      rw [List.length_map]; omega
    · rw [List.take_length, (P910.trace_perimeters fuel z).2]; rfl
  · have hmem : e ∈ callerTrace x.2.1 d := by
      rw [← P874.requestTrace_eq hd]
      rw [r3] at he
      exact List.mem_of_mem_drop (List.mem_of_mem_take he)
    exact P1153.child_length hmem

/-- The size of a disk against the change of the perimeter. -/
theorem size_close {a : F14.Step} {f : ℕ} (h1 : ∀ s j, a = .bridge s j → j = f) (h2 : ∀ s runs, a = .face s runs → runs.sum = f) {B : ℝ}
    (hB : ∀ s runs, a = .face s runs → |(runs.sum : ℝ) - runs.length| ≤ B) (h0 : 0 ≤ B) : abs ((f : ℝ) - |((forgetStep a).2 : ℝ)|) ≤ B + 2 := by
  cases a with
  | bridge s j =>
    rw [← h1 s j rfl]
    simp only [forgetStep, F14.Step.increment]
    push_cast
    rw [show (-(j : ℝ) - 2) = -(j + 2) by ring, abs_neg, abs_of_nonneg (by positivity : (0 : ℝ) ≤ j + 2)]
    rw [show (j : ℝ) - (j + 2) = -2 by ring, abs_neg, abs_two]; linarith
  | face s runs =>
    rw [← h2 s runs rfl]
    have := hB s runs rfl
    simp only [forgetStep, F14.Step.increment]
    push_cast
    have h3 := abs_abs_sub_abs_le ((runs.length : ℝ) - 2) runs.length
    rw [show (runs.length : ℝ) - 2 - runs.length = -2 by ring, abs_neg, abs_two, abs_of_nonneg (Nat.cast_nonneg _ : (0 : ℝ) ≤ runs.length)] at h3
    have h4 := abs_sub_le (runs.sum : ℝ) runs.length |(runs.length : ℝ) - 2|
    have h5 := h3
    rw [abs_sub_comm] at h5
    push_cast at this h4 ⊢
    linarith

/-! ### The choice of the jump -/

/-- Limit scales with different jump sizes, infinitely many in each sweep. -/
structure Regular (c : FiniteChartCode) (s : ChartScales) : Prop where
  apart : ∀ k k' θ θ', IsRank c k → IsRank c k' → G (s.2.2 k) θ ≠ 0 → |G (s.2.2 k) θ| = |G (s.2.2 k') θ'| → k = k' ∧ θ = θ'
  many : ∀ k, IsRank c k → {θ | G (s.2.2 k) θ ≠ 0}.Infinite

theorem choose_spot {s : ChartScales} (hs : Regular c s) {ss : List ℕ} (hss : ∀ k ∈ ss, IsRank c k) (hne : ss ≠ []) (r : ℕ) (T : ℝ≥0) :
    ∃ (K : ℝ≥0) (κ δ : ℝ) (J : ℕ → Finset ℝ≥0) (k : ℕ) (θ : ℝ≥0), T + 1 ≤ K ∧ 0 < κ ∧ 0 < δ ∧
      (∀ k θ, θ ∈ J k ↔ θ ≤ K ∧ κ < |G (s.2.2 k) θ|) ∧ (∀ k ∈ ss, ∀ θ ≤ K, δ ≤ abs (|G (s.2.2 k) θ| - κ)) ∧
      (∀ k ∈ ss, ∀ θ ∈ J k, ∀ k' ∈ ss, ∀ θ' ∈ J k', (k, θ) ≠ (k', θ') → δ ≤ abs (|G (s.2.2 k) θ| - |G (s.2.2 k') θ'|)) ∧
      (jumpList s.2.2 ss J)[r]? = some (k, θ) := by
  obtain ⟨k0, hk0⟩ := List.exists_mem_of_ne_nil _ hne
  obtain ⟨A, hA, hAc⟩ := (hs.many k0 (hss k0 hk0)).exists_subset_card_eq (r + 1)
  obtain ⟨K, hK⟩ : ∃ K : ℝ≥0, T + 1 ≤ K ∧ ∀ θ ∈ A, θ ≤ K := ⟨max (T + 1) (A.sup id), le_max_left _ _, fun θ hθ => (Finset.le_sup (f := id) hθ).trans (le_max_right _ _)⟩
  obtain ⟨η, hη, hηA⟩ := P1159.finset_gap A fun θ => G (s.2.2 k0) θ
  have hfin : ∀ k, {θ | θ ≤ K ∧ η / 2 ≤ |G (s.2.2 k) θ|}.Finite := fun k => finite_big _ _ (half_pos hη)
  obtain ⟨κ, ⟨hκ1, hκ2⟩, hκ3⟩ : ∃ κ ∈ Ioo (η / 2) η, κ ∉ ⋃ k ∈ ss.toFinset, (fun θ => |G (s.2.2 k) θ|) '' {θ | θ ≤ K ∧ η / 2 ≤ |G (s.2.2 k) θ|} := by
    have hf : (⋃ k ∈ ss.toFinset, (fun θ => |G (s.2.2 k) θ|) '' {θ | θ ≤ K ∧ η / 2 ≤ |G (s.2.2 k) θ|}).Finite :=
      Set.Finite.biUnion (Finset.finite_toSet _) fun k _ => (hfin k).image _
    obtain ⟨κ, h1, h2⟩ := (Ioo_infinite (half_lt_self hη)).exists_notMem_finite hf
    exact ⟨κ, h1, h2⟩
  have hκ0 : 0 < κ := (half_pos hη).trans hκ1
  let J : ℕ → Finset ℝ≥0 := fun k => (hfin k).toFinset.filter fun θ => κ < |G (s.2.2 k) θ|
  have hJ : ∀ k θ, θ ∈ J k ↔ θ ≤ K ∧ κ < |G (s.2.2 k) θ| := fun k θ => by
    simp only [J, Finset.mem_filter, Set.Finite.mem_toFinset, mem_ofPred_eq]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, by linarith [h.2]⟩, h.2⟩⟩
  -- the gaps
  obtain ⟨δ1, d1, e1⟩ := P1159.finset_gap (ss.toFinset.sigma fun k => (hfin k).toFinset) fun q => |G (s.2.2 q.1) q.2| - κ
  let S := ss.toFinset.sigma J
  obtain ⟨δ2, d2, e2⟩ := P1159.finset_gap (S ×ˢ S) fun q => |G (s.2.2 q.1.1) q.1.2| - |G (s.2.2 q.2.1) q.2.2|
  have hlen : r < (jumpList s.2.2 ss J).length := by
    have h1 : A ⊆ J k0 := fun θ hθ => (hJ k0 θ).2 ⟨hK.2 θ hθ, hκ2.trans_le (hηA θ hθ (hA hθ))⟩
    have h2 := Finset.card_le_card h1
    have h3 : (J k0).card ≤ (jumpList s.2.2 ss J).length := by
      have : ((J k0).image fun θ => (k0, θ)).card = (J k0).card := Finset.card_image_of_injective _ fun a b h => (Prod.mk.inj h).2
      rw [← this]
      refine (Finset.card_le_card (t := (jumpList s.2.2 ss J).toFinset) fun q hq => ?_).trans (List.toFinset_card_le _)
      obtain ⟨θ, h4, rfl⟩ := Finset.mem_image.1 hq
      exact List.mem_toFinset.2 (mem_jumpList.2 ⟨hk0, h4⟩)
    omega
  refine ⟨K, κ, min (min δ1 δ2) (κ - η / 2), J, _, _, hK.1, hκ0, lt_min (lt_min d1 d2) (sub_pos.2 hκ1), hJ, fun k hk θ hθ => ?_,
    fun k hk θ hθ k' hk' θ' hθ' hne => ?_, List.getElem?_eq_getElem hlen⟩
  · by_cases hb : η / 2 ≤ |G (s.2.2 k) θ|
    · have hm : (⟨k, θ⟩ : Σ _ : ℕ, ℝ≥0) ∈ ss.toFinset.sigma fun k => (hfin k).toFinset :=
        Finset.mem_sigma.2 ⟨List.mem_toFinset.2 hk, (hfin k).mem_toFinset.2 ⟨hθ, hb⟩⟩
      refine ((min_le_left _ _).trans (min_le_left _ _)).trans (e1 _ hm fun h => hκ3 ?_)
      exact mem_iUnion₂.2 ⟨k, List.mem_toFinset.2 hk, θ, ⟨hθ, hb⟩, sub_eq_zero.1 h⟩
    · refine (min_le_right _ _).trans ?_
      rw [abs_of_neg (by linarith)]; linarith
  · have hm : ((⟨k, θ⟩, ⟨k', θ'⟩) : (Σ _ : ℕ, ℝ≥0) × (Σ _ : ℕ, ℝ≥0)) ∈ S ×ˢ S :=
      Finset.mem_product.2 ⟨Finset.mem_sigma.2 ⟨List.mem_toFinset.2 hk, hθ⟩, Finset.mem_sigma.2 ⟨List.mem_toFinset.2 hk', hθ'⟩⟩
    refine ((min_le_left _ _).trans (min_le_right _ _)).trans (e2 _ hm fun h => hne ?_)
    have h0 : G (s.2.2 k) θ ≠ 0 := abs_pos.1 (hκ0.trans ((hJ k θ).1 hθ).2)
    obtain ⟨rfl, rfl⟩ := hs.apart k k' θ θ' (hss k hk) (hss k' hk') h0 (sub_eq_zero.1 h)
    rfl

end CriticalFK.P2124
