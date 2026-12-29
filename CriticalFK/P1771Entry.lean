import CriticalFK.P1771Kids
import CriticalFK.P1771Names
import CriticalFK.P1693
import CriticalFK.P1697Labels

/-! P1771: the entries which stand at a node of the limit tree (entries of sweeps, and terminals at the start of a fresh caller). -/
noncomputable section
open Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1771
open S08 I01 P1153 P1159 P1163 P560 P1696 P1694 P1624 P1294

/-- What is known of almost every limit tree besides `P560.Fine`. -/
structure Known (t : S12.PrimaryInput) : Prop where
  proper : Proper t
  route : ∀ a v, t a = .inr v → P1772.Route (path v) (life v)
  aim : ∀ a n, Present t a n → (∀ i < n, ¬ Present t a i) → ∃ z : ℤ, labelAt t a n * P594.perimOf (t a) -
    (sourceOf (t a) * P594.perimOf (t a) + P560.leftOf (t a)) = z * P594.perimOf (t a)

theorem below_kid (l a : S12.Address) (k : ℕ) : below l (a ++ [k]) = P873.child (below l a) k := by
  unfold below P873.child
  cases l with
  | nil => cases a <;> simp
  | cons i l => simp

/-- Two sides from their sum and the part of the left one. -/
theorem frame_of {u : EuclideanSpace ℝ (Fin 2)} (h0 : 0 < u 0) (h1 : 0 < u 1) {d : ℝ} {z : ℤ} (h : d * (u 0 + u 1) - u 0 = z * (u 0 + u 1)) :
    u = (u 0 + u 1) • frameVec d := by
  have hp : 0 < u 0 + u 1 := add_pos h0 h1
  have hd : Int.fract d = u 0 / (u 0 + u 1) := by
    rw [show d = u 0 / (u 0 + u 1) + z by field_simp; linarith, Int.fract_add_intCast, Int.fract_eq_self]
    exact ⟨by positivity, (div_lt_one hp).2 (by linarith)⟩
  ext i
  fin_cases i
  · change u 0 = (u 0 + u 1) * Int.fract d
    rw [hd]; field_simp
  · change u 1 = (u 0 + u 1) * (1 - Int.fract d)
    rw [hd]; field_simp; ring

section
variable {c : FiniteChartCode} {P : ℕ → ℝ} {x : ℕ → PalmSample} {m : ℕ → MosaicMarks} {t : S12.PrimaryInput} {C : ChartCut c}
  {a l : S12.Address} {v : S12.PrimaryNode}

theorem label_of (hv : t a = .inr v) {j : ℕ} {r : ℝ} (h : v.2.2.2.2.2.2.2.1 j = .inr r) : labelAt t a j = r := by
  simp only [labelAt, hv, Sum.elim_inr, h, id]

theorem of_present (hv : t a = .inr v) {j : ℕ} (h : Present t a j) : v.2.2.2.2.2.2.2.1 j = .inr (labelAt t a j) := by
  cases hl : v.2.2.2.2.2.2.2.1 j with
  | inl u =>
    unfold Present labelAt at h
    simp only [hv, Sum.elim_inr, hl, Sum.elim_inl, lt_irrefl] at h
  | inr r => rw [label_of hv hl]

theorem life_pos (r : Run c P x m t C) (hv : t a = .inr v) : 0 < (life v).toReal := by
  have hN := node_good r hv
  exact ENNReal.toReal_pos hN.life_pos.ne' hN.life_top

/-- **The first label and the two first lengths of a node.** -/
theorem node_first (r : Run c P x m t C) (K : Known t) (hv : t a = .inr v) : ∃ k r, FirstLabel v.2.2.2.2.2.2.2.1 k r ∧
    nodePath (.inr v) 0 = nodePerimeter (.inr v) • frameVec (r - v.2.2.2.1) := by
  obtain ⟨h1, h2, -⟩ := aim_spec r.fine.extra.labels a
  obtain ⟨z, hz⟩ := K.aim a _ h1 h2
  refine ⟨aim t a, labelAt t a (aim t a), ⟨of_present hv h1, r.fine.extra.labels.pos a _ h1, h1, fun i hi s hs h => ?_⟩, ?_⟩
  · refine h2 i hi ?_
    unfold Present
    rw [label_of hv hs]; exact h.2
  · have h3 := fun i => (K.proper.alive a v hv 0 (by rw [ENNReal.coe_zero]; exact (node_good r hv).life_pos) i).1
    have e : P594.perimOf (t a) = path v 0 0 + path v 0 1 := by rw [hv]; rfl
    have e1 : sourceOf (t a) = v.2.2.2.1 := by rw [hv]; rfl
    have e2 : P560.leftOf (t a) = path v 0 0 := by rw [hv]; rfl
    rw [e, e1, e2] at hz
    exact frame_of (h3 0) (h3 1) (z := z) (by linarith)

/-- A node with all its children. -/
theorem node_whole (r : Run c P x m t C) (K : Known t) (hv : t a = .inr v) : ∃ ζ τ σ, v.2.2.2.2.1 = (ζ : ℝ≥0) ∧
    IsRoute 1 univ (fun k => nodePositive (t (P873.child a k))) (fun k => nodePerimeter (t (P873.child a k))) ζ (nodePath (.inr v)) τ σ := by
  obtain ⟨τ, T⟩ := kids_of r hv
  obtain ⟨ζ, τ', σ, h1, h2⟩ := node_route r hv (K.route a v hv) (θ := 0) (Y := path v) (by simpa using life_pos r hv) (fun u => by rw [zero_add]) T
  refine ⟨ζ, τ', σ, ?_, h2⟩
  rw [← h1, NNReal.coe_zero, sub_zero]
  exact (ENNReal.ofReal_toReal (node_good r hv).life_top).symm

theorem rekey_inr {n : ℕ} {q : Unit ⊕ S12.PrimaryNode} {w} (h : rekey n q = .inr w) : ∃ v, q = .inr v ∧ w = (n, v.2) := by
  cases q with
  | inl u => cases h
  | inr v => exact ⟨v, rfl, (Sum.inr.inj h).symm⟩

theorem rekey_positive (n : ℕ) (q : Unit ⊕ S12.PrimaryNode) : nodePositive (rekey n q) = nodePositive q := by cases q <;> rfl
theorem rekey_perimeter (n : ℕ) (q : Unit ⊕ S12.PrimaryNode) : nodePerimeter (rekey n q) = nodePerimeter q := by cases q <;> rfl
theorem rekey_source (n : ℕ) (q : Unit ⊕ S12.PrimaryNode) : nodeSource (rekey n q) = sourceOf q := by cases q <;> rfl

/-- A label on the rim of a node which keeps the list of the node l is on the rim of l. -/
theorem climb (r : Run c P x m t C) (l : S12.Address) {j : ℕ} : ∀ a : S12.Address, (∀ i ≤ a.length, nodeSource (subtree l t (a.take i)) = 0) →
    Present t (below l a) j → Present t l j := by
  intro a
  induction a using List.reverseRecOn with
  | nil => intro _ h; rwa [P1697.below_nil] at h
  | append_singleton a k ih =>
    intro h hj
    refine ih (fun i hi => ?_) ?_
    · have := h i (by simp; omega)
      rwa [List.take_append_of_le_length hi] at this
    · have h1 := h (a ++ [k]).length le_rfl
      rw [List.take_length, subtree, rekey_source, below_kid] at h1
      rw [below_kid] at hj
      obtain ⟨w, hw, -⟩ := r.fine.good.node (P873.child (below l a) k)
      have up := r.fine.extra.labels.up (below l a) k j
      change Inherits t (P873.child (below l a) k) → Present t (P873.child (below l a) k) j → _ at up
      exact up ⟨by rw [hw]; rfl, h1⟩ hj

/-- **An entry which stands at the node l.** -/
theorem subtree_ok (r : Run c P x m t C) (K : Known t) {e : EntryMode} (he : e.1 = false → ∀ j, Present t l j → onRim (e.2.2.1 j) = true) :
    EntryOK e (subtree l t) := by
  refine ⟨fun a w hw => ?_, fun a w hw => ?_, fun h1 a w hw hs j ρ hj h2 h3 => ?_⟩
  · obtain ⟨v, hv, rfl⟩ := rekey_inr hw
    simp only [subtree, rekey_positive, rekey_perimeter, below_kid]
    exact node_whole r K hv
  · obtain ⟨v, hv, rfl⟩ := rekey_inr hw
    obtain ⟨k, q, h1, h2⟩ := node_first r K hv
    exact ⟨k, q, h1, h2⟩
  · obtain ⟨v, hv, rfl⟩ := rekey_inr hw
    refine he h1 j (climb r l a hs ?_)
    unfold Present
    rw [label_of hv hj]; exact h3

theorem mode_ok {e : EntryMode} (he : e = P1693.modeAt (t l)) (h : e.1 = false) (j : ℕ) (hj : Present t l j) : onRim (e.2.2.1 j) = true := by
  subst he
  unfold P1693.modeAt at h ⊢
  rcases hv : t l with u | v
  · unfold Present labelAt at hj; rw [hv] at hj; simp at hj
  · rw [hv] at h
    split_ifs at h ⊢
    · change onRim (v.2.2.2.2.2.2.2.1 j) = true
      have h1 : labelAt t l j < 1 := hj
      rw [of_present (a := l) hv hj]
      simp [onRim, h1]
    · cases h

theorem empty_ok (e : EntryMode) : EntryOK e S12.emptyPrimary :=
  ⟨fun _ _ h => (Sum.inl_ne_inr h).elim, fun _ _ h => (Sum.inl_ne_inr h).elim, fun _ _ _ h => (Sum.inl_ne_inr h).elim⟩

/-- **Entries which are no terminals.** -/
theorem sweep_ok (r : Run c P x m t C) (K : Known t) {b i} (hT : ¬ TermIndex c b i) : EntryOK (C.2.1 b i) (C.2.2 b i) := by
  rcases P1693.index_cases c b i hT with ⟨ss, n, hs⟩ | hs
  swap
  · rw [(P1693.entry_none r (.of_forall fun j => (hs _ _ _ (r.real j)).1) (.of_forall fun j => (hs _ _ _ (r.real j)).2)).2]
    exact empty_ok _
  set ss' := ss.filter fun s => decide (P1693.IsRank c s)
  have hs' : ∀ s ∈ ss', P1693.IsRank c s := fun s hs => by simpa using (List.mem_filter.1 hs).2
  have hsort : ∀ (x : PalmSample) (P : ℝ) (m : MosaicMarks), c.Realized x P m →
      cutEntry c x P m b i = (P1693.sorted c x P m ss')[n]?.join ∧ cutSign c x P m b i = none := fun x P m hR => by
    have h1 := hs x P m hR
    rw [P1693.flatMap_ranks] at h1
    exact h1
  by_cases hne : ss' = []
  · rw [(P1693.entry_none r (.of_forall fun j => by
      rw [(hsort _ _ _ (r.real j)).1, hne, P1693.sorted, List.flatMap_nil, List.mergeSort_nil]; rfl) (.of_forall fun j => (hsort _ _ _ (r.real j)).2)).2]
    exact empty_ok _
  · obtain ⟨κ, l, hκ, hl⟩ := P1693.ranks_long r hs' hne n
    obtain ⟨h1, h2⟩ := P1693.entry_at r ((P1693.rank_ev r hs' hκ hl).mono fun j hj => by rw [(hsort _ _ _ (r.real j)).1, hj]; rfl)
      (.of_forall fun j => (hsort _ _ _ (r.real j)).2)
    rw [h2]
    exact subtree_ok r K (mode_ok h1)

end
end CriticalFK.P1771
