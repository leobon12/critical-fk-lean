import CriticalFK.P2196Entry
import CriticalFK.P2024Plan
import CriticalFK.P1771

/-! P2196: `P2024.Gap5`, labels tell the order of two children. The labels of an entry are numbered inside of the entry (`normalTree`); a node and a child which goes
on with its list are renumbered in the same way (`facts_normal`). Assembly as in `P1771.Gap3_of`. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2196
open S08 I01 P1153 P1159 P1624 P1294 P1786 P1771 P2024

theorem relabel_some {s : ℕ → Option ℕ} {f : ℕ → Unit ⊕ ℝ} {j : ℕ} {r : ℝ} (h : relabel s f j = .inr r) : ∃ i, s j = some i ∧ f i = .inr r := by
  unfold relabel at h
  cases hs : s j with
  | none => rw [hs] at h; cases h
  | some i => rw [hs] at h; exact ⟨i, rfl, h⟩

theorem relabel_of {s : ℕ → Option ℕ} (f : ℕ → Unit ⊕ ℝ) {i j : ℕ} (h : s j = some i) : relabel s f j = f i := by
  unfold relabel; rw [h]; rfl

/-- The condition of `normalTree` at a node and at a child of source 0. -/
theorem zeros_child {T : S12.PrimaryInput} {a : S12.Address} {k : ℕ} (h : nodeSource (T (a ++ [k])) = 0) :
    (∀ i ≤ (a ++ [k]).length, nodeSource (T ((a ++ [k]).take i)) = 0) ↔ ∀ i ≤ a.length, nodeSource (T (a.take i)) = 0 := by
  constructor
  · intro H i hi
    have := H i (by simp; omega)
    rwa [List.take_append_of_le_length hi] at this
  · intro H i hi
    rcases Nat.lt_or_ge a.length i with h1 | h1
    · have : i = (a ++ [k]).length := by simp at hi ⊢; omega
      rw [this, List.take_length]; exact h
    · rw [List.take_append_of_le_length h1]; exact H i h1

/-- **The numbered tree.** -/
theorem facts_normal {e : EntryMode} {T : S12.PrimaryInput} (hE : EntryOK e T) (hF : ∀ a w, T a = .inr w → Facts T a w) {a : S12.Address} {w'}
    (hw' : normalTree e T a = .inr w') : Facts (normalTree e T) a w' := by
  cases hT : T a with
  | inl u => unfold normalTree at hw'; rw [hT] at hw'; cases hw'
  | inr w =>
    have F := hF a w hT
    unfold normalTree at hw'
    rw [hT] at hw'
    dsimp only at hw'
    split_ifs at hw' with hc
    · obtain rfl := Sum.inr.inj hw'
      set σ := transmitted e.2.2.1 with hσ
      have hlab : labels (relabelNode σ w) = relabel σ (labels w) := rfl
      have down : ∀ {k j}, Kept (normalTree e T (a ++ [k])) j → ∃ i, σ j = some i ∧ Kept (T (a ++ [k])) i := fun {k j} h => by
        obtain ⟨u', ρ, h1, h2, h3, h4⟩ := h
        cases hu : T (a ++ [k]) with
        | inl y => unfold normalTree at h1; rw [hu] at h1; cases h1
        | inr u =>
          unfold normalTree at h1
          rw [hu] at h1
          dsimp only at h1
          split_ifs at h1 with hd
          · obtain rfl := Sum.inr.inj h1
            obtain ⟨i, i1, i2⟩ := relabel_some h3
            exact ⟨i, i1, u, ρ, rfl, h2, i2, h4⟩
          · obtain rfl := Sum.inr.inj h1
            exact absurd ⟨hc.1, (zeros_child (by rw [hu]; exact h2)).2 hc.2⟩ hd
      have up : ∀ {k i}, Kept (T (a ++ [k])) i → ∃ j, σ j = some i ∧ Kept (normalTree e T (a ++ [k])) j := fun {k i} h => by
        obtain ⟨u, ρ, h1, h2, h3, h4, h5⟩ := h
        have hz := (zeros_child (T := T) (a := a) (k := k) (by rw [h1]; exact h2)).2 hc.2
        have hr := hE.keep hc.1 _ u h1 hz i ρ h3 h4 h5
        have hj := (P599.transmitted_eq_some e.2.2.1 _ i).2 ⟨hr, rfl⟩
        refine ⟨_, hj, relabelNode σ u, ρ, ?_, h2, (relabel_of (labels u) hj).trans h3, h4, h5⟩
        unfold normalTree
        rw [h1]
        dsimp only
        rw [ite_eq_left ⟨hc.1, hz⟩]
      refine ⟨F.total, ?_, F.alive, fun k j ρ u h1 h2 h3 h4 h5 => ?_, fun ε hε => ?_⟩
      · obtain ⟨j, ρ, h2, h3⟩ := F.first
        have hs : ∃ j', σ j' = some j := ⟨_, (P599.transmitted_eq_some e.2.2.1 _ j).2 ⟨hE.keep hc.1 a w hT hc.2 j ρ h2.1 h2.2.1 h2.2.2.1, rfl⟩⟩
        have hcov : P1786.Covers σ (labels w) := fun j ρ hj h0 h1 =>
          ⟨_, (P599.transmitted_eq_some e.2.2.1 _ j).2 ⟨hE.keep hc.1 a w hT hc.2 j ρ hj h0 h1, rfl⟩⟩
        obtain ⟨j', hj'⟩ := hs
        exact ⟨j', ρ, (firstLabel_relabel (transmitted_increasing _) hcov).2 ⟨j, hj', h2⟩, h3⟩
      · obtain ⟨i, i1, i2⟩ := down h1
        rw [normal_perimeter] at h4
        rw [hlab, relabel_of _ i1] at h2
        exact F.cut k i ρ u i2 h2 h3 h4 h5
      · obtain ⟨k, i, ρ, h1, h2, h3, h4⟩ := F.many ε hε
        obtain ⟨j, j1, j2⟩ := up h1
        exact ⟨k, j, ρ, j2, by rw [hlab, relabel_of _ j1]; exact h2, h3, h4⟩
    · obtain rfl := Sum.inr.inj hw'
      have same : ∀ {k j}, Kept (normalTree e T (a ++ [k])) j ↔ Kept (T (a ++ [k])) j := fun {k j} => by
        cases hu : T (a ++ [k]) with
        | inl y => unfold normalTree; rw [hu]
        | inr u =>
          unfold normalTree
          rw [hu]
          dsimp only
          split_ifs with hd
          · constructor
            · rintro ⟨u', ρ, h1, h2, -⟩
              obtain rfl := Sum.inr.inj h1
              exact absurd ⟨hd.1, (zeros_child (by rw [hu]; exact h2)).1 hd.2⟩ hc
            · rintro ⟨u', ρ, h1, h2, -⟩
              obtain rfl := Sum.inr.inj h1
              exact absurd ⟨hd.1, (zeros_child (by rw [hu]; exact h2)).1 hd.2⟩ hc
          · exact Iff.rfl
      refine ⟨F.total, F.first, F.alive, fun k j ρ u h1 h2 h3 h4 h5 => ?_, fun ε hε => ?_⟩
      · rw [normal_perimeter] at h4
        exact F.cut k j ρ u (same.1 h1) h2 h3 h4 h5
      · obtain ⟨k, j, ρ, h1, h2⟩ := F.many ε hε
        exact ⟨k, j, ρ, same.2 h1, h2⟩

/-- **`P2024.Gap5`: labels tell the order.** -/
theorem Gap5_of (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) : CriticalFK.P2024.Gap5 := by
  intro κ Ω _ x T F L hb c hc _
  have hp := P599.marked_of_surface κ x hb.1
  have X := (P1468.kind_ae h1 h3 hp).1
  have := X.prob
  have := P599.Cut.markLaw_sfinite
  obtain ⟨B, -, hg, hB⟩ := P1469.good_set h1 h3 hp
  refine (ae_allCharts x.primary c _).2 fun bound => ?_
  have hS : MeasurableSet (stableChartEvent x.primary c bound) := measurableSet_setOfPred.2
    (P1819.ev_measurable fun j => measurableSet_setOfPred.1 (P1115.event_measurable x.primary c bound j (X.finite j)))
  have hR : ∀ᵐ z ∂limitChartMeasure x.primary c bound, (Known (x.primary.limit z.1).tree ∧ ∀ a, Level (seen ((x.primary.limit z.1).tree a))) ∧
      (P560.LabelFine (x.primary.limit z.1).tree → Sharp (x.primary.limit z.1).tree) :=
    ae_restrict_of_ae (Measure.quasiMeasurePreserving_fst.ae ((known_ae h1 h3 hp).and (sharp_ae h1 h3 hp)))
  filter_upwards [P1469.whole_ae h1 h3 hp hc hg hB bound, (ae_allCharts x.primary c _).1 (P1772.cut_limit h1 h3 hb hc) bound, hR, ae_restrict_mem hS]
    with z a1 a2 ⟨a3, a4⟩ hz b i a w C ζ τ σ hw hr
  obtain ⟨w', hw'⟩ := a1 hz
  obtain ⟨N, -, r⟩ := P1772.late_run (hw'.strong hg X.scale) a2
  have hE := entry_ok r a3.1 a3.2 (some b) i
  have hF := facts_normal hE (fun a w h => facts_entry r a3.1 (a4 r.fine.extra.labels) a3.2 (some b) i h) hw
  have hr' : IsRoute C univ (fun k => nodePositive (trees L c b z i (a ++ [k]))) (fun k => nodePerimeter (trees L c b z i (a ++ [k]))) ζ (path w) τ σ := by
    rw [hw] at hr; exact hr
  have := order_of (T := trees L c b z i) hF hr'
  rw [hw]
  exact this

end CriticalFK.P2196
#check (CriticalFK.P2196.Gap5_of : CriticalFK.S48.TreeExists → CriticalFK.S48.FanTheorem → CriticalFK.P2024.Gap5)
#print axioms CriticalFK.P2196.Gap5_of
