import CriticalFK.P1693Lists

/-! P1693: mode and tree of an entry which stands at a fixed address, from the limit tree. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1693
open I01 S08 P1153 P1159 P1163 P560

/-- The mode of a node: fresh exactly if its source is positive. -/
def modeFresh (v : Unit ⊕ S12.PrimaryNode) : EntryMode := Sum.elim (fun _ => freshMode) (fun v => (true, (v.2.1, v.2.2.1), freshMode.2.2)) v
def modeOld (v : Unit ⊕ S12.PrimaryNode) : EntryMode :=
  Sum.elim (fun _ => freshMode) (fun v => (false, (v.2.1, v.2.2.1), v.2.2.2.2.2.2.2.1, v.2.2.2.2.2.2.2.2)) v
def modeAt (v : Unit ⊕ S12.PrimaryNode) : EntryMode := if sourceOf v = 0 then modeOld v else modeFresh v

theorem modeFresh_continuous : Continuous modeFresh := by
  refine Continuous.sumElim continuous_const ?_
  fun_prop

theorem modeOld_continuous : Continuous modeOld := by
  refine Continuous.sumElim continuous_const ?_
  fun_prop

theorem source_continuous : Continuous sourceOf := by
  refine Continuous.sumElim continuous_const ?_
  fun_prop

variable {c : FiniteChartCode} {P : ℕ → ℝ} {x : ℕ → PalmSample} {m : ℕ → MosaicMarks} {t : S12.PrimaryInput} {C : ChartCut c}

/-- **An entry at a fixed address.** -/
theorem entry_at (h : Run c P x m t C) {b : Option (Fin c.blocks)} {i : ℕ} {l : S12.Address}
    (h1 : ∀ᶠ j in atTop, cutEntry c (x j) (P j) (m j) b i = finiteCaller (x j) l)
    (h2 : ∀ᶠ j in atTop, cutSign c (x j) (P j) (m j) b i = none) :
    C.2.1 b i = modeAt (t l) ∧ C.2.2 b i = subtree l t := by
  obtain ⟨H, g, hF⟩ := h.base
  have hF := hF l
  have c1 : Tendsto (fun j => (finiteChartCut c (x j) (P j) (m j)).2.1 b i) atTop (𝓝 (C.2.1 b i)) :=
    tendsto_pi_nhds.1 (tendsto_pi_nhds.1 h.cut.snd_nhds.fst_nhds b) i
  have c2 : Tendsto (fun j => (finiteChartCut c (x j) (P j) (m j)).2.2 b i) atTop (𝓝 (C.2.2 b i)) :=
    tendsto_pi_nhds.1 (tendsto_pi_nhds.1 h.cut.snd_nhds.snd_nhds b) i
  constructor
  · obtain ⟨δ, hδ, hgap⟩ := h.seeds l
    have hs := (source_continuous.tendsto _).comp (h.seq.node l)
    have hm : ∀ {f : Unit ⊕ S12.PrimaryNode → EntryMode}, Continuous f →
        (∀ᶠ j in atTop, (finiteChartCut c (x j) (P j) (m j)).2.1 b i = f (finitePrimary (x j) (P j) (pairAreaUnit (P j)) l)) →
        C.2.1 b i = f (t l) := fun hf h3 =>
      tendsto_nhds_unique (c1.congr' h3) ((hf.tendsto _).comp (h.seq.node l))
    have hmode : ∀ j d, finiteCaller (x j) l = some d → cutEntry c (x j) (P j) (m j) b i = finiteCaller (x j) l →
        cutSign c (x j) (P j) (m j) b i = none → (finiteChartCut c (x j) (P j) (m j)).2.1 b i = callerMode (x j).2.1 d := by
      intro j d q1 q2 q3
      simp only [finiteChartCut, q2, q3, q1, Option.map_some, Option.getD_some, signedMode, Option.getD_none]
    unfold modeAt
    split_ifs with h0
    · refine hm modeOld_continuous ?_
      rw [h0] at hs
      filter_upwards [h1, h2, hF, hgap, hs.eventually_lt_const hδ] with j q1 q2 hd q5 q6
      obtain ⟨d, q3, q4⟩ : ∃ d, finiteCaller (x j) l = some d ∧ 0 < d.disk.filling.1 := hd
      rw [hmode j d q3 q1 q2]
      have hnf : d.fresh ≠ true := by
        intro hf
        have q7 := q5 d q3 hf
        simp only [Function.comp, sourceOf, finitePrimary, q3, Sum.elim_inr, callerNode, hf, true_and, if_pos q4] at q6
        linarith
      simp only [callerMode, if_neg hnf, finitePrimary, q3, modeOld, Sum.elim_inr]
      rfl
    · refine hm modeFresh_continuous ?_
      filter_upwards [h1, h2, hF, hs.eventually_ne h0] with j q1 q2 hd q6
      obtain ⟨d, q3, -⟩ : ∃ d, finiteCaller (x j) l = some d ∧ 0 < d.disk.filling.1 := hd
      rw [hmode j d q3 q1 q2]
      have hfr : d.fresh = true := by
        by_contra hf
        refine q6 ?_
        simp only [Function.comp, sourceOf, finitePrimary, q3, Sum.elim_inr, callerNode, hf, false_and, if_false]
      rw [callerMode_fresh _ _ hfr]
      simp only [finitePrimary, q3, modeFresh, Sum.elim_inr]
      rfl
  · refine tendsto_nhds_unique c2 ?_
    refine (((continuous_subtree l).tendsto _).comp (tendsto_pi_nhds.2 h.seq.node)).congr' ?_
    filter_upwards [h1] with j q1
    simp only [Function.comp, subtree_eq, finiteChartCut, q1]

/-- An index without entry. -/
theorem entry_none (h : Run c P x m t C) {b : Option (Fin c.blocks)} {i : ℕ}
    (h1 : ∀ᶠ j in atTop, cutEntry c (x j) (P j) (m j) b i = none)
    (h2 : ∀ᶠ j in atTop, cutSign c (x j) (P j) (m j) b i = none) :
    C.2.1 b i = freshMode ∧ C.2.2 b i = S12.emptyPrimary := by
  have c1 : Tendsto (fun j => (finiteChartCut c (x j) (P j) (m j)).2.1 b i) atTop (𝓝 (C.2.1 b i)) :=
    tendsto_pi_nhds.1 (tendsto_pi_nhds.1 h.cut.snd_nhds.fst_nhds b) i
  have c2 : Tendsto (fun j => (finiteChartCut c (x j) (P j) (m j)).2.2 b i) atTop (𝓝 (C.2.2 b i)) :=
    tendsto_pi_nhds.1 (tendsto_pi_nhds.1 h.cut.snd_nhds.snd_nhds b) i
  constructor
  · refine tendsto_nhds_unique c1 (tendsto_const_nhds.congr' ?_)
    filter_upwards [h1, h2] with j q1 q2
    simp only [finiteChartCut, q1, q2, Option.map_none, Option.getD_none, signedMode]
  · refine tendsto_nhds_unique c2 (tendsto_const_nhds.congr' ?_)
    filter_upwards [h1] with j q1
    simp only [finiteChartCut, q1, Option.map_none, Option.getD_none]

end CriticalFK.P1693
#print axioms CriticalFK.P1693.entry_at
#print axioms CriticalFK.P1693.entry_none
