import CriticalFK.P1987Main
import CriticalFK.P1753Close
import CriticalFK.P1753Atom
import CriticalFK.P1302RefUp

/-! P1987: a raw key of positive reference mass is sound (`KeySound`): every factor of its mass is positive. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal BigOperators
namespace CriticalFK.P1987
open I01 P1402 P1893

theorem stage_raw {s t : ℕ} {P : ℝ} (hP : 1 < P) (x : ReferenceRaw s t) (hx : P966.stageLaw s t P {x} ≠ 0) :
    S13.rawReferenceMass stepDecorationMass P x ≠ 0 := by
  have hT := P163.clock_pos hP
  have hP0 : 0 < P := by linarith
  have h0 : S13.atomicLaw (S13.rawReferenceMass stepDecorationMass P (sweeps := s) (chunks := t)) univ ≠ 0 := by
    rw [P309.atomicLaw_univ, P966.stage_total]
    exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun _ _ => P966.total_pos hT)
      (Finset.prod_ne_zero_iff.2 fun _ _ => P966.total_pos hP0)
  have h1 := (P562.rawReferenceMass_total_lt_top P1298.raw_law s t P hP).ne
  rw [P966.stageLaw, P883.normalized_atom _ _ h0 h1] at hx
  exact fun h => hx (by rw [h, ENNReal.zero_div])

/-- The stages of a block atom of positive mass. -/
theorem block_stages {c : FiniteChartCode} {P : ℝ} (hP : 1 < P) (b : Fin c.blocks) (a : BlockAtom c b)
    (ha : referenceBlockLaw c b P {a} ≠ 0) : S13.rawReferenceMass stepDecorationMass P a.1.1 ≠ 0 ∧
      S13.terminalLaw (localReferenceRecipe (compiledProgram c) b (compiledLayout c b)) a.1.2 {a.2} ≠ 0 := by
  obtain ⟨⟨x, o⟩, D⟩ := a
  let R := localReferenceRecipe (compiledProgram c) b (compiledLayout c b)
  have e : referenceBlockLaw c b P {((x, o), D)} = S13.terminalLaw R o {D} *
      (S13.fiberLaw (P883.fibre c b x) P 1 0 {o} *
        (headBias (compiledLayout c b) x * P966.stageLaw _ _ P {x})) := by
    rw [← P884.bias_atom _ hP]
    exact P562.referenceExperiment_atom R P x o D
  rw [e] at ha
  obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 ha
  obtain ⟨-, h5⟩ := mul_ne_zero_iff.1 h2
  exact ⟨stage_raw hP x (mul_ne_zero_iff.1 h5).2, h1⟩

/-- If every degree is prescribed, an atom of the terminal stage has these degrees. -/
theorem terminal_degree {n : ℕ} (q : Fin n → Option ℕ) (d : Fin n → S13.TaggedDisk) (hq : ∀ i, ∃ p, q i = some p)
    (h : S13.normalizeOr (fun _ => ⟨0, S03.pointDisk⟩) (S13.atomicLaw fun ds : Fin n → S13.TaggedDisk =>
      ∏ i, S13.terminalAtomMass (q i) (ds i)) {d} ≠ 0) (i : Fin n) : q i = some (d i).1 := by
  choose p hp using hq
  obtain rfl : q = fun i => some (p i) := funext hp
  have h1 := P562.terminal_product_total p
  rw [P883.normalized_atom _ _ (by rw [h1]; exact one_ne_zero) (by rw [h1]; exact ENNReal.one_ne_top), h1, div_one] at h
  have h2 := Finset.prod_ne_zero_iff.1 h i (Finset.mem_univ i)
  by_contra hn
  exact h2 (ite_eq_right hn)

variable {c : FiniteChartCode} {P : ℝ} {k : RawChartKey c}

theorem word_sum {n : ℕ} (f : Fin n → S08.RawMove) :
    ((∑ q, if (f q).1 = .left then (f q).2 else 0, ∑ q, if (f q).1 = .right then (f q).2 else 0) : ℤ × ℤ) =
      ∑ q, match (f q).1 with | .left => ((f q).2, 0) | .right => (0, (f q).2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, ← ih fun q => f q.succ]
    cases (f 0).1 <;> simp

theorem mem_terminal {b : Fin c.blocks} {t : ℕ} (h : t ∈ (compiledLayout c b).terminals) : SlotRowQuery.terminal t ∈ c.rows[b] := by
  obtain ⟨q, hq, hq'⟩ := List.mem_filterMap.1 (List.mem_dedup.1 h)
  split at hq'
  · rwa [← Option.some.inj hq']
  · simp at hq'

theorem kind_terminal {q : SlotRowQuery} {t : ℕ} (h : q.kind = .terminalSize t) : q = .terminal t := by
  cases q <;> simp only [SlotRowQuery.kind, reduceCtorEq, S12.LocalRowKind.terminalSize.injEq] at h
  rw [h]

theorem keySound_of : KeySound := by
  intro c hc P hP k hk
  have hP0 : 0 < P := by linarith
  have hn := P1753.at_atom (P1753.key_nuisance c hc hP) hk
  obtain ⟨h1, h2⟩ := P1753.at_atom (P1298.key_ae c hc (P1298.blocks_supported c hc) P hP) hk
  have hb : ∀ b, referenceBlockLaw c b P {k.1 b} ≠ 0 := fun b => by
    rw [P562.completedReference_atom] at hk
    exact Finset.prod_ne_zero_iff.1 (mul_ne_zero_iff.1 hk).2 b (Finset.mem_univ b)
  have hst := fun b => block_stages hP b _ (hb b)
  have hr := fun b => mul_ne_zero_iff.1 (hst b).1
  have rows : ∀ b, (compiledProgram c).eval k.2.2.1 (keyDiscrepancy c k) b = (k.1 b).1.2 := h2
  have chunk : ∀ j, c.chunkRetained j → k.2.1 j = 0 := fun j hj => by
    have h2 := Finset.prod_ne_zero_iff.1 (left_ne_zero_of_mul (left_ne_zero_of_mul hn)) j (Finset.mem_univ j)
    rw [ite_eq_left hj] at h2
    by_contra hne
    exact h2 (ite_eq_right hne)
  have meets := fun b => P1302.meets_of_fiber hc b (k.1 b).1.1 k.2.2.1 (keyDiscrepancy c k) (by rw [rows b]; exact h1 b)
  have word : ∀ (b : Fin c.blocks) (i : Fin (compiledLayout c b).sweeps.length), keyWord c k (compiledLayout c b).sweeps[i] =
      List.ofFn fun q => ((k.1 b).1.1.1.2 i q).1 := fun b i => P1298.keyWord_retained c hc k b i i.isLt
  have run : ∀ (b : Fin c.blocks) (i : Fin (compiledLayout c b).chunks.length), S13.positiveCountMass P ((k.1 b).1.1.2.1 i) ≠ 0 ∧
      ((k.1 b).1.1.2.2 i).length = (k.1 b).1.1.2.1 i := fun b i => by
    have h := mul_ne_zero_iff.1 (Finset.prod_ne_zero_iff.1 (hr b).2 i (Finset.mem_univ i))
    refine ⟨h.1, ?_⟩
    by_contra hne
    exact h.2 (ite_eq_right hne)
  refine ⟨fun i hi => ?_, word, fun b i q => ?_, fun b i => ⟨((meets b).2 i).symm, ?_⟩, fun b i => ⟨(run b i).2, ?_⟩, rows, fun b hz i j hj => ?_, chunk, fun i hi => ?_⟩
  · by_cases hs : c.sweepRetained i
    · obtain ⟨b, hib⟩ := hs
      obtain ⟨s, hs, rfl⟩ := List.getElem_of_mem hib
      have h3 := (meets b).1 ⟨s, hs⟩
      rw [show keyWord c k (compiledLayout c b).sweeps[s] = _ from word b ⟨s, hs⟩]
      refine Eq.trans ?_ h3
      simp only [wordEndpoint, rawEndpoint, S12.integerEndpoint, List.map_ofFn, List.sum_ofFn, Function.comp_apply]
      exact word_sum fun q => ((k.1 b).1.1.1.2 ⟨s, hs⟩ q).1
    · rw [P1298.keyWord_free c k i hs, dite_eq_left hi]
      have h3 := Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul hn) ⟨i, hi⟩ (Finset.mem_univ _)
      rw [ite_eq_right hs] at h3
      by_contra hne
      exact h3 (ite_eq_right hne)
  · have h3 := (mul_ne_zero_iff.1 (Finset.prod_ne_zero_iff.1 (hr b).1 i (Finset.mem_univ i))).2
    have h4 := (mul_ne_zero_iff.1 (Finset.prod_ne_zero_iff.1 h3 q (Finset.mem_univ q))).2
    have h5 : S08.forgetStep ((k.1 b).1.1.1.2 i q).2.1 = ((k.1 b).1.1.1.2 i q).1 := by
      by_contra hne
      exact h4 (ite_eq_right hne)
    refine ⟨h5, ?_⟩
    unfold stepDecorationMass at h4
    rw [ite_eq_left h5] at h4
    by_contra hne
    exact (mul_ne_zero_iff.1 h4).2 (ite_eq_right fun h => hne (Option.some.inj h).symm)
  · refine Nat.pos_of_ne_zero fun h => (run b i).1 ?_
    rw [h, P882.count_zero]
  · have hm : (compiledLayout c b).chunks[i] ∈ (compiledLayout c b).chunks := List.getElem_mem i.isLt
    have hnd : (compiledLayout c b).chunks.Nodup := (List.nodup_finRange _).filter _
    have h3 : keyDiscrepancy c k (compiledLayout c b).chunks[i] = rawDiscrepancy (k.1 b).1.1 i := by
      unfold keyDiscrepancy
      rw [chunk _ ⟨b, hm⟩, zero_add, Finset.sum_eq_single b]
      · unfold localDiscrepancy
        rw [Finset.sum_eq_single i]
        · exact ite_eq_left rfl
        · intro i' _ hne
          exact ite_eq_right fun h => hne (List.nodup_iff_injective_getElem.mp hnd h)
        · simp
      · intro b' _ hne
        exact P1298.localDiscrepancy_off c b' (k.1 b') _ fun h => hne (P1117.chunk_owner hc h ((P1117.mem_chunks b _).1 hm))
      · simp
    rw [h3, rawDiscrepancy]; ring
  · have hu : ∀ t (j j' : Fin (c.dim b)), (compiledProgram c).kind b j = .terminalSize t → (compiledProgram c).kind b j' = .terminalSize t → j = j' := by
      intro t j j' h h'
      have g : ∀ j : Fin (c.dim b), (compiledProgram c).kind b j = .terminalSize t → c.rows[b][j] = .terminal t := by
        intro j h
        exact kind_terminal h
      exact List.nodup_iff_injective_getElem.mp (P553.rows_nodup c hc.1 b) ((g j h).trans (g j' h').symm)
    have hd : ∀ (i : Fin (compiledLayout c b).terminals.length) (j : Fin (c.dim b)), c.rows[b][j] = .terminal (compiledLayout c b).terminals[i] →
        terminalDegree (compiledProgram c).compile b (k.1 b).1.2 (compiledLayout c b).terminals[i] = some ((k.1 b).1.2 j).toNat := by
      intro i j hj
      have hj' : (compiledProgram c).kind b j = .terminalSize (compiledLayout c b).terminals[i] := by
        change c.rows[b][j].kind = _; rw [hj]; rfl
      have hex : ∃! j, (compiledProgram c).compile.rowKind b j = .terminalSize (compiledLayout c b).terminals[i] := ⟨j, hj', fun j' h => hu _ _ _ h hj'⟩
      unfold terminalDegree
      rw [dite_eq_left hex, show hex.exists.choose = j from hu _ _ _ hex.exists.choose_spec hj', ite_eq_left (hz _ j hj)]
    have hall : ∀ i : Fin (compiledLayout c b).terminals.length, ∃ p, terminalDegree (compiledProgram c).compile b (k.1 b).1.2 (compiledLayout c b).terminals[i] = some p := by
      intro i
      obtain ⟨j, hj, hq⟩ := List.getElem_of_mem (mem_terminal (c := c) (List.getElem_mem i.isLt))
      exact ⟨_, hd i ⟨j, hj⟩ hq⟩
    have h3 := terminal_degree _ (k.1 b).2 hall (hst b).2 i
    rw [hd i j hj, Option.some.injEq] at h3
    rw [← h3, Int.toNat_of_nonneg (hz _ j hj)]
  · have h3 := Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul hn) i (Finset.mem_univ i)
    rw [ite_eq_left hi] at h3
    by_contra hne
    exact h3 (ite_eq_right hne)

end CriticalFK.P1987
