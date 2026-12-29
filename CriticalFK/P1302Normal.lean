import CriticalFK.P1302NormSum
import CriticalFK.P1302Main

/-! P1302: the normalizer of the nuisance stage in scalar form, and the two parts of it. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P1302
open I01

variable {c : FiniteChartCode}

/-- Total mass of the words of one nuisance sweep. -/
def sweepTotal (c : FiniteChartCode) (P : ℝ) (Y : F07.IntVec c.firsts)
    (i : Fin c.key.schema.sweeps) : ℝ≥0∞ :=
  if c.sweepRetained i.val then 1 else greenMass P (sweepEnd c Y i)

theorem word_total (c : FiniteChartCode) (P : ℝ) (Y : F07.IntVec c.firsts)
    (i : Fin c.key.schema.sweeps) :
    ∑' w, P1297.sweepWordMass c P Y i w = sweepTotal c P Y i := by
  have h : ∀ w, P1297.sweepWordMass c P Y i w =
      ∑' n, if w.length = n then P1297.sweepWordMass c P Y i w else 0 := fun w => by
    rw [tsum_eq_single w.length fun n hn => ite_eq_right (Ne.symm hn), ite_eq_left rfl]
  rw [tsum_congr h, ENNReal.tsum_comm]
  simp_rw [P1297.sweepWordMass_length_sum raw_law]
  unfold P1297.sweepScalarMass sweepTotal
  split_ifs
  · rw [tsum_ite_eq]
  · rfl

theorem total_eq (c : FiniteChartCode) (P : ℝ) (a : BlockAtoms c) :
    nuisanceTotal c P a = ∑' e, ∑' Y, chunkWeight c P e *
      (S13.fiberMass (completionFiber c a e) P 1 0 Y * ∏ i, sweepTotal c P Y i) := by
  rw [nuisanceTotal, P309.atomicLaw_univ, ENNReal.tsum_prod']
  refine tsum_congr fun e => ?_
  rw [ENNReal.tsum_prod']
  refine tsum_congr fun Y => ?_
  have h : ∀ w, nuisanceMass c P a (e,Y,w) = chunkWeight c P e *
      S13.fiberMass (completionFiber c a e) P 1 0 Y * ∏ i, P1297.sweepWordMass c P Y i (w i) :=
    fun w => rfl
  simp_rw [h]
  rw [ENNReal.tsum_mul_left, P309.tsum_fin_prod]
  simp_rw [word_total]
  rw [mul_assoc]

/-- A product over the retained sweeps of all blocks. -/
theorem retained_prod (hc : c.Separable) {x : PalmSample} {P₀ : ℝ} {m : MosaicMarks}
    (hx : c.Realized x P₀ m) (f : ℕ → ℝ≥0∞) :
    ∏ b, ∏ i : Fin (compiledLayout c b).sweeps.length, f (compiledLayout c b).sweeps[i] =
      ∏ i : Fin c.key.schema.sweeps, if c.sweepRetained i.val then f i else 1 := by
  have h1 : ∀ b, ∏ i : Fin (compiledLayout c b).sweeps.length, f (compiledLayout c b).sweeps[i] =
      ∏ i ∈ Finset.univ.filter fun i : Fin c.key.schema.sweeps =>
        i.val ∈ (compiledLayout c b).sweeps, f i := by
    intro b
    have hn : (compiledLayout c b).sweeps.Nodup := List.nodup_dedup _
    refine (Fin.prod_univ_fun_getElem (compiledLayout c b).sweeps f).trans ?_
    rw [← List.prod_toFinset f hn]
    symm
    refine Finset.prod_bij (fun i _ => i.val) (fun i hi => ?_) (fun i _ j _ h => Fin.ext h)
      (fun i hi => ?_) fun i _ => rfl
    · simpa using hi
    · have hi := List.mem_toFinset.mp hi
      exact ⟨⟨i, P1116.layout_sweep_lt hx b hi⟩, by simpa using hi, rfl⟩
  have h2 : (Finset.univ.filter fun i : Fin c.key.schema.sweeps => c.sweepRetained i.val) =
      Finset.univ.biUnion fun b => Finset.univ.filter
        fun i : Fin c.key.schema.sweeps => i.val ∈ (compiledLayout c b).sweeps := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and]
    exact Iff.rfl
  rw [Finset.prod_congr rfl fun b _ => h1 b, ← Finset.prod_filter, h2, Finset.prod_biUnion]
  intro b _ b' _ hb
  refine Finset.disjoint_left.mpr fun i hi hi' => hb ?_
  exact P1118.sweep_owner hc (mem_layout (by simpa using hi)) (mem_layout (by simpa using hi'))

/-- Bounded part and short part of one sweep. -/
def longPart (c : FiniteChartCode) (D : ℝ≥0∞) (i : Fin c.key.schema.sweeps) : ℝ≥0∞ :=
  if c.sweepRetained i.val then 1 else D
def shortPart (c : FiniteChartCode) (η P : ℝ) (Y : F07.IntVec c.firsts)
    (i : Fin c.key.schema.sweeps) : ℝ≥0∞ :=
  if c.sweepRetained i.val then 0 else shortMass η P (sweepEnd c Y i)

/-- The bounded part of the normalizer. -/
theorem long_total (hc : c.Separable) {P : ℝ} (hP : 1 ≤ P) (D : ℝ≥0∞) (a : BlockAtoms c) :
    ∑' e, ∑' Y, chunkWeight c P e *
      (S13.fiberMass (completionFiber c a e) P 1 0 Y * ∏ i, longPart c D i) ≤
      ENNReal.ofReal (8 * Real.sqrt P) ^ freeChunks c *
        (ENNReal.ofReal (8 * P) ^ (c.firsts - ∑ b, blockRank c b) * D ^ freeSweeps c) := by
  have h1 : ∏ i, longPart c D i = D ^ freeSweeps c := by
    unfold longPart
    rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const, freeSweeps]
  simp_rw [h1, ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
  calc _ ≤ ∑' e, chunkWeight c P e *
        (ENNReal.ofReal (8 * P) ^ (c.firsts - ∑ b, blockRank c b) * D ^ freeSweeps c) :=
        ENNReal.tsum_le_tsum fun e => by gcongr; exact fibre_total hc hP a e
    _ ≤ _ := by rw [ENNReal.tsum_mul_right]; gcongr; exact chunk_total c hP

/-- The short part, one distinguished sweep. -/
def shortTotal (c : FiniteChartCode) (η P : ℝ) (a : BlockAtoms c) : ℝ≥0∞ :=
  ∑ i, ∑' e, ∑' Y, chunkWeight c P e * (S13.fiberMass (completionFiber c a e) P 1 0 Y *
    (shortPart c η P Y i * ∏ j ∈ Finset.univ.erase i, sweepTotal c P Y j))

theorem sum_out {ι A B : Type} (s : Finset ι) (w : A → ℝ≥0∞) (g : A → B → ℝ≥0∞)
    (f : ι → B → ℝ≥0∞) : ∑ i ∈ s, ∑' e, ∑' Y, w e * (g e Y * f i Y) =
      ∑' e, ∑' Y, w e * (g e Y * ∑ i ∈ s, f i Y) := by
  rw [← Summable.tsum_finsetSum fun i _ => ENNReal.summable]
  refine tsum_congr fun e => ?_
  rw [← Summable.tsum_finsetSum fun i _ => ENNReal.summable]
  exact tsum_congr fun Y => by rw [Finset.mul_sum, Finset.mul_sum]

theorem total_split {η P B : ℝ} (hP : 1 < P)
    (hB : ∀ n ≥ S12.stepCount P η, ∀ z, S12.endpointLaw n {z} ≤ ENNReal.ofReal (B / P ^ 2))
    (a : BlockAtoms c) :
    nuisanceTotal c P a ≤ (∑' e, ∑' Y, chunkWeight c P e *
      (S13.fiberMass (completionFiber c a e) P 1 0 Y * ∏ i, longPart c
        (ENNReal.ofReal (10 * F05.peelingTime P) * ENNReal.ofReal (B / P ^ 2)) i)) +
      shortTotal c η P a := by
  set D := ENNReal.ofReal (10 * F05.peelingTime P) * ENNReal.ofReal (B / P ^ 2)
  have h : ∀ Y, ∏ i, sweepTotal c P Y i ≤ ∏ i, longPart c D i +
      ∑ i, shortPart c η P Y i * ∏ j ∈ Finset.univ.erase i, sweepTotal c P Y j := by
    intro Y
    refine prod_split Finset.univ (sweepTotal c P Y) (longPart c D) (shortPart c η P Y) fun i => ?_
    unfold sweepTotal longPart shortPart
    split_ifs
    · simp
    · exact green_split hP hB _
  have hs : shortTotal c η P a = ∑' e, ∑' Y, chunkWeight c P e *
      (S13.fiberMass (completionFiber c a e) P 1 0 Y *
        ∑ i, shortPart c η P Y i * ∏ j ∈ Finset.univ.erase i, sweepTotal c P Y j) := by
    exact sum_out Finset.univ _ _ fun i Y =>
      shortPart c η P Y i * ∏ j ∈ Finset.univ.erase i, sweepTotal c P Y j
  rw [total_eq, hs, ← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun e => ?_
  rw [← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun Y => ?_
  rw [← mul_add, ← mul_add]
  gcongr
  exact h Y

/-- Mean of the short part under the independent block references. -/
theorem short_mean (hc : c.Separable) {C η P : ℝ} (hη : 0 ≤ η) (hP : 1 < P)
    (hC : ∀ (e : F07.IntVec c.key.schema.chunks) (Y : F07.IntVec c.firsts),
      (Measure.pi fun b => referenceBlockLaw c b P) {a | Y ∈ completionFiber c a e} ≤
        ENNReal.ofReal C * ∏ b, (ENNReal.ofReal (blockScale c b P) *
          ∏ i : Fin (compiledLayout c b).sweeps.length,
            greenMass P (sweepEnd c Y (compiledLayout c b).sweeps[i]))) :
    ∫⁻ a, shortTotal c η P a ∂(Measure.pi fun b => referenceBlockLaw c b P) ≤
      c.key.schema.sweeps * (ENNReal.ofReal (8 * Real.sqrt P) ^ freeChunks c *
        (ENNReal.ofReal C * (∏ b, ENNReal.ofReal (blockScale c b P)) *
        (ENNReal.ofReal (8 * P) ^ (c.firsts - 2 * c.key.schema.sweeps) *
          (ENNReal.ofReal (η * F05.peelingTime P) *
            ENNReal.ofReal (10 * F05.peelingTime P) ^ (c.key.schema.sweeps - 1))))) := by
  obtain ⟨x, P₀, m, hx⟩ := P552.compilable_realized c hc.1
  set Q := Measure.pi fun b => referenceBlockLaw c b P
  set R := ENNReal.ofReal C * (∏ b, ENNReal.ofReal (blockScale c b P)) *
        (ENNReal.ofReal (8 * P) ^ (c.firsts - 2 * c.key.schema.sweeps) *
          (ENNReal.ofReal (η * F05.peelingTime P) *
            ENNReal.ofReal (10 * F05.peelingTime P) ^ (c.key.schema.sweeps - 1))) with hR
  have hone : ∀ i : Fin c.key.schema.sweeps, ∀ e, (∑' Y, S13.gaussianWeight P 1 0 Y *
      (shortPart c η P Y i * ∏ j ∈ Finset.univ.erase i, sweepTotal c P Y j) *
        Q {a | Y ∈ completionFiber c a e}) ≤ R := by
    intro i e
    by_cases hi : c.sweepRetained i.val
    · refine le_trans (le_of_eq (ENNReal.tsum_eq_zero.2 fun Y => ?_)) zero_le
      simp [shortPart, hi]
    let h : Fin c.key.schema.sweeps → S12.IntegerEndpoint → ℝ≥0∞ := fun j =>
      if j = i then shortMass η P else greenMass P
    have hprod : ∀ Y, (shortPart c η P Y i * ∏ j ∈ Finset.univ.erase i, sweepTotal c P Y j) *
        ∏ b, ∏ k : Fin (compiledLayout c b).sweeps.length,
          greenMass P (sweepEnd c Y (compiledLayout c b).sweeps[k]) =
        ∏ j, h j (sweepEnd c Y j) := by
      intro Y
      rw [retained_prod hc hx fun n => greenMass P (sweepEnd c Y n),
        ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
        ← Finset.mul_prod_erase (Finset.univ) (fun j => h j (sweepEnd c Y j)) (Finset.mem_univ i)]
      simp only [hi, ite_false, one_mul, h, ite_true, shortPart]
      rw [mul_assoc, ← Finset.prod_mul_distrib]
      congr 1
      refine Finset.prod_congr rfl fun j hj => ?_
      rw [ite_eq_right (Finset.ne_of_mem_erase hj), sweepTotal]
      split_ifs <;> simp
    have hsum : ∏ j, ∑' z, h j z ≤ ENNReal.ofReal (η * F05.peelingTime P) *
        ENNReal.ofReal (10 * F05.peelingTime P) ^ (c.key.schema.sweeps - 1) := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
      refine mul_le_mul' (by simp only [h, ite_true]; exact short_sum hη hP) ?_
      calc _ ≤ ∏ _j ∈ Finset.univ.erase i, ENNReal.ofReal (10 * F05.peelingTime P) :=
            Finset.prod_le_prod fun j hj => by
              simp only [h, ite_eq_right (Finset.ne_of_mem_erase hj)]; exact green_sum hP
        _ = _ := by simp [Finset.card_erase_of_mem]
    calc _ ≤ ∑' Y, (ENNReal.ofReal C * ∏ b, ENNReal.ofReal (blockScale c b P)) *
          (S13.gaussianWeight P 1 0 Y * ∏ j, h j (sweepEnd c Y j)) := by
          refine ENNReal.tsum_le_tsum fun Y => ?_
          refine (mul_le_mul' le_rfl (hC e Y)).trans (le_of_eq ?_)
          rw [Finset.prod_mul_distrib, ← hprod]
          ring
      _ ≤ _ := by
          rw [ENNReal.tsum_mul_left, hR]
          gcongr
          exact (ends_total hx hP.le h).2.trans (by gcongr)
  have hmeas : ∀ f : BlockAtoms c → ℝ≥0∞, Measurable f := fun f => measurable_of_countable f
  unfold shortTotal
  rw [lintegral_finsetSum _ fun i _ => hmeas _]
  calc _ ≤ ∑ _i : Fin c.key.schema.sweeps, ENNReal.ofReal (8 * Real.sqrt P) ^ freeChunks c * R := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [lintegral_tsum fun e => (hmeas _).aemeasurable]
        calc _ ≤ ∑' e, chunkWeight c P e * R := by
              refine ENNReal.tsum_le_tsum fun e => ?_
              rw [lintegral_tsum fun Y => (hmeas _).aemeasurable]
              refine le_trans (le_of_eq ?_) (mul_le_mul' (le_refl (chunkWeight c P e)) (hone i e))
              rw [← ENNReal.tsum_mul_left]
              refine tsum_congr fun Y => ?_
              set Φ := shortPart c η P Y i * ∏ j ∈ Finset.univ.erase i, sweepTotal c P Y j
              have hind : ∀ a, chunkWeight c P e *
                  (S13.fiberMass (completionFiber c a e) P 1 0 Y * Φ) =
                  {a | Y ∈ completionFiber c a e}.indicator
                    (fun _ => chunkWeight c P e * (S13.gaussianWeight P 1 0 Y * Φ)) a := by
                intro a
                by_cases ha : Y ∈ completionFiber c a e
                · rw [Set.indicator_of_mem (show a ∈ {a | Y ∈ completionFiber c a e} from ha),
                    S13.fiberMass, ite_eq_left ha]
                · rw [Set.indicator_of_notMem (show a ∉ {a | Y ∈ completionFiber c a e} from ha),
                    S13.fiberMass, ite_eq_right ha, zero_mul, mul_zero]
              simp_rw [hind]
              rw [lintegral_indicator_const (to_countable _).measurableSet]
              ring
          _ ≤ _ := by rw [ENNReal.tsum_mul_right]; gcongr; exact chunk_total c hP.le
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

end CriticalFK.P1302
