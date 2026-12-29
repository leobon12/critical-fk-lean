import CriticalFK.P967Swap
import CriticalFK.P967Disks
import CriticalFK.P562RecipeSupport

/-! P967: `ReferenceDisks`. In the reference law the disk with number `i` is critical given its
perimeter, with a fresh tape. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal BigOperators
namespace CriticalFK.P967
open I01
attribute [local irreducible] compiledProgram compiledLayout

variable {c : FiniteChartCode} {b : Fin c.blocks}

/-- The mass of a disk of perimeter `n`. -/
def atomMass (n : ℕ) (E : S13.TaggedDisk) : ℝ≥0∞ := S13.terminalAtomMass (some n) E

theorem atom_exchange (o : Option ℕ) {D E : S13.TaggedDisk} (h : E.1 = D.1) :
    S13.terminalAtomMass o E * atomMass D.1 D = S13.terminalAtomMass o D * atomMass D.1 E := by
  by_cases ho : o = some D.1
  · subst ho
    exact mul_comm _ _
  · have h1 : S13.terminalAtomMass o D = 0 := by simp [S13.terminalAtomMass, ho]
    have h2 : S13.terminalAtomMass o E = 0 := by simp [S13.terminalAtomMass, h, ho]
    rw [h1, h2, zero_mul, zero_mul]

theorem keep_factor {A A' x y : ℝ≥0∞} (B : ℝ≥0∞) (h : A * x = A' * y) :
    A * B * x = A' * B * y := by
  rw [mul_right_comm, h, mul_right_comm]

/-- Exchange in one factor of a product. -/
theorem prod_exchange {ι : Type*} [Fintype ι] (f g : ι → ℝ≥0∞) (i : ι) {x y : ℝ≥0∞}
    (h : ∀ j, j ≠ i → f j = g j) (hi : f i * x = g i * y) : (∏ j, f j) * x = (∏ j, g j) * y := by
  rw [← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ i),
    ← Finset.mul_prod_erase Finset.univ g (Finset.mem_univ i),
    Finset.prod_congr rfl fun j hj => h j (Finset.ne_of_mem_erase hj),
    mul_right_comm, hi, mul_right_comm]

/-- Atoms of a normalized law away from the cemetery are proportional to the masses. -/
theorem normal_exchange {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A]
    (w : A → ℝ≥0∞) (z d e : A) (hd : d ≠ z) (he : e ≠ z) {x y : ℝ≥0∞} (h : w e * x = w d * y) :
    S13.normalizeOr z (S13.atomicLaw w) {e} * x = S13.normalizeOr z (S13.atomicLaw w) {d} * y := by
  have ha : ∀ a, S13.atomicLaw w {a} = w a := fun a => Measure.sum_smul_dirac_singleton
  unfold S13.normalizeOr
  split_ifs with hz
  · rw [Measure.dirac_apply' _ (measurableSet_singleton _),
      Measure.dirac_apply' _ (measurableSet_singleton _)]
    simp [Ne.symm hd, Ne.symm he]
  · simp only [Measure.smul_apply, smul_eq_mul, ha]
    rw [mul_assoc, mul_assoc, h]

theorem block_atom (P : ℝ) (a : BlockAtom c b) : referenceBlockLaw c b P {a} =
    S13.terminalLaw (chartReferenceRecipe c b) a.1.2 {a.2} *
      (S13.completionLaw (chartReferenceRecipe c b) P a.1.1 {a.1.2} *
        S13.firstLaw (chartReferenceRecipe c b) P {a.1.1}) :=
  P562.referenceExperiment_atom _ P a.1.1 a.1.2 a.2

theorem terminal_exchange (P : ℝ) (a : BlockAtom c b) (q : Fin (compiledLayout c b).terminals.length)
    (k : ℕ) {E : S13.TaggedDisk} (hE : E.1 = (a.2 q).1) (h0 : (a.2 q).1 ≠ 0) :
    referenceBlockLaw c b P {put a (false,q.val,k) E} * atomMass (a.2 q).1 (a.2 q) =
      referenceBlockLaw c b P {a} * atomMass (a.2 q).1 E := by
  rw [block_atom, block_atom, put_terminal]
  dsimp only
  rw [mul_right_comm, mul_right_comm (S13.terminalLaw _ _ {a.2})]
  congr 1
  refine normal_exchange _ _ _ _ (fun h => h0 (by rw [h]; rfl))
    (fun h => h0 (by have := congrFun h q; simp only [ite_true] at this; rw [← hE, this]; rfl)) ?_
  refine prod_exchange _ _ q (fun j hj => ?_) ?_
  · have h1 : j.val ≠ q.val := fun h => hj (Fin.ext h)
    simp only [h1, ite_false]
  · simp only [ite_true]
    exact atom_exchange _ hE

theorem step_exchange (m : S08.RawMove) (s : F14.Step) {D E : S13.TaggedDisk} (h : E.1 = D.1) :
    stepDecorationMass m (s,E) * atomMass D.1 D = stepDecorationMass m (s,D) * atomMass D.1 E := by
  unfold stepDecorationMass
  dsimp only
  split_ifs
  · rw [mul_assoc, mul_assoc, atom_exchange _ h]
  · rw [zero_mul, zero_mul]

theorem putStep_move (a : BlockAtom c b) (r k : ℕ) (E : S13.TaggedDisk) (i) (q) :
    (putStep a r k E i q).1 = (a.1.1.1.2 i q).1 := by
  unfold putStep; split_ifs <;> rfl

/-- The local fibre reads the moves, not the disks. -/
theorem fiber_put (a : BlockAtom c b) (r k : ℕ) (E : S13.TaggedDisk) :
    localReferenceFiber (compiledProgram c).compile b (compiledLayout c b)
      (⟨a.1.1.1.1,putStep a r k E⟩,a.1.1.2) =
    localReferenceFiber (compiledProgram c).compile b (compiledLayout c b) a.1.1 := by
  have h1 : ∀ i, rawEndpoint (⟨a.1.1.1.1,putStep a r k E⟩,a.1.1.2) i = rawEndpoint a.1.1 i := by
    intro i
    unfold rawEndpoint
    simp only [putStep_move]
  have h2 : localRetainedRow (compiledLayout c b) (⟨a.1.1.1.1,putStep a r k E⟩,a.1.1.2) =
      localRetainedRow (compiledLayout c b) a.1.1 := by
    funext z
    cases z <;> simp only [localRetainedRow, h1]
  unfold localReferenceFiber
  rw [h2]
  rfl

theorem sweep_exchange (P : ℝ) (a : BlockAtom c b) (p : Fin (compiledLayout c b).sweeps.length)
    (q : Fin (a.1.1.1.1 p)) {E : S13.TaggedDisk} (hE : E.1 = (a.1.1.1.2 p q).2.2.1) :
    referenceBlockLaw c b P {put a (true,p.val,q.val) E} *
        atomMass (a.1.1.1.2 p q).2.2.1 (a.1.1.1.2 p q).2.2 =
      referenceBlockLaw c b P {a} * atomMass (a.1.1.1.2 p q).2.2.1 E := by
  rw [block_atom, block_atom, put_sweep]
  dsimp only
  have h1 : S13.completionLaw (chartReferenceRecipe c b) P
      (⟨a.1.1.1.1,putStep a p.val q.val E⟩,a.1.1.2) =
      S13.completionLaw (chartReferenceRecipe c b) P a.1.1 := by
    unfold S13.completionLaw
    congr 2
    change S13.fiberMass (localReferenceFiber _ b _ _) P 1 0 =
      S13.fiberMass (localReferenceFiber _ b _ _) P 1 0
    rw [fiber_put]
  rw [h1]
  simp only [mul_assoc]
  congr 2
  have hne : ∀ w : (i : Fin (compiledLayout c b).sweeps.length) →
      Fin (a.1.1.1.1 i) → S08.RawMove × StepDecoration,
      ((⟨a.1.1.1.1,w⟩,a.1.1.2) : ReferenceRaw _ _) ≠ (chartReferenceRecipe c b).cemeteryFirst := by
    intro w h
    have h2 : a.1.1.1.1 p = 0 := congrFun (congrArg (fun z : ReferenceRaw _ _ => z.1.1) h) p
    exact absurd q.isLt (by omega)
  refine normal_exchange _ _ _ _ (hne a.1.1.1.2) (hne _) ?_
  change S13.rawReferenceMass _ _ _ * headBias _ a.1.1 * _ = S13.rawReferenceMass _ _ _ * headBias _ a.1.1 * _
  refine keep_factor _ ?_
  change ((∏ i, _) * _) * _ = ((∏ i, _) * _) * _
  refine keep_factor _ ?_
  refine prod_exchange _ _ p (fun i hi => ?_) ?_
  · have h3 : putStep a p.val q.val E i = a.1.1.1.2 i := by
      funext m
      exact ite_eq_right fun h => hi (Fin.ext h.1)
    dsimp only
    rw [h3]
  · dsimp only
    rw [mul_assoc, mul_assoc]
    congr 1
    refine prod_exchange _ _ q (fun k hk => ?_) ?_
    · have h4 : putStep a p.val q.val E p k = a.1.1.1.2 p k :=
        ite_eq_right fun h => hk (Fin.ext h.2)
      rw [h4]
    · have h5 : putStep a p.val q.val E p q = ((a.1.1.1.2 p q).1,((a.1.1.1.2 p q).2.1,E)) :=
        ite_eq_left ⟨rfl, rfl⟩
      rw [h5, mul_assoc, mul_assoc]
      congr 1
      exact step_exchange _ _ hE

theorem swap_mass (P : ℝ) (a : BlockAtom c b) (i : ℕ) {E : S13.TaggedDisk}
    (hE : E.1 = (diskOf a i).1) :
    referenceBlockLaw c b P {swap a i E} * atomMass (diskOf a i).1 (diskOf a i) =
      referenceBlockLaw c b P {a} * atomMass (diskOf a i).1 E := by
  by_cases hi : i < (blockDisks a).length
  · have hm := List.mem_of_getElem? (get_mem hi)
    have hs : swap a i E = put a (place a i) E := by rw [swap]; exact ite_eq_left hi
    by_cases h0 : (diskOf a i).1 = 0
    · have h1 : E = diskOf a i := by
        revert hE h0
        generalize diskOf a i = D
        intro hE h0
        obtain ⟨n, D⟩ := D
        obtain ⟨m, E⟩ := E
        dsimp only at hE h0
        subst h0
        subst hE
        rw [S03.disk_zero_unique D, S03.disk_zero_unique E]
      rw [hs, h1, put_same a _ _ hm]
    · rw [hs]
      generalize diskOf a i = D at *
      generalize place a i = t at *
      rw [blockDisks_split, List.mem_append] at hm
      rcases hm with hm | hm
      · simp only [terminalList, List.mem_ofFn, Prod.mk.injEq] at hm
        obtain ⟨q, rfl, rfl⟩ := hm
        exact terminal_exchange P a q 0 hE h0
      · simp only [sweepList, List.mem_mergeSort, List.mem_flatMap, List.mem_ofFn,
          Prod.mk.injEq] at hm
        obtain ⟨p, -, q, rfl, rfl⟩ := hm
        exact sweep_exchange P a p q hE
  · rw [outside hi hE]
    simp [swap, hi]

theorem atom_sum (n : ℕ) : ∑' E, atomMass n E = 1 := P529.terminal_mass_sum n

/-- The critical disk of perimeter `n` as a sum over all disks. -/
theorem critical_sum (n : ℕ) (f : S13.TaggedDisk → ℝ≥0∞) :
    ∫⁻ D, f ⟨n,D⟩ ∂S03.criticalDisk n = ∑' E, atomMass n E * f E := by
  rw [lintegral_countable', ENNReal.tsum_sigma' (fun E => atomMass n E * f E),
    tsum_eq_single (L := SummationFilter.unconditional ℕ) n]
  · refine tsum_congr fun D => ?_
    rw [mul_comm]
    congr 1
    simp only [atomMass, S13.terminalAtomMass, ite_true]
    exact P71.boltzmann_atom _ D
  · intro m hm
    simp [atomMass, S13.terminalAtomMass, Ne.symm hm]

/-- Exchange, summed: the disk with number `i` is critical given its perimeter. -/
theorem swap_sum (P : ℝ) (i K : ℕ) (g : S13.TaggedDisk → ℝ≥0∞) {t : ℝ≥0∞}
    (hν : ∑' a, referenceBlockLaw c b P {a} ≤ 1)
    (ht : ∀ n ≤ K, ∑' E, atomMass n E * g E ≤ t) :
    ∑' a : BlockAtom c b, referenceBlockLaw c b P {a} *
      (if (diskOf a i).1 ≤ K then g (diskOf a i) else 0) ≤ t := by
  let ν := referenceBlockLaw c b P
  let F : BlockAtom c b × S13.TaggedDisk → ℝ≥0∞ := fun z =>
    if z.2.1 = (diskOf z.1 i).1 ∧ (diskOf z.1 i).1 ≤ K then
      ν {z.1} * atomMass (diskOf z.1 i).1 z.2 * g z.2 else 0
  let G : BlockAtom c b × S13.TaggedDisk → ℝ≥0∞ := fun z =>
    if z.2.1 = (diskOf z.1 i).1 ∧ (diskOf z.1 i).1 ≤ K then
      ν {z.1} * atomMass (diskOf z.1 i).1 z.2 * g (diskOf z.1 i) else 0
  have hz : ∀ (n : ℕ) (E : S13.TaggedDisk), E.1 ≠ n → atomMass n E = 0 := by
    intro n E h
    simp [atomMass, S13.terminalAtomMass, Ne.symm h]
  have hG : ∑' a : BlockAtom c b, ν {a} * (if (diskOf a i).1 ≤ K then g (diskOf a i) else 0) =
      ∑' z, G z := by
    rw [ENNReal.tsum_prod' (f := G)]
    congr 1
    funext a
    by_cases hK : (diskOf a i).1 ≤ K
    · calc _ = ∑' E, atomMass (diskOf a i).1 E * (ν {a} * g (diskOf a i)) := by
            rw [ENNReal.tsum_mul_right, atom_sum, one_mul, ite_eq_left hK]
        _ = _ := by
            refine tsum_congr fun E => ?_
            by_cases hE : E.1 = (diskOf a i).1
            · simp only [G, hE, hK, and_self, ite_true]
              ring
            · simp [G, hE, hz _ E hE]
    · simp [G, hK]
  have hF : ∑' z, F z ≤ t := by
    rw [ENNReal.tsum_prod']
    calc _ ≤ ∑' a, ν {a} * t := by
          refine ENNReal.tsum_le_tsum fun a => ?_
          by_cases hK : (diskOf a i).1 ≤ K
          · refine le_trans (ENNReal.tsum_le_tsum fun E => ?_)
              ((ENNReal.tsum_mul_left (a := ν {a})
                (f := fun E => atomMass (diskOf a i).1 E * g E)).le.trans
                (mul_le_mul_right (ht _ hK) (ν {a})))
            dsimp only [F]
            split_ifs
            · rw [mul_assoc]
            · exact zero_le
          · simp [F, hK]
      _ ≤ t := by
          rw [ENNReal.tsum_mul_right]
          exact (mul_le_mul_left hν t).trans (one_mul t).le
  change ∑' a : BlockAtom c b, ν {a} * _ ≤ t
  rw [hG]
  refine le_trans ?_ hF
  let T : BlockAtom c b × S13.TaggedDisk → BlockAtom c b × S13.TaggedDisk := fun z =>
    if z.2.1 = (diskOf z.1 i).1 then (swap z.1 i z.2,diskOf z.1 i) else z
  have hT : Function.Involutive T := by
    rintro ⟨a, E⟩
    by_cases hE : E.1 = (diskOf a i).1
    · have h1 : T (a,E) = (swap a i E,diskOf a i) := ite_eq_left hE
      have h2 : T (swap a i E,diskOf a i) =
          (swap (swap a i E) i (diskOf a i),diskOf (swap a i E) i) :=
        ite_eq_left (by dsimp only; rw [swap_disk hE, hE])
      rw [h1, h2, swap_swap hE, swap_disk hE]
    · have h1 : T (a,E) = (a,E) := ite_eq_right hE
      rw [h1, h1]
  calc ∑' z, G z = ∑' z, F (T z) := by
        refine tsum_congr ?_
        rintro ⟨a, E⟩
        by_cases hE : E.1 = (diskOf a i).1
        · have h1 : T (a,E) = (swap a i E,diskOf a i) := ite_eq_left hE
          rw [h1]
          dsimp only [F, G]
          rw [swap_disk hE]
          simp only [hE, true_and]
          split_ifs
          · rw [← swap_mass P a i hE]
          · rfl
        · have h1 : T (a,E) = (a,E) := ite_eq_right hE
          rw [h1]
          simp [F, G, hE]
    _ ≤ ∑' z, F z := ENNReal.tsum_comp_le_tsum_of_injective hT.injective F

theorem ReferenceDisks_of : ReferenceDisks := by
  intro c b P hP i K A hA t ht
  have hp : IsProbabilityMeasure (referenceBlockLaw c b P) := P529.D7_14_actual_of c b P
  have hs : IsProbabilityMeasure seedsLaw := inferInstance
  have hbs : IsProbabilityMeasure blockSeedsLaw := by unfold blockSeedsLaw; infer_instance
  let g : S13.TaggedDisk → ℝ≥0∞ := fun E => seedsLaw {v | ((E,v) : S48.FanInput) ∈ A}
  have hfan : ∀ n, S48.fanLaw n A = ∑' E, atomMass n E * g E := by
    intro n
    have : IsProbabilityMeasure (S03.criticalDisk n) := inferInstance
    rw [S48.fanLaw, Measure.prod_apply hA, lintegral_map (measurable_of_countable _)
      (measurable_of_countable _), ← critical_sum]
    rfl
  have hB : MeasurableSet {z : BlockAtom c b × (ℕ → Seeds) |
      (blockDiskAt z.1 i).1.1 ≤ K ∧ ((blockDiskAt z.1 i).1,z.2 i) ∈ A} := by
    have h1 : Measurable fun a : BlockAtom c b => (blockDiskAt a i).1 := measurable_of_countable _
    refine MeasurableSet.inter ?_ ?_
    · exact (measurable_of_countable (fun a : BlockAtom c b => (blockDiskAt a i).1.1)).comp
        measurable_fst measurableSet_Iic
    · exact ((h1.comp measurable_fst).prodMk ((measurable_pi_apply i).comp measurable_snd)) hA
  have key := swap_sum (c := c) (b := b) P i K g
    (by
      have h := lintegral_countable' (μ := referenceBlockLaw c b P) fun _ => (1 : ℝ≥0∞)
      simp only [lintegral_const, measure_univ, mul_one, one_mul] at h
      exact h.symm.le)
    fun n hn => (hfan n).symm.trans_le (ht n hn)
  refine le_trans (le_of_eq ?_) key
  unfold augmentedReferenceLaw
  rw [Measure.prod_apply hB, lintegral_countable']
  refine tsum_congr fun a => ?_
  rw [mul_comm]
  congr 1
  by_cases hK : (diskOf a i).1 ≤ K
  · rw [ite_eq_left hK]
    have h2 : MeasurableSet {v : Seeds | ((diskOf a i,v) : S48.FanInput) ∈ A} :=
      measurable_prodMk_left hA
    refine Eq.trans ?_ ((measurePreserving_eval_infinitePi (fun _ : ℕ => seedsLaw)
      i).measure_preimage h2.nullMeasurableSet)
    congr 1
    ext v
    exact ⟨fun h => h.2, fun h => ⟨hK, h⟩⟩
  · rw [ite_eq_right hK]
    refine measure_mono_null (t := ∅) ?_ measure_empty
    intro v h
    exact hK h.1

end CriticalFK.P967
