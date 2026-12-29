import CriticalFK.P562Scales
import CriticalFK.P562Atomic
import CriticalFK.P562Nuisance
import CriticalFK.P562RawMass
import CriticalFK.P562RecipeSupport
import CriticalFK.P562StageTape
import CriticalFK.P562Domination
import CriticalFK.P562Reindexed
import CriticalFK.P562Payload
import CriticalFK.K20Mean
import CriticalFK.P564Tapes

noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P562
open I01

/-- Measurability of the finite countable key, before taking a pushforward.
Unfold the finite occurrence interpreter and use its countable tests; combine
with the finite-stage measurability in IsMarkedPrimaryExtraction. This is
independent of weights and fibre support. Include the repaired tape reader,
using countable discrete selectors. -/
def Gap1 : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (p : PrimaryData Ω),
    IsMarkedPrimaryExtraction p → ∀ c bound j,
      Measurable (finiteKey p c j) ∧
      NullMeasurableSet (finiteChartEvent p c bound j) (p.law.prod mosaicMarkLaw) ∧
      Measurable (fun z : Ω × MosaicMarks => fun b =>
        actualBlockSeedsRepaired c b (p.finite j z.1) (p.scale j) z.2)

/-- Summability of the first reference stage for any finite numbers of items.
Use P529.ReferenceDecorationNormalization_of and P309.D7_14_raw_of to sum
words/decorations at fixed lengths, then P308.D7_14_counts_of for the lengths. -/
def Gap2 : Prop :=
  S08.E5_1 → ∀ (s t : ℕ) (P : ℝ), 1 < P →
    S13.atomicLaw (S13.rawReferenceMass stepDecorationMass P
      (sweeps := s) (chunks := t)) univ < ∞

theorem Gap2_of : Gap2 := rawReferenceMass_total_lt_top

/-- Positivity of the realized finite weights, without affine constraints.
Valid sweeps have positive lengths; the event interpreter supplies compatible
positive step decorations and tagged disks. Chunks have the exact run length.
Use S03 disk positivity/P529 and the sweep clause proved in P562Scales. -/
def Gap3 : Prop :=
  ∀ (c : FiniteChartCode) (x : PalmSample) (P : ℝ) (m : MosaicMarks),
    c.Separable → c.Realized x P m → 1 < P →
    (∀ b, 0 < S13.rawReferenceMass stepDecorationMass P
      (actualBlockAtom c b x P m).1.1) ∧
    (∀ b i, 0 < S13.terminalAtomMass
      (some ((actualBlockAtom c b x P m).2 i).1) ((actualBlockAtom c b x P m).2 i)) ∧
    ∀ i : Fin c.key.schema.sweeps,
      0 < wordMass P ((actualSweep x P c.key.requests m i.val).map Prod.fst)

/-- Deterministic compatibility of actual integers with the local and completed
fibres, plus terminal tags and nuisance endpoints. Use compiledProgram_exact,
separability's remote-column absorption and disjoint retained chunks, and
sideChange/chartCoordinates (compare P562.raw_key_word). No probability or
positivity is used. -/
def Gap4 : Prop :=
  ∀ (c : FiniteChartCode) (x : PalmSample) (P : ℝ) (m : MosaicMarks),
    c.Separable → c.Realized x P m →
    (∀ b, (actualBlockAtom c b x P m).1.2 ∈
      localReferenceFiber (compiledProgram c).compile b (compiledLayout c b)
        (actualBlockAtom c b x P m).1.1) ∧
    (∀ b i, terminalDegree (compiledProgram c).compile b
      (actualBlockAtom c b x P m).1.2 (compiledLayout c b).terminals[i] =
        some ((actualBlockAtom c b x P m).2 i).1) ∧
    (rawChartKey c x P m).2.2.1 ∈ completionFiber c
      (rawChartKey c x P m).1 (rawChartKey c x P m).2.1 ∧
    ∀ i : Fin c.key.schema.sweeps, ¬ c.sweepRetained i.val →
      wordEndpoint ((rawChartKey c x P m).2.2.2 i) =
        (firstValue c (rawChartKey c x P m).2.2.1 (.sweepLeft i),
         firstValue c (rawChartKey c x P m).2.2.1 (.sweepRight i))

/-- The corrected readers select countably many injective coordinate maps.
For each finite decorated map and disk list, use translatedOccurrence/Loop/Birth
injectivity and finiteMosaicAdmissible's PiecesDisjoint (ownedDarts), including
positive terminal perimeters. The three-field and five-field fallback keys
are disjoint; their encoded disk/rank keys are injective. -/
def Gap5 : Prop :=
  ∀ (c : FiniteChartCode), c.Separable → ∀ P : ℝ,
    ∃ f : ℕ → TapeIndex c → SeedKey,
      (∀ n, Function.Injective (f n)) ∧
      ∀ (x : PalmSample) (m : MosaicMarks), c.Realized x P m → ∃ n,
        (fun b => actualBlockSeedsRepaired c b x P m) = reindexedTape c (f n) (palmTape x)

theorem realized_nuisance_pos (h₃ : Gap3) (h₄ : Gap4)
    (c : FiniteChartCode) (x : PalmSample) (P : ℝ) (m : MosaicMarks)
    (hc : c.Separable) (hx : c.Realized x P m) (hP : 1 < P) :
    0 < nuisanceMass c P (rawChartKey c x P m).1 (rawChartKey c x P m).2 := by
  obtain ⟨_, _, hw⟩ := h₃ c x P m hc hx hP
  obtain ⟨_, _, hf, he⟩ := h₄ c x P m hc hx
  unfold nuisanceMass
  apply ENNReal.mul_pos
  · apply mul_ne_zero
    · apply Finset.prod_ne_zero_iff.mpr
      intro i _
      by_cases hi : c.chunkRetained i
      · simp [hi, rawChartKey]
      · simp [hi, Real.exp_pos]
    · simp [S13.fiberMass, hf, S13.gaussianWeight, Real.exp_pos]
  · apply Finset.prod_ne_zero_iff.mpr
    intro i _
    by_cases hi : c.sweepRetained i.val
    · simp [hi, rawChartKey]
    · rw [if_neg hi, if_pos (he i hi)]
      simpa only [rawChartKey, if_neg hi, wordMass] using (hw i).ne'

theorem realized_reference_pos (h₂ : Gap2) (h₃ : Gap3) (h₄ : Gap4)
    (hE : S08.E5_1) (c : FiniteChartCode) (x : PalmSample) (P : ℝ)
    (m : MosaicMarks) (hc : c.Separable) (hx : c.Realized x P m) (hP : 1 < P) :
    0 < completedReferenceLaw c P {rawChartKey c x P m} := by
  obtain ⟨hr, hp, _⟩ := h₃ c x P m hc hx hP
  obtain ⟨hf, hd, _, _⟩ := h₄ c x P m hc hx
  apply completedReference_atom_pos
  · intro b
    exact referenceBlock_atom_pos c b P (by linarith) _ (hr b)
      (h₂ hE _ _ P hP) (hf b) (hd b) (hp b)
  · exact realized_nuisance_pos h₃ h₄ c x P m hc hx hP
  · exact nuisanceMass_total_lt_top hE c P hP _

theorem U7_4_density_atoms_actual_plan (h₁ : Gap1)
    (h₃ : Gap3) (h₄ : Gap4) (hE : S08.E5_1) : I01.U7_4_density_atoms_actual := by
  intro Ω _ p F L h c hc bound j hP
  have hm := (h₁ Ω p h.1 c bound j).1
  have ha := chartLedger_allowed p c bound j hm
  apply chartLedger_density p c bound j ha
  intro k hk
  obtain ⟨x, m, hx, rfl⟩ := ha k hk
  haveI := (CompletedReferenceProbability_of c hc (p.scale j) hP).1
  exact ⟨realized_reference_pos Gap2_of h₃ h₄ hE c x (p.scale j) m hc hx hP,
    measure_lt_top _ _⟩

attribute [local irreducible] blockPayload blockParameter blockPayloadMeasurable
  blockReadoutMeasurable primaryInputMeasurable primaryNodeMeasurable

theorem tapes_repaired_ac (h₁ : Gap1) (h₅ : Gap5)
    {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω)
    (h : IsMarkedPrimaryExtraction p) (c : FiniteChartCode)
    (hc : c.Separable) (bound j : ℕ) :
    (finiteChartMeasure p c bound j).map
      (fun z => fun b => actualBlockSeedsRepaired c b (p.finite j z.1) (p.scale j) z.2) ≪
        Measure.pi (fun _ : Fin c.blocks => blockSeedsLaw) := by
  obtain ⟨f, hf, he⟩ := h₅ c hc (p.scale j)
  apply countable_selection_ac _ _ _
    (fun n z => reindexedTape c (f n) (palmTape (p.finite j z.1)))
    (h₁ Ω p h c bound j).2.2
    (fun n => (reindexedTape_measurable c (f n)).comp (stageTape_measurable p h j))
  · intro n
    have ha := (stageTape_ac p h c bound j).map (reindexedTape_measurable c (f n))
    rw [Measure.map_map (reindexedTape_measurable c (f n))
      (stageTape_measurable p h j), reindexedTape_law c (f n) (hf n)] at ha
    exact ha
  · have ha := ae_restrict_mem₀ ((h₁ Ω p h c bound j).2.1)
    exact ha.mono fun z hz => he (p.finite j z.1) z.2 hz.2

/-- Payload assembly for the guarded reader defined in P562TapeRepair. -/
theorem U7_4_density_actual_repaired_plan (h₁ : Gap1) (h₅ : Gap5)
    (hA : I01.U7_4_density_atoms_actual) (hB : I01.BlockReadoutBorel) :
    U7_4_density_actual_repaired := by
  intro Ω _ p F L h c hc bound N _ hP
  apply density_repaired_of_ac hB p F L h c hc bound N hP
  intro j
  haveI := blockSeedsLaw_probability
  have hk := (h₁ Ω p h.1 c bound j).1
  have hu := (h₁ Ω p h.1 c bound j).2.2
  have hr := recordOf_measurable hB c (p.scale j) (F j c) (h.2.1.1 j c)
  have ha := countable_key_ac (finiteChartMeasure p c bound j)
    (completedReferenceLaw c (p.scale j)) (Measure.pi fun _ : Fin c.blocks => blockSeedsLaw)
    (finiteKey p c j)
    (fun z => fun b => actualBlockSeedsRepaired c b (p.finite j z.1) (p.scale j) z.2)
    hk hu (fun k hk => ((hA Ω p F L h c hc bound j (hP j)).1 k hk).1.ne')
    (tapes_repaired_ac h₁ h₅ p h.1 c hc bound j)
  have hm := ha.map hr
  rw [Measure.map_map hr (hk.prodMk hu)] at hm
  exact hm

/-- The tapes which show the head of the central ring: countably many shifts of the repaired tapes. -/
theorem tapes_shown_ac (h₁ : Gap1) (h₅ : Gap5)
    {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω)
    (h : IsMarkedPrimaryExtraction p) (c : FiniteChartCode)
    (hc : c.Separable) (bound j : ℕ) :
    (finiteChartMeasure p c bound j).map (P564.blockTapes p c j) ≪
        Measure.pi (fun _ : Fin c.blocks => blockSeedsLaw) := by
  have hold := (h₁ Ω p h c bound j).2.2
  have hac := tapes_repaired_ac h₁ h₅ p h c hc bound j
  obtain ⟨s, hs⟩ := exists_surjective_nat ((Fin c.blocks → Option (ℕ × ℕ)) × ℕ)
  refine countable_selection_ac _ _ _
    (fun n z => P2243.shiftAll (s n).1 (s n).2 fun b => actualBlockSeedsRepaired c b (p.finite j z.1) (p.scale j) z.2)
    (P564.blockTapes_measurable (h.1.2.1 j).2.1 c)
    (fun n => (P2243.shiftAll_measurable _ _).comp hold) (fun n => ?_) (.of_forall fun z => ?_)
  · have h2 := hac.map (P2243.shiftAll_measurable (s n).1 (s n).2)
    rw [Measure.map_map (P2243.shiftAll_measurable _ _) hold] at h2
    exact h2.trans (P2243.shiftAll_ac (s n).2 (List.finRange c.blocks) (s n).1 fun b hb => absurd (List.mem_finRange b) hb)
  · obtain ⟨n, hn⟩ := hs (_, _)
    refine ⟨n, (K20.seeds_shifted c (p.finite j z.1) (p.scale j) z.2).trans ?_⟩
    rw [hn]; rfl

/-- The original named statement. -/
theorem U7_4_density_actual_plan (h₁ : Gap1) (h₅ : Gap5)
    (hA : I01.U7_4_density_atoms_actual) (hB : I01.BlockReadoutBorel) :
    I01.U7_4_density_actual := by
  intro Ω _ p F L h c hc bound N _ hP
  apply density_of_ac hB p F L h c hc bound N hP
  intro j
  have := blockSeedsLaw_probability
  have hk := (h₁ Ω p h.1 c bound j).1
  have hu : Measurable (P564.blockTapes p c j) := P564.blockTapes_measurable (h.1.1.2.1 j).2.1 c
  have hr := recordOf_measurable hB c (p.scale j) (F j c) (h.2.1.1 j c)
  have ha := countable_key_ac (finiteChartMeasure p c bound j)
    (completedReferenceLaw c (p.scale j)) (Measure.pi fun _ : Fin c.blocks => blockSeedsLaw)
    (finiteKey p c j) (P564.blockTapes p c j)
    hk hu (fun k hk => ((hA Ω p F L h c hc bound j (hP j)).1 k hk).1.ne')
    (tapes_shown_ac h₁ h₅ p h.1 c hc bound j)
  have hm := ha.map hr
  rw [Measure.map_map hr (hk.prodMk hu)] at hm
  exact hm

end CriticalFK.P562
