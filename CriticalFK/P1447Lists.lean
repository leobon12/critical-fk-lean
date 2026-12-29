import CriticalFK.P573Plan
import CriticalFK.P651

/-! P1447: atoms of the product law of fillings written on lists, and the law of one segment
which is started in a critical disk at any slot, with a fair tape. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal
namespace CriticalFK.P1447
open I01 F14 S19

def crit (F : S08.Filling) : ℝ≥0∞ := S03.criticalDisk F.1 {F.2}

/-- Mass of a list of fillings with prescribed perimeters. -/
def mass (qs : List ℕ) (l : List S08.Filling) : ℝ≥0∞ :=
  if l.map Sigma.fst = qs then (l.map crit).prod else 0

theorem entries_state (l : List S08.Filling) : P504.entries (fillingState l) = l := by
  have key : ∀ (q : ℕ) (F : S08.Filling) (h : S03.Disk F.1 = S03.Disk q), q = F.1 →
      (⟨q, cast h F.2⟩ : S08.Filling) = F := by
    rintro q ⟨p, D⟩ h h'
    dsimp only at h'
    subst h'
    rfl
  refine List.ext_getElem (by simp [P504.entries, fillingState]) fun i h1 h2 => ?_
  simp only [P504.entries, List.getElem_ofFn]
  exact key _ l[i] _ (by simp [fillingState])

theorem state_entries (z : FillingState) : fillingState (P504.entries z) = z :=
  P504.entries_injective (entries_state _)

theorem state_injective : Function.Injective fillingState := fun a b h => by
  rw [← entries_state a, h, entries_state]

theorem fresh_atom (qs : List ℕ) (z : FillingState) :
    freshFillingState qs {z} = mass qs (P504.entries z) := by
  have hm : Measurable (Sigma.mk qs : skeletonFillings qs → FillingState) :=
    measurable_of_countable _
  have : ∀ i : Fin qs.length, IsProbabilityMeasure (S03.criticalDisk qs[i]) :=
    fun i => P397.disk_probability _
  rw [freshFillingState, Measure.map_apply hm (measurableSet_singleton _), mass,
    P504.entries_fst]
  split_ifs with h
  · obtain ⟨qs', z⟩ := z
    dsimp only at h
    subst h
    have : (Sigma.mk qs' : skeletonFillings qs' → FillingState) ⁻¹' {⟨qs', z⟩} = {z} := by
      ext y
      simp only [mem_preimage, mem_singleton_iff]
      exact ⟨fun h => eq_of_heq (Sigma.mk.inj h).2, fun h => h ▸ rfl⟩
    rw [this, freshFillings, Measure.pi_singleton, P504.entries, List.map_ofFn, List.prod_ofFn]
    rfl
  · convert measure_empty (μ := freshFillings qs)
    refine eq_empty_of_forall_notMem fun y hy => h ?_
    rw [← show (⟨qs, y⟩ : FillingState) = z from hy]

theorem fresh_state (qs : List ℕ) (l : List S08.Filling) :
    freshFillingState qs {fillingState l} = mass qs l := by
  rw [fresh_atom, entries_state]

theorem mass_sum (qs : List ℕ) : ∑' l, mass qs l = 1 := by
  let e : List S08.Filling ≃ FillingState :=
    ⟨fillingState, P504.entries, entries_state, state_entries⟩
  have : ∀ i : Fin qs.length, IsProbabilityMeasure (S03.criticalDisk qs[i]) :=
    fun i => P397.disk_probability _
  have h0 : IsProbabilityMeasure (freshFillings qs) := by unfold freshFillings; infer_instance
  have h1 : IsProbabilityMeasure (freshFillingState qs) :=
    P397.map_probability (measurable_of_countable _).aemeasurable
  rw [← tsum_congr (fresh_state qs), show (∑' l, freshFillingState qs {fillingState l}) = ∑' z, freshFillingState qs {z} from
    e.tsum_eq (fun z => freshFillingState qs {z})]
  have := Measure.tsum_indicator_apply_singleton (freshFillingState qs) univ MeasurableSet.univ
  simpa using this

theorem mass_append (qs rs : List ℕ) (l m : List S08.Filling) (h : l.map Sigma.fst = qs) :
    mass (qs ++ rs) (l ++ m) = mass qs l * mass rs m := by
  subst h
  simp only [mass, List.map_append, List.append_cancel_left_eq, List.prod_append, ite_true]
  split_ifs <;> simp

/-! ### One segment -/

/-- The children and the survivor of a trace, in their order. -/
def pieces (T : SegmentTrace) : List S08.Filling :=
  (List.range (T.steps.length + 1)).map T.fillingAt

theorem pieces_trace (c : DiskCode) : pieces (balancedTrace c) =
    (balancedSegment c).fillings.map fun d => (decodedDisk d).getD pointFilling := by
  have hl := (P574.run_lengths c.perimeter (segmentBudget c.perimeter) c).1
  change (balancedSegment c).fillings.length = (balancedSegment c).word.length + 1 at hl
  have hs := P574.trace_length c
  refine List.ext_getElem (by simp [pieces, hs, hl]) fun i h1 h2 => ?_
  have hi : i < (balancedSegment c).fillings.length := by simpa using h2
  simp only [pieces, List.getElem_map, List.getElem_range]
  unfold SegmentTrace.fillingAt
  simp only [balancedTrace]
  by_cases h : i < (balancedSegment c).word.length
  · have : ((balancedSegment c).word.zip ((balancedSegment c).fillings.map
        fun d => (decodedDisk d).getD pointFilling))[i]? = some ((balancedSegment c).word[i],
          (decodedDisk (balancedSegment c).fillings[i]).getD pointFilling) := by
      rw [List.getElem?_zip_eq_some]
      exact ⟨List.getElem?_eq_getElem h, by simp [hi]⟩
    simp only [this, Option.map_some, Option.getD_some]
  · have h3 : i = (balancedSegment c).word.length := by omega
    have : ((balancedSegment c).word.zip ((balancedSegment c).fillings.map
        fun d => (decodedDisk d).getD pointFilling))[i]? = none :=
      List.getElem?_eq_none (by rw [List.length_zip]; omega)
    simp only [this, Option.map_none, Option.getD_none, ← h3]
    simp [hi]

theorem decoded_entries (ds : List DiskCode) (h : ∀ d ∈ ds, d.WellFormed) :
    P504.entries (decodedFillings ds) = ds.map fun d => (decodedDisk d).getD pointFilling := by
  refine P504.forall_unique (P504.decoded_spec ds h) ?_
  rw [List.forall₂_map_right_iff, List.forall₂_same]
  intro d hd
  have hx := P503.represents_exists d (h d hd)
  simp only [decodedDisk, hx, dite_true, Option.getD_some]
  exact hx.choose_spec

/-- Law of the word and all pieces of the stopped segment, from the root. -/
theorem root_law {p : ℕ} (hp : 0 < p) (w : Word) (G : List S08.Filling) :
    diskLaw p {x | (balancedTrace (diskCode x.1 x.2)).steps.map Prod.fst = w ∧
      pieces (balancedTrace (diskCode x.1 x.2)) = G} = wordMass p w * mass (children p w) G := by
  rw [← fresh_state, ← P504.StoppedFreshness_of.2.2 p hp w _ (measurableSet_singleton _)]
  congr 1
  ext x
  have hw := (P587.code_facts x.1 x.2).1
  have h := decoded_entries (balancedSegment (diskCode x.1 x.2)).fillings
    (run_segment_fillings _ _ (diskCode x.1 x.2) hw)
  change (_ ∧ _) ↔ (balancedSegment (diskCode x.1 x.2)).word = w ∧
    decodedFillings (balancedSegment (diskCode x.1 x.2)).fillings = fillingState G
  rw [P574.trace_word, pieces_trace]
  refine and_congr_right fun _ => ?_
  rw [← P504.entries_injective.eq_iff, entries_state]
  exact Eq.congr_left h.symm

/-- The run from slot `s` of `F` with the tape `c` has the word `w` and the pieces `G`. -/
def Hits (F : S08.Filling) (s : ℕ) (w : Word) (G : List S08.Filling) (c : List Bool) : Prop :=
  ∃ T, segmentFrom F s c = some T ∧ T.steps.map Prod.fst = w ∧ pieces T = G

/-- Fair mass of `Hits`, on an infinite tape. -/
def hitMass (F : S08.Filling) (s : ℕ) (w : Word) (G : List S08.Filling) : ℝ≥0∞ :=
  directionLaw {u | Hits F s w G (List.ofFn fun i : Fin (P574.loops F) => u i)}

theorem hits_iff {p : ℕ} (hp : 0 < p) (D : S03.Disk p) (s : ℕ) (w : Word)
    (G : List S08.Filling) (u : ℕ → Bool) :
    Hits ⟨p,D⟩ s w G (List.ofFn fun i : Fin (P574.loops ⟨p,D⟩) => u i) ↔
      (balancedTrace (diskCode ((reroot D s).getD D) u)).steps.map Prod.fst = w ∧
        pieces (balancedTrace (diskCode ((reroot D s).getD D) u)) = G := by
  have hr := P503.isReroot_exists D s
  have hE : reroot D s = some hr.choose := by rw [reroot, dite_eq_left hr]
  have hl : S03.diskLoops hr.choose = P574.loops ⟨p,D⟩ :=
    (P503.reroot_stats hr.choose_spec).2.1.symm
  have hc : diskCode hr.choose (fun k =>
      (List.ofFn fun i : Fin (P574.loops ⟨p,D⟩) => u i)[k]?.getD false) =
      diskCode hr.choose u := P574.code_prefix _ _ _ fun i hi => by simp [hl ▸ hi]
  unfold Hits segmentFrom
  simp only [hp.ne', ite_false, hE, Option.map_some, Option.getD_some, hc, Option.some.injEq,
    exists_eq_left']

theorem segment_law {p : ℕ} (hp : 0 < p) (s : ℕ) (w : Word) (G : List S08.Filling) :
    ∑' D : S03.Disk p, crit ⟨p,D⟩ * hitMass ⟨p,D⟩ s w G = wordMass p w * mass (children p w) G := by
  let A : Set (S03.Disk p × (ℕ → Bool)) :=
    {x | (balancedTrace (diskCode x.1 x.2)).steps.map Prod.fst = w ∧
      pieces (balancedTrace (diskCode x.1 x.2)) = G}
  have hA : MeasurableSet A := P504.code_measurable P503.DiskEncoding_of p
    (MeasurableSet.of_discrete (s := {c : DiskCode | (balancedTrace c).steps.map Prod.fst = w ∧
      pieces (balancedTrace c) = G}))
  let φ : S03.Disk p → ℝ≥0∞ := fun D => directionLaw (Prod.mk D ⁻¹' A)
  have h1 : ∀ D : S03.Disk p, hitMass ⟨p,D⟩ s w G = φ ((reroot D s).getD D) := fun D => by
    unfold hitMass
    congr 1
    ext u
    exact hits_iff hp D s w G u
  rw [← root_law hp w G]
  change _ = ((S03.criticalDisk p).prod directionLaw) A
  rw [Measure.prod_apply hA]
  change _ = ∫⁻ D, φ D ∂S03.criticalDisk p
  conv_rhs => rw [← P651.RootsFree_of.1 p s]
  rw [lintegral_map (measurable_of_countable φ) (measurable_of_countable _), lintegral_countable']
  refine tsum_congr fun D => ?_
  rw [h1, mul_comm]
  rfl

end CriticalFK.P1447
