import CriticalFK.P1991Turn

/-! P1991: **no two callers show the same first two targets** (`turns_differ`): the part of the rim between the targets 0 and 1 is a number which a tree shows, and it tells the number of the
caller. (`K13.Met` need not be measurable for this.) -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1991
open K13 S11
open S04 (lengthTurn boundaryCircle CircleLength)

variable {Λ : Measure Input} [IsFiniteMeasure Λ] {q : Kernel Input Data}

/-- The disk of the caller k with its ends. -/
def slotAt (k : ℕ) (p : ComparisonBase × (ℕ → CallerEndpoints)) : S04.DiskState × CallerEndpoints := ((p.1.quantum 0 k).disk,p.2 k)

theorem slotAt_measurable (k : ℕ) : Measurable (slotAt k) := by
  have h1 : Measurable fun p : ComparisonBase × (ℕ → CallerEndpoints) => (p.1.quantum 0 k).disk :=
    P231.measurable_disk.comp ((P227.measurable_quantum 0 k).comp measurable_fst)
  have h2 : Measurable fun p : ComparisonBase × (ℕ → CallerEndpoints) => p.2 k := (measurable_pi_apply k).comp measurable_snd
  exact h1.prodMk h2

/-- Base and ends of an exploration. -/
def seenEnds (r : Input × Data) : ComparisonBase × (ℕ → CallerEndpoints) := ((alone r.2.1).1,(alone r.2.1).2 0)

theorem firstEnds_measurable : Measurable fun w : ComparisonSample => ((w.1,w.2 0) : ComparisonBase × (ℕ → CallerEndpoints)) :=
  measurable_fst.prodMk ((measurable_pi_apply 0).comp measurable_snd)

theorem seenEnds_measurable : Measurable seenEnds := firstEnds_measurable.comp P1860.sample_measurable

/-- The turn of a slot. -/
def slotTurn (k : ℕ) (p : ComparisonBase × (ℕ → CallerEndpoints)) : ℝ := turnOf (slotAt k p).1 (slotAt k p).2

theorem slotTurn_measurable (k : ℕ) : Measurable (slotTurn k) := turnOf_measurable.comp (slotAt_measurable k)

/-- The turn of the caller k. -/
def turnAt (k : ℕ) (r : Input × Data) : ℝ := slotTurn k (seenEnds r)

theorem turnAt_measurable (k : ℕ) : Measurable (turnAt k) := (slotTurn_measurable k).comp seenEnds_measurable

theorem turnAt_eq (k : ℕ) (r : Input × Data) : turnAt k r = lengthTurn (rim r.2.1 k) (target r.2.1 k 0) (target r.2.1 k 1) := by
  unfold turnAt slotTurn turnOf; rfl

/-- The rim of the slot k is good. -/
def GoodSlot (k : ℕ) : Set (ComparisonBase × (ℕ → CallerEndpoints)) := {p | P1853.GoodRim ((slotAt k p).1.2.2 : Measure ℂ)}

theorem goodSlot_measurable (k : ℕ) : MeasurableSet (GoodSlot k) := by
  have e : {ν : FiniteMeasure ℂ | P1853.GoodRim (ν : Measure ℂ)} = {ν : FiniteMeasure ℂ | P228.CircleGood (ν : Measure ℂ)} ∩ {ν : FiniteMeasure ℂ | 0 < (ν : Measure ℂ) univ} := by
    ext ν; exact P1853.goodRim_iff ν
  have mG : MeasurableSet {ν : FiniteMeasure ℂ | P1853.GoodRim (ν : Measure ℂ)} := by
    rw [e]; exact P228.measurableSet_circleGood.inter (measurableSet_lt measurable_const P91.measurable_mass)
  exact (slotAt_measurable k).fst.snd.snd mG

/-- A fresh list avoids each independent value. -/
theorem pair_null {d d' : S04.DiskState} (h : P1853.GoodRim (d.2.2 : Measure ℂ)) (μ ν : Measure CallerEndpoints) [SFinite μ] [SFinite ν]
    (hν : ν = (seedLaw 0 (d.2.2 : Measure ℂ)).prod (densePoolLaw 0 (d.2.2 : Measure ℂ))) : (μ.prod ν) {p | turnOf d' p.1 = turnOf d p.2} = 0 := by
  have mA : MeasurableSet {p : CallerEndpoints × CallerEndpoints | turnOf d' p.1 = turnOf d p.2} :=
    measurableSet_eq_fun ((turnOf_left d').comp measurable_fst) ((turnOf_left d).comp measurable_snd)
  rw [Measure.measure_prod_null mA]
  refine ae_of_all _ fun e => ?_
  have h1 := turn_null h (turnOf d' e)
  rw [← hν] at h1
  exact measure_mono_null (fun e' he' => Eq.symm he') h1

/-- Two slots with one turn are a null event, for each base. -/
theorem slots_null {k l : ℕ} (hkl : k ≠ l) (b : ComparisonBase) :
    Measure.infinitePi (callerEndpointLaw b 0) {e | (b,e) ∈ GoodSlot k ∧ slotTurn k (b,e) = slotTurn l (b,e)} = 0 := by
  have hp : ∀ k, IsProbabilityMeasure (callerEndpointLaw b 0 k) := fun k => P227.endpointLaw_prob 0 _
  by_cases hg : P1853.GoodRim ((b.quantum 0 k).disk.2.2 : Measure ℂ)
  swap
  · exact measure_mono_null (fun e he => absurd he.1 hg) measure_empty
  have h1 := pair_null (d' := (b.quantum 0 l).disk) hg (callerEndpointLaw b 0 l) (callerEndpointLaw b 0 k) rfl
  rw [← pair_map (callerEndpointLaw b 0) (Ne.symm hkl)] at h1
  have m2 : Measurable fun e : ℕ → CallerEndpoints => (e l,e k) := (measurable_pi_apply l).prodMk (measurable_pi_apply k)
  have h2 := measure_eq_zero_iff_ae_notMem.1 h1
  have h3 := ae_of_ae_map m2.aemeasurable h2
  refine measure_eq_zero_iff_ae_notMem.2 (h3.mono fun e he h => he ?_)
  exact Eq.symm h.2

/-- **Two callers have different turns**, if one of them has a good rim. -/
theorem turns_differ (hq : IsExploration q Λ) : ∀ᵐ r ∂(Λ ⊗ₘ q), ∀ k l, k ≠ l → P1853.GoodRim (rim r.2.1 k) → turnAt k r ≠ turnAt l r := by
  have := hq.markov
  have hQ := P1860.fresh_coupling hq
  refine ae_all_iff.2 fun k => ae_all_iff.2 fun l => ?_
  by_cases hkl : k = l
  · exact ae_of_all _ fun r h => absurd hkl h
  let N : Set (ComparisonBase × (ℕ → CallerEndpoints)) := GoodSlot k ∩ {p | slotTurn k p = slotTurn l p}
  have mN : MeasurableSet N := (goodSlot_measurable k).inter (measurableSet_eq_fun (slotTurn_measurable k) (slotTurn_measurable l))
  have hk : Measurable fun b : ComparisonBase => Measure.infinitePi (callerEndpointLaw b 0) :=
    P227.measurable_infinitePi (ν := fun k b => callerEndpointLaw b 0 k)
      (fun k => P227.measurable_endpointLaw 0 (measurable_subtype_coe.comp (P231.measurable_disk.comp (P227.measurable_quantum 0 k)).snd.snd))
      fun k b => P227.endpointLaw_prob 0 _
  have h0 : ((Λ ⊗ₘ q).map fun r => alone r.2.1).map (fun w => (w.1,w.2 0)) N = 0 := by
    rw [hQ.2 0]
    have hp : ∀ b : ComparisonBase, ∀ k, IsProbabilityMeasure (callerEndpointLaw b 0 k) := fun b k => P227.endpointLaw_prob 0 _
    refine P231.bind_null (P231.measurable_pair hk fun b => inferInstance) mN (ae_of_all _ fun b => ?_)
    rw [Measure.map_apply measurable_prodMk_left mN]
    exact slots_null hkl b
  rw [Measure.map_map firstEnds_measurable P1860.sample_measurable] at h0
  have h1 : ((Λ ⊗ₘ q).map seenEnds) N = 0 := h0
  rw [Measure.map_apply seenEnds_measurable mN] at h1
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h1] with r hr _ hg he
  exact hr ⟨hg,he⟩

end CriticalFK.P1991
#print axioms CriticalFK.P1991.turns_differ
