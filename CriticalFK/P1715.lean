import CriticalFK.P1715Keys
import CriticalFK.P1664Plan
import CriticalFK.P1662Disk
import CriticalFK.P660MixedLaw

/-! P1715: `P1664.Gap3`, from the fan of one disk to the freely mixed pair. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal
namespace CriticalFK.P1715
open I01 S03 S48 P659 P1664 P564

theorem sections_measurable {A B : Type*} [MeasurableSpace A] [Countable A] [MeasurableSingletonClass A]
    [MeasurableSpace B] {T : Set (A × B)} (h : ∀ a, MeasurableSet {b | (a, b) ∈ T}) : MeasurableSet T := by
  have e : T = ⋃ a, ({a} : Set A) ×ˢ {b | (a, b) ∈ T} := by
    ext ⟨a, b⟩; simp
  rw [e]
  exact .iUnion fun a => (measurableSet_singleton a).prod (h a)

theorem fanHit_measurable (fs : List Rule) (sp : Spot) (C : S08.Filling) :
    MeasurableSet (fanHit none fs sp C) := by
  refine sections_measurable fun D => ?_
  cases hJ : joinedDisk D.2 with
  | none =>
    convert MeasurableSet.empty using 1
    refine eq_empty_of_forall_notMem ?_
    rintro u ⟨J, h, -⟩
    exact absurd (hJ.symm.trans h) (by simp)
  | some J =>
    have h1 : Measurable (β := Option (EmbeddedDisk (ST1.representative J.sample.1))) fun u : Seeds =>
        found (seeded J u) (startCaller J u none) fs sp :=
      measurable_varying (B := Option (EmbeddedDisk (ST1.representative J.sample.1)))
        (f := fun (u : Seeds) (d : FanCaller (ST1.representative J.sample.1)) =>
          found (k := J.index) (J.sample, u) d fs sp)
        (found_measurable J.sample fs sp) (freshCaller_measurable J.sample J.interior true)
    have h2 : MeasurableSet {o : Option (EmbeddedDisk (ST1.representative J.sample.1)) |
        ∃ E, o = some E ∧ E.filling = C} := .of_discrete
    convert h1 h2 using 1
    ext u
    constructor
    · rintro ⟨J', h, E, hE, hC⟩
      obtain rfl := Option.some.inj (hJ.symm.trans h)
      exact ⟨E, hE, hC⟩
    · rintro ⟨E, hE, hC⟩
      exact ⟨J, hJ, E, hE, hC⟩

/-- The event of a spot of the side `s`, in code and tapes. -/
def codeHit (s : Bool) (fs : ℕ → List Rule) (sp : ℕ → Spot) (C : S08.Filling) :
    Set (P191.CutCode × (Bool → Seeds)) :=
  {z | 0 < (codeDisk z.1 s).1 ∧
    ((codeDisk z.1 s, z.2 s) : FanInput) ∈ fanHit none (fs z.1.1.1) (sp z.1.1.1) C}

theorem codeHit_measurable (s : Bool) (fs : ℕ → List Rule) (sp : ℕ → Spot) (C : S08.Filling) :
    MeasurableSet (codeHit s fs sp C) := by
  refine sections_measurable fun c => ?_
  by_cases hc : 0 < (codeDisk c s).1
  · have h := (measurable_prodMk_left (x := codeDisk c s) (fanHit_measurable (fs c.1.1) (sp c.1.1) C))
    convert (measurable_pi_apply s : Measurable fun u : Bool → Seeds => u s) h using 1
    ext u
    exact ⟨fun h => h.2, fun h => ⟨hc, h⟩⟩
  · convert MeasurableSet.empty using 1
    exact eq_empty_of_forall_notMem fun u h => hc h.1

theorem dense_pair {P : ℝ} (hP : 0 < P) : ∀ᵐ x ∂pairLaw P, P657.DenseSeeds x.2.1.2 := by
  have p1 : IsProbabilityMeasure seedsLaw := seeds_probability
  have p2 : IsProbabilityMeasure (mixedCode P) := mixedCode_probability P660.ring_law hP
  have hm : Measurable fun x : PalmSample => x.2.1.2 := by
    refine measurable_pi_iff.mpr fun q => ?_
    exact readSeed_measurable (fun _ _ _ => q)
  have h := pairLaw_independent P660.ring_law hP (fun x : PalmSample => x.2.1.2) hm seedsLaw
    (fun k y t => Measure.map_id)
  have h1 : ∀ᵐ z ∂(pairLaw P).map (fun x : PalmSample => (readCode x, x.2.1.2)), P657.DenseSeeds z.2 := by
    rw [h]
    exact Measure.quasiMeasurePreserving_snd.ae P1662.dense_ae
  exact ae_of_ae_map (readCode_measurable.prodMk hm).aemeasurable h1

theorem dense_tapes {P : ℝ} (hP : 0 < P) (s : Bool) :
    ∀ᵐ x ∂pairLaw P, P657.DenseSeeds (tapes P660.ring_law x s) := by
  have p1 : IsProbabilityMeasure seedsLaw := seeds_probability
  have p2 : IsProbabilityMeasure (mixedCode P) := mixedCode_probability P660.ring_law hP
  have h1 : ∀ᵐ z ∂(pairLaw P).map (fun x : PalmSample => (readCode x, tapes P660.ring_law x)),
      P657.DenseSeeds (z.2 s) := by
    rw [code_tapes_law P660.ring_law hP]
    exact Measure.quasiMeasurePreserving_snd.ae
      ((measurePreserving_eval (fun _ : Bool => seedsLaw) s).quasiMeasurePreserving.ae P1662.dense_ae)
  exact ae_of_ae_map (readCode_measurable.prodMk (tapes_measurable _)).aemeasurable h1

/-- From the pair to code and tapes. -/
theorem pair_le {P : ℝ} (hP : 0 < P) (s : Bool) (fs : ℕ → List Rule) (sp : ℕ → Spot) {C : S08.Filling}
    (hC : 0 < C.1) : pairLaw P {x | ∃ D, palmFound x s fs sp = some D ∧ D.filling = C} ≤
      (mixedCode P).prod (Measure.pi fun _ : Bool => seedsLaw) (codeHit s fs sp C) := by
  rw [← code_tapes_law P660.ring_law hP, Measure.map_apply
    (readCode_measurable.prodMk (tapes_measurable _)) (codeHit_measurable s fs sp C)]
  have hbit : ∀ᵐ x ∂pairLaw P, x.2.2.2 = false := ae_iff.2 (bit_null P)
  refine measure_mono_ae ?_
  filter_upwards [hbit, dense_pair hP, dense_tapes hP s] with x ht hx hy
  rintro ⟨D, hD, hDC⟩
  have hp : 0 < (codeDisk (readCode x) s).1 := by
    by_contra h0
    have := zero_side P660.ring_law ht s (by omega) fs sp hD
    rw [hDC] at this
    omega
  refine ⟨hp, ?_⟩
  have h := (keys_good P660.ring_law x.1 x.2.1.1.1 x.2.2).2.2 ht x.2.1.1 rfl x.2.1.2 s hp hx hy fs sp C
    ⟨D, hD, hDC⟩
  change ((codeDisk (readCode x) s, tapes P660.ring_law x s) : FanInput) ∈ fanHit none (fs (palmBlue x)) (sp (palmBlue x)) C at h
  rw [blue_eq P660.ring_law ht] at h
  exact h

def sideOf (s : Bool) (p : ℕ × ℕ) : ℕ := if s then p.2 else p.1

/-- One side of the cell is the input of one fan. -/
theorem cell_side (s : Bool) (p : ℕ × ℕ) :
    (P660.cellLaw p).map (fun z => ((codeDisk z.1 s, z.2 s) : FanInput)) = fanLaw (sideOf s p) := by
  have p1 : IsProbabilityMeasure seedsLaw := seeds_probability
  have p2 : IsProbabilityMeasure ((ringFillings p.1 p.2).map
      (@Sigma.mk (ℕ × ℕ) (fun p => RingWord p.1 p.2 × (Disk p.1 × Disk p.2)) p)) :=
    (Measure.isProbabilityMeasure_map_iff (P660.measurable_cellMk p).aemeasurable).2 inferInstance
  have h1 : Measurable fun c : P191.CutCode => codeDisk c s := measurable_of_countable _
  have h2 : Measurable fun u : Bool → Seeds => u s := measurable_pi_apply s
  have h3 : (Measure.pi fun _ : Bool => seedsLaw).map (fun u : Bool → Seeds => u s) = seedsLaw :=
    (measurePreserving_eval (fun _ : Bool => seedsLaw) s).map_eq
  have h4 : ((ringFillings p.1 p.2).map (@Sigma.mk (ℕ × ℕ) (fun p => RingWord p.1 p.2 × (Disk p.1 × Disk p.2)) p)).map
      (fun c : P191.CutCode => codeDisk c s) =
      (criticalDisk (sideOf s p)).map (Sigma.mk (sideOf s p) : Disk (sideOf s p) → S08.Filling) := by
    rw [Measure.map_map h1 (P660.measurable_cellMk p)]
    obtain ⟨k, l⟩ := p
    have q1 : IsProbabilityMeasure (ringWordLaw k l) := (P660.ring_law.2.2.2 k l).1
    cases s with
    | false =>
      have e : (criticalDisk k) = (ringFillings k l).map (fun q => q.2.1) := by
        rw [show (fun q : RingWord k l × (Disk k × Disk l) => q.2.1) = Prod.fst ∘ Prod.snd from rfl,
          ← Measure.map_map measurable_fst measurable_snd, ringFillings, Measure.map_snd_prod, measure_univ,
          one_smul, independentDisks, Measure.map_fst_prod, measure_univ, one_smul]
      change _ = (criticalDisk k).map (Sigma.mk k : Disk k → S08.Filling)
      rw [e, Measure.map_map (measurable_of_countable _) (measurable_snd.fst)]
      rfl
    | true =>
      have e : (criticalDisk l) = (ringFillings k l).map (fun q => q.2.2) := by
        rw [show (fun q : RingWord k l × (Disk k × Disk l) => q.2.2) = Prod.snd ∘ Prod.snd from rfl,
          ← Measure.map_map measurable_snd measurable_snd, ringFillings, Measure.map_snd_prod, measure_univ,
          one_smul, independentDisks, Measure.map_snd_prod, measure_univ, one_smul]
      change _ = (criticalDisk l).map (Sigma.mk l : Disk l → S08.Filling)
      rw [e, Measure.map_map (measurable_of_countable _) (measurable_snd.snd)]
      rfl
  have h5 := Measure.map_prod_map ((ringFillings p.1 p.2).map
      (@Sigma.mk (ℕ × ℕ) (fun p => RingWord p.1 p.2 × (Disk p.1 × Disk p.2)) p))
      (Measure.pi fun _ : Bool => seedsLaw) h1 h2
  rw [h3, h4] at h5
  exact h5.symm

theorem cell_index (p : ℕ × ℕ) : ∀ᵐ z ∂P660.cellLaw p, z.1.1 = p := by
  refine Measure.quasiMeasurePreserving_fst.ae (p := fun c : P191.CutCode => c.1 = p) ?_
  rw [ae_map_iff (P660.measurable_cellMk p).aemeasurable .of_discrete]
  exact .of_forall fun _ => rfl

theorem cell_le (s : Bool) (fs : ℕ → List Rule) (sp : ℕ → Spot) (C : S08.Filling) (p : ℕ × ℕ) :
    P660.cellLaw p (codeHit s fs sp C) ≤
      if 0 < sideOf s p then fanLaw (sideOf s p) (fanHit none (fs p.1) (sp p.1) C) else 0 := by
  have hs : ∀ z : P191.CutCode × (Bool → Seeds), z.1.1 = p → (codeDisk z.1 s).1 = sideOf s p := by
    rintro z rfl; cases s <;> rfl
  split_ifs with hp
  · have hm : Measurable fun z : P191.CutCode × (Bool → Seeds) => ((codeDisk z.1 s, z.2 s) : FanInput) :=
      ((measurable_of_countable fun c : P191.CutCode => codeDisk c s).comp measurable_fst).prodMk
        ((measurable_pi_apply s).comp measurable_snd)
    rw [← cell_side s p, Measure.map_apply hm (fanHit_measurable _ _ C)]
    refine measure_mono_ae ?_
    filter_upwards [cell_index p] with z hz h
    have h2 := h.2
    rw [hz] at h2
    exact h2
  · refine le_of_eq (measure_mono_null (t := {z | ¬ z.1.1 = p}) (fun z h hz => hp ?_) (ae_iff.1 (cell_index p)))
    rw [← hs z hz]
    exact h.1

/-- **`P1664.Gap3`**: every spot of the freely mixed pair. -/
theorem Gap3_of : CriticalFK.P1664.Gap3 := by
  intro hF P hP s fs sp hl
  have h0 : ∀ p : ℕ × ℕ, ∃ q : ℕ → ℝ≥0∞, ∑' n, q n ≤ 1 ∧ ∀ C : S08.Filling, 0 < C.1 →
      P660.cellLaw p (codeHit s fs sp C) ≤ q C.1 * P480.crit C.1 {C} := by
    intro p
    by_cases hp : 0 < sideOf s p
    · obtain ⟨q, h1, h2⟩ := hF (sideOf s p) hp none (fun _ h => by cases h) (fs p.1) (sp p.1) (hl p.1)
      refine ⟨q, h1, fun C hC => (cell_le s fs sp C p).trans ?_⟩
      rw [ite_eq_left hp]
      exact h2 C hC
    · refine ⟨fun _ => 0, by simp, fun C _ => (cell_le s fs sp C p).trans ?_⟩
      rw [ite_eq_right hp]
      exact zero_le
  choose q hq1 hq2 using h0
  have hν := P660.index_prob hP
  set ν := S09.normalizedFinite (P660.indexLaw P)
  have h1 : ∑' p, ν {p} = 1 := by
    have h := lintegral_countable' (μ := ν) (fun _ : ℕ × ℕ => 1)
    simpa using h.symm
  refine ⟨fun n => ∑' p, ν {p} * q p n, ?_, fun C hC => ?_⟩
  · rw [ENNReal.tsum_comm]
    simp only [ENNReal.tsum_mul_left]
    calc ∑' p, ν {p} * ∑' n, q p n ≤ ∑' p, ν {p} * 1 := by gcongr with p; exact hq1 p
      _ = 1 := by simp [h1]
  · refine (pair_le hP s fs sp hC).trans ?_
    rw [P660.mixed_eq, Measure.bind_apply (codeHit_measurable s fs sp C) (Measurable.of_discrete).aemeasurable,
      lintegral_countable', ← ENNReal.tsum_mul_right]
    refine ENNReal.tsum_le_tsum fun p => ?_
    rw [mul_comm, mul_assoc]
    gcongr
    exact hq2 p C hC

end CriticalFK.P1715

#print axioms CriticalFK.P1715.Gap3_of
