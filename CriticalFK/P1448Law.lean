import CriticalFK.P1448Run
import CriticalFK.P651Finite
import CriticalFK.P574Tape
import CriticalFK.P509Laws

/-! P1448: the law of the augmented word of one critical disk explored from any slot with finite
private tapes. It does not see the slot nor the lengths of the tapes. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal
namespace CriticalFK.P1448
open I01 F14 S19 P573 P574

instance raw_word_probability (n : ℕ) :
    IsProbabilityMeasure (S08.rawWordLaw S03.cStar S03.f S03.gTilde n) := by
  unfold S08.rawWordLaw; infer_instance

/-- Coins and continuation of finite lengths. -/
abbrev Tape (n L : ℕ) := (Fin n → Bool) × (Fin L → S08.RawMove)
def tapeOf (n L : ℕ) : Measure (Tape n L) :=
  (Measure.pi fun _ : Fin n => I01.coinLaw).prod (S08.rawWordLaw S03.cStar S03.f S03.gTilde L)
instance (n L : ℕ) : IsProbabilityMeasure (tapeOf n L) := by unfold tapeOf; infer_instance

lemma pi_prefix {X : Type*} [MeasurableSpace X] (ρ : Measure X) [IsProbabilityMeasure ρ]
    {m n : ℕ} (h : m ≤ n) :
    (Measure.pi fun _ : Fin n => ρ).map (fun c (j : Fin m) => c (Fin.castLE h j)) =
      Measure.pi fun _ : Fin m => ρ := by
  rw [← Measure.infinitePi_eq_pi, ← Measure.infinitePi_eq_pi]
  exact iid_comp ρ (Fin.castLE_injective h)

lemma direction_prefix (n : ℕ) :
    directionLaw.map (fun u (i : Fin n) => u i) = Measure.pi fun _ : Fin n => I01.coinLaw := by
  rw [← Measure.infinitePi_eq_pi]
  exact iid_comp I01.coinLaw Fin.val_injective

lemma tape_prefix {m n K L : ℕ} (h : m ≤ n) (h' : K ≤ L) :
    (tapeOf n L).map (Prod.map (fun c (j : Fin m) => c (Fin.castLE h j))
      (fun c (j : Fin K) => c (Fin.castLE h' j))) = tapeOf m K := by
  unfold tapeOf S08.rawWordLaw
  rw [← Measure.map_prod_map _ _ (by fun_prop) (by fun_prop), pi_prefix, pi_prefix]

/-- Augmented word with finite tapes. -/
def wordOf (F : S08.Filling) (i : ℕ) {n L : ℕ} (z : Tape n L) : List S08.RawMove :=
  augment F i (List.ofFn z.1) (List.ofFn z.2)

/-- Law of the augmented word, tapes of exactly the needed length. -/
def runMass (F : S08.Filling) (i : ℕ) (w : List S08.RawMove) : ℝ≥0∞ :=
  tapeOf (loops F) (segmentBudget F.1) {z | wordOf F i z = w}

/-- Longer tapes give the same law. -/
theorem long_tape (F : S08.Filling) (i : ℕ) (w : List S08.RawMove) {n L : ℕ}
    (hn : loops F ≤ n) (hL : segmentBudget F.1 ≤ L) :
    tapeOf n L {z | wordOf F i z = w} = runMass F i w := by
  rw [runMass, ← tape_prefix hn hL, Measure.map_apply (measurable_of_countable _) .of_discrete]
  congr 1
  ext z
  simp only [mem_ofPred_eq, mem_preimage]
  rw [show wordOf F i z = wordOf F i (Prod.map (fun c (j : Fin (loops F)) => c (Fin.castLE hn j))
      (fun c (j : Fin (segmentBudget F.1)) => c (Fin.castLE hL j)) z) from ?_]
  refine augment_congr F i (fun j hj => ?_) fun j hj => ?_
  · simp [hj, hj.trans_le hn]
  · simp [hj, hj.trans_le hL]

/-- The balanced word of a disk with finite tapes. -/
def balancedOf {q : ℕ} (E : S03.Disk q) {n L : ℕ} (z : Tape n L) : List S08.RawMove :=
  List.ofFn fun j : Fin (segmentBudget q) =>
    FiniteBalancedSample.increment ⟨q, (E, List.ofFn z.1), List.ofFn z.2⟩ j

theorem word_reroot {q i : ℕ} (hq : q ≠ 0) {D E : S03.Disk q} (h : reroot D i = some E)
    {n L : ℕ} (z : Tape n L) : wordOf ⟨q,D⟩ i z = balancedOf E z := by
  let y : FiniteBalancedSample := ⟨q, (E, List.ofFn z.1), List.ofFn z.2⟩
  have hT : segmentFrom ⟨q,D⟩ i (List.ofFn z.1) = some (balancedTrace y.code) := by
    unfold segmentFrom
    rw [ite_eq_right hq, h]
    rfl
  have hw : (balancedTrace y.code).steps.map Prod.fst = y.word := main_word y
  have hl : (balancedTrace y.code).steps.length = y.word.length := by
    simpa using congrArg List.length hw
  unfold wordOf augment balancedOf
  rw [hT]
  refine List.ext_getElem (by simp) fun j h1 h2 => ?_
  simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
  change _ = y.increment j
  unfold HelperRun.increment FiniteBalancedSample.increment
  dsimp only
  have hj : y.word[j]? = (balancedTrace y.code).steps[j]?.map Prod.fst := by
    rw [← hw, List.getElem?_map]
  rw [hj, hl]
  cases (balancedTrace y.code).steps[j]? <;> rfl

theorem balanced_mass (q : ℕ) (w : List S08.RawMove) : balancedWordLaw q {w} =
    ∫⁻ E, tapeOf (S03.diskLoops E) (segmentBudget q) {z | balancedOf E z = w}
      ∂S03.criticalDisk q := by
  have hm := P509.read_measurable q
  rw [balancedWordLaw, Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _),
    P509.law_eq, Measure.map_apply hm .of_discrete]
  set A := (fun z : FiniteBalancedSample => List.ofFn fun i : Fin (segmentBudget q) =>
    z.increment i) ⁻¹' {w}
  have hA : MeasurableSet (P509.readSample q ⁻¹' A) := hm .of_discrete
  have : IsProbabilityMeasure directionLaw := P504.direction_probability
  rw [diskLaw, ← (measurePreserving_prodAssoc _ _ _).symm.measure_preimage hA.nullMeasurableSet,
    Measure.prod_apply ((MeasurableEquiv.measurable _) hA)]
  refine lintegral_congr fun E => ?_
  have hr : Measurable fun u : ℕ → Bool => fun i : Fin (S03.diskLoops E) => u i := by fun_prop
  have ht : tapeOf (S03.diskLoops E) (segmentBudget q) =
      (directionLaw.prod (S08.rawWordLaw S03.cStar S03.f S03.gTilde (segmentBudget q))).map
        (Prod.map (fun u (i : Fin (S03.diskLoops E)) => u i) id) := by
    rw [← Measure.map_prod_map _ _ hr measurable_id, direction_prefix, Measure.map_id]
    rfl
  rw [ht, Measure.map_apply (hr.prodMap measurable_id) .of_discrete]
  rfl

/-- **The root is not seen.** -/
theorem run_average {q : ℕ} (hq : q ≠ 0) (i : ℕ) (w : List S08.RawMove) :
    ∫⁻ D, runMass ⟨q,D⟩ i w ∂S03.criticalDisk q = balancedWordLaw q {w} := by
  have hre : (S03.criticalDisk q).map (fun D => (reroot D i).getD D) = S03.criticalDisk q :=
    P651.boltzmann_reroot q i _
  rw [balanced_mass]
  conv_rhs => rw [← hre]
  rw [lintegral_map (measurable_of_countable _) (measurable_of_countable _)]
  refine lintegral_congr fun D => ?_
  have hr := P503.isReroot_exists D i
  have h1 : reroot D i = some hr.choose := by simp only [reroot, hr, dite_true]
  have h2 : S03.diskLoops D = S03.diskLoops hr.choose :=
    (P503.reroot_stats hr.choose_spec).2.1
  rw [h1, Option.getD_some, ← h2]
  unfold runMass
  simp only [word_reroot hq h1]
  rfl

end CriticalFK.P1448
