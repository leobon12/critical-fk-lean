import CriticalFK.P286Seq
import CriticalFK.P286Chain

/-! P286, 5: one Poisson chain read at a level `T` (Mecke's formula for the object whose interval contains `T`). -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Sk04 MoT.Sk15 MoT.S15A4
open scoped ENNReal NNReal Classical

namespace CriticalFK.P286

variable {X : Type} {f : X → ℝ≥0∞} {r : RawChain X}

theorem lab_some' {n : ℕ} {p : ℝ × X} (h : r n = some p) : lab r n = p.1 := by simp [lab, h]

theorem below_eq (u : ℝ) (r : RawChain X) : below u r = pick' (fun n => lab r n < u) r := by
  funext n
  unfold below pick'
  cases h : r n with
  | none => simp
  | some p => simp only [lab_some' h]; rfl
theorem upTo_eq (u : ℝ) (r : RawChain X) : Sk04.upTo u r = pick' (fun n => lab r n ≤ u) r := by
  funext n
  unfold Sk04.upTo pick'
  cases h : r n with
  | none => simp
  | some p => simp only [lab_some' h]; rfl
theorem upTo_eq' (u : ℝ) (r : RawChain X) : CriticalFK.P286.pick' (fun n => lab r n ≤ u) r = fun n => if lab r n ≤ u then r n else none := rfl

theorem init_below (u : ℝ) (r : RawChain X) : Initial (fun n => lab r n < u) r := fun _ _ _ _ hi hj => hi.trans_le (not_lt.1 hj)
theorem init_upTo (u : ℝ) (r : RawChain X) : Initial (fun n => lab r n ≤ u) r := fun _ _ _ _ hi hj => hi.trans_lt (not_le.1 hj)

theorem tot_below (r : RawChain X) (n : ℕ) : rawTot f (below (lab r n) r) = rawPre f r n := by
  rw [below_eq]
  refine tsum_congr fun j => ?_
  rw [entry_pick]
  by_cases h : (r j).isSome
  · simp only [h, true_and]
  · have : entry f r j = 0 := by simp [entry, Option.not_isSome_iff_eq_none.1 h]
    simp [this]

/-- The part kept at `s` is read before the object whose interval contains `T ≥ s`. -/
theorem keep_below (hl : ∀ i j, (r i).isSome → (r j).isSome → lab r i = lab r j → i = j) {n : ℕ} (hn : (r n).isSome) {s T : ℝ≥0∞} (hs : s ≤ T)
    (hT : T < rawEnd f r n) : rawKeep f s r = rawKeep f s (below (lab r n) r) := by
  rw [below_eq]
  have h := init_below (lab r n) r
  funext j
  by_cases hj : (r j).isSome
  · by_cases hp : lab r j < lab r n
    · have e : rawEnd f (pick' (fun j => lab r j < lab r n) r) j = rawEnd f r j := by
        unfold rawEnd; rw [pre_in h hj hp, entry_pick, ite_eq_left hp]
      unfold rawKeep; rw [e, pick'_eq hp]
    · have h1 : ¬ rawEnd f r j ≤ s := by
        refine not_le.2 (hs.trans_lt (hT.trans_le ?_))
        rcases (not_lt.1 hp).eq_or_lt with h2 | h2
        · rw [hl n j hn hj h2]
        · exact (pre_add f hn h2).trans le_self_add
      unfold rawKeep; rw [ite_eq_right h1]; simp [pick', hp]
  · have e : r j = none := Option.not_isSome_iff_eq_none.1 hj
    have e' : pick' (fun j => lab r j < lab r n) r j = none := by unfold pick'; split_ifs; exacts [e, rfl]
    unfold rawKeep; rw [e, e']; split_ifs <;> rfl

theorem same_of_points {r s : RawChain X} (h : SamePoints r s) : SameChain r s := by
  obtain ⟨e, he⟩ := h
  exact ⟨e, fun n => by rw [he], fun n m => by rw [he, he]⟩

section
variable [MeasurableSpace X]

theorem meas_below₂ : Measurable fun q : ℝ × RawChain X => below q.1 q.2 := by
  refine measurable_pi_iff.2 fun n => ?_
  have h1 : Measurable fun q : ℝ × RawChain X => q.2 n := (measurable_pi_apply n).comp measurable_snd
  have h2 : Measurable fun q : ℝ × RawChain X => lab q.2 n := (meas_lab n).comp measurable_snd
  have e : (fun q : ℝ × RawChain X => below q.1 q.2 n) = fun q => if lab q.2 n < q.1 then q.2 n else none := by
    funext q; rw [below_eq]; rfl
  rw [e]; exact Measurable.ite (measurableSet_lt h2 measurable_fst) h1 measurable_const

theorem meas_upTo₂ : Measurable fun q : ℝ × RawChain X => Sk04.upTo q.1 q.2 := by
  refine measurable_pi_iff.2 fun n => ?_
  have h1 : Measurable fun q : ℝ × RawChain X => q.2 n := (measurable_pi_apply n).comp measurable_snd
  have h2 : Measurable fun q : ℝ × RawChain X => lab q.2 n := (meas_lab n).comp measurable_snd
  have e : (fun q : ℝ × RawChain X => Sk04.upTo q.1 q.2 n) = fun q => if lab q.2 n ≤ q.1 then q.2 n else none := by
    funext q; rw [upTo_eq]; rfl
  rw [e]; exact Measurable.ite (measurableSet_le h2 measurable_fst) h1 measurable_const
end

/-- The weight of the part before `T`: `a (T - t) ν(f > T - t)`. -/
def ovr [MeasurableSpace X] (ν : Measure X) (f : X → ℝ≥0∞) (a : ℝ≥0∞ → ℝ≥0∞) (T t : ℝ≥0∞) : ℝ≥0∞ :=
  if t < T then a (T - t) * ν {x | T - t < f x} else 0

variable [MeasurableSpace X] [StandardBorelSpace X] [Inhabited X]

/-- **One chain at a level.** -/
theorem one_chain (ν : Measure X) [SigmaFinite ν] (hf : Measurable f) {a : ℝ≥0∞ → ℝ≥0∞} (ha : Measurable a) {h : RawChain X → ℝ≥0∞}
    (hh : Measurable h) (hi : ∀ r s, SameChain r s → h r = h s) {s T : ℝ≥0∞} (hs : s ≤ T) :
    let P := poissonSeq ((volume.restrict (Ioi (0 : ℝ))).prod ν)
    ∫⁻ r, h (rawKeep f s r) * rawStrad f a T r ∂P =
      ∫⁻ u in Ioi 0, ∫⁻ r, h (rawKeep f s (Sk04.upTo u r)) * ovr ν f a T (rawTot f (Sk04.upTo u r)) ∂P := by
  intro P
  set μ := (volume.restrict (Ioi (0 : ℝ))).prod ν with hμ
  let Q₁ : RawChain X → ℝ≥0∞ := fun r => h (rawKeep f s r)
  have m1 : Measurable Q₁ := hh.comp (meas_rawKeep hf s)
  have m2 : Measurable (rawTot f : RawChain X → ℝ≥0∞) := meas_rawTot hf
  have i1 : Inv Q₁ := fun r s' hr => hi _ _ (keep_same s (same_of_points hr))
  have i2 : Inv (rawTot f : RawChain X → ℝ≥0∞) := fun r s' hr => congrArg (S13V.sumOf f) (Quotient.sound (same_of_points hr))
  let g : (ℝ≥0∞ × ℝ≥0∞) × (ℝ × X) → ℝ≥0∞ := fun q => if q.1.2 < T ∧ T < q.1.2 + f q.2.2 then q.1.1 * a (T - q.1.2) else 0
  have mf : Measurable fun q : (ℝ≥0∞ × ℝ≥0∞) × (ℝ × X) => f q.2.2 := hf.comp measurable_snd.snd
  have hg : Measurable g := Measurable.ite ((measurableSet_lt measurable_fst.snd measurable_const).inter
    (measurableSet_lt measurable_const (measurable_fst.snd.add mf))) (measurable_fst.fst.mul (ha.comp (measurable_const.sub measurable_fst.snd))) measurable_const
  have hlab := S04J0.ae_label_injective μ (f := Prod.fst) measurable_fst fun t => by
    have e : (Prod.fst ⁻¹' {t} : Set (ℝ × X)) = {t} ×ˢ univ := by ext; simp
    rw [e, hμ, Measure.prod_prod, Measure.restrict_apply (measurableSet_singleton t)]
    rw [measure_mono_null inter_subset_left (measure_singleton t), zero_mul]
  have step1 : ∫⁻ r, h (rawKeep f s r) * rawStrad f a T r ∂P = ∫⁻ r, ∑' n, (r n).elim 0 (fun p => g ((Q₁ (below p.1 r), rawTot f (below p.1 r)), p)) ∂P := by
    refine lintegral_congr_ae (hlab.mono fun r hr => ?_)
    have hl : ∀ i j, (r i).isSome → (r j).isSome → lab r i = lab r j → i = j := fun i j hi hj e => by
      obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 hi
      obtain ⟨q, hq⟩ := Option.isSome_iff_exists.1 hj
      rw [lab_some' hp, lab_some' hq] at e
      by_contra hne
      exact hne (hr i j p q hp hq e)
    dsimp only
    unfold rawStrad
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun n => ?_
    cases hn : r n with
    | none => simp
    | some p =>
      have hs' : (r n).isSome := by rw [hn]; rfl
      have e1 : lab r n = p.1 := lab_some' hn
      have e2 : rawTot f (below p.1 r) = rawPre f r n := by rw [← e1]; exact tot_below r n
      have e3 : entry f r n = f p.2 := by simp [entry, hn]
      show h (rawKeep f s r) * _ = if rawTot f (below p.1 r) < T ∧ T < rawTot f (below p.1 r) + f p.2 then
        h (rawKeep f s (below p.1 r)) * a (T - rawTot f (below p.1 r)) else 0
      rw [e2, ← e3]
      by_cases hc : rawPre f r n < T ∧ T < rawPre f r n + entry f r n
      · rw [ite_eq_left hc, ite_eq_left ⟨by simp, hc⟩, keep_below hl hs' hs hc.2, e1]
      · rw [ite_eq_right hc, ite_eq_right fun h' => hc h'.2, mul_zero]
  have mb : Measurable fun q : (ℝ × X) × RawChain X => below q.1.1 q.2 := meas_below₂.comp (measurable_fst.fst.prodMk measurable_snd)
  have mG : Measurable fun q : (ℝ × X) × RawChain X => g ((Q₁ (below q.1.1 q.2), rawTot f (below q.1.1 q.2)), q.1) :=
    hg.comp (((m1.comp mb).prodMk (m2.comp mb)).prodMk measurable_fst)
  rw [step1]
  refine (mecke_list μ m1 m2 i1 i2 hg).trans ?_
  refine (lintegral_prod _ mG.lintegral_prod_right'.aemeasurable).trans ?_
  refine lintegral_congr fun u => ?_
  have mS : AEMeasurable (Function.uncurry fun (x : X) (r : RawChain X) => g ((Q₁ (below u r), rawTot f (below u r)), (u, x))) (ν.prod (poissonSeq μ)) :=
    (mG.comp (f := fun q : X × RawChain X => ((u, q.1), q.2)) ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)).aemeasurable
  refine (lintegral_lintegral_swap mS).trans ?_
  -- at the label `u` there is no point
  have hu := S04J0.ae_points μ (p := fun p : ℝ × X => p.1 ≠ u) (by
    rw [ae_iff]
    have e : {p : ℝ × X | ¬ p.1 ≠ u} = {u} ×ˢ univ := by ext; simp
    rw [e, hμ, Measure.prod_prod, Measure.restrict_apply (measurableSet_singleton u), measure_mono_null inter_subset_left (measure_singleton u), zero_mul])
  refine lintegral_congr_ae (hu.mono fun r hr => ?_)
  have eb : below u r = Sk04.upTo u r := by
    funext n
    unfold below Sk04.upTo
    cases hn : r n with
    | none => rfl
    | some p => simp only [Option.bind_some, lt_iff_le_and_ne, hr n p hn, ne_eq, not_false_eq_true, and_true]
  show ∫⁻ x, g ((Q₁ (below u r), rawTot f (below u r)), (u, x)) ∂ν = _
  rw [eb]
  set t := rawTot f (Sk04.upTo u r)
  show ∫⁻ x, (if t < T ∧ T < t + f x then h (rawKeep f s (Sk04.upTo u r)) * a (T - t) else 0) ∂ν = _
  unfold ovr
  by_cases ht : t < T
  · have e : ∀ x, (if t < T ∧ T < t + f x then h (rawKeep f s (Sk04.upTo u r)) * a (T - t) else 0) =
        {x | T - t < f x}.indicator (fun _ => h (rawKeep f s (Sk04.upTo u r)) * a (T - t)) x := fun x => by
      have : T < t + f x ↔ T - t < f x := (ENNReal.sub_lt_iff_lt_left ht.ne_top ht.le).symm
      simp only [ht, true_and, this, indicator, mem_ofPred_eq]
    simp_rw [e]
    rw [lintegral_indicator_const (measurableSet_lt measurable_const hf), ite_eq_left ht, mul_assoc]
  · have e : ∀ x, (if t < T ∧ T < t + f x then h (rawKeep f s (Sk04.upTo u r)) * a (T - t) else 0) = 0 := fun x => ite_eq_right fun h' => ht h'.1
    simp_rw [e]
    rw [ite_eq_right ht, lintegral_zero, mul_zero]

end CriticalFK.P286
