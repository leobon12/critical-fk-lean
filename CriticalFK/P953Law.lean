import CriticalFK.P953Root
import Mathlib.Probability.Independence.InfinitePi

/-! P953: the root numbers are independent of every fixed physical word; disintegration. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped Classical ENNReal
namespace CriticalFK.P953
open I01 S48 P798

/-- Keep lane 0 only. -/
def signs (u : Seeds) : Seeds := fun q => if q.1 = 0 then u q else 0

theorem signs_measurable : Measurable signs := by
  refine measurable_pi_iff.2 fun q => ?_
  unfold signs
  split_ifs
  · exact measurable_pi_apply q
  · exact measurable_const

theorem fixedWord_signs (i t : ℕ) (D : S08.Filling) (u : Seeds) :
    fixedWord i t (D,signs u) = fixedWord i t (D,u) := by
  cases hJ : joinedDisk D.2 with
  | none => simp only [fixedWord,hJ]
  | some J =>
    simp only [fixedWord,hJ]
    exact congrArg (List.map (·.step))
      (peelTrace_congr J.sample (signs u) u (fun _ => rfl) _ _)

/-- `measurable_pi_iff` for a sigma-algebra which is not the instance. -/
theorem measurable_pi_of {Ω : Type*} (m : MeasurableSpace Ω) {ι : Type*} {f : Ω → ι → ℝ}
    (h : ∀ i, Measurable[m] fun x => f x i) : Measurable[m] f :=
  measurable_pi_iff.2 h

theorem numbers_signs_indep (key : List ℕ) :
    IndepFun (P657.numbersAt key) signs seedsLaw := by
  let _ := P657.seed_probability
  have hi : iIndepFun (fun (q : SeedKey) (u : Seeds) => u q) seedsLaw :=
    iIndepFun_infinitePi (P := fun _ : SeedKey => seedLaw) (X := fun _ => id)
      (fun _ => measurable_id)
  have hle : ∀ q : SeedKey, MeasurableSpace.comap (fun u : Seeds => u q) inferInstance ≤
      (inferInstance : MeasurableSpace Seeds) := fun q => (measurable_pi_apply q).comap_le
  have h := indep_iSup_of_disjoint hle hi
    (S := {q | q.1 ≠ 0}) (T := {q | q.1 = 0})
    (Set.disjoint_left.2 fun q h1 h2 => h1 h2)
  have hm (S : Set SeedKey) (q : SeedKey) (hq : q ∈ S) :
      Measurable[⨆ q ∈ S, MeasurableSpace.comap (fun u : Seeds => u q) inferInstance]
        (fun u : Seeds => u q) := by
    rw [measurable_iff_comap_le]
    exact le_iSup₂ (f := fun (q : SeedKey) (_ : q ∈ S) =>
      MeasurableSpace.comap (fun u : Seeds => u q) inferInstance) q hq
  rw [IndepFun_iff_Indep]
  refine indep_of_indep_of_le_right (indep_of_indep_of_le_left h ?_) ?_
  · rw [← measurable_iff_comap_le]
    refine Measurable.prodMk (hm _ (1,key,0) ?_)
      (measurable_pi_of _ fun j => hm _ (2,key,j) ?_)
    · simp
    · simp
  · rw [← measurable_iff_comap_le]
    refine measurable_pi_of _ fun q => ?_
    unfold signs
    split_ifs with hq
    · exact hm _ q hq
    · exact measurable_const

theorem fibre {k : ℕ} (hk : 0 < k) (D : S03.Disk k) (i t : ℕ) {B : Set Numbers}
    (hB : MeasurableSet B) (l : List F14.Step) :
    seedsLaw {u | rootNumbers (⟨k,D⟩,u) ∈ B ∧ fixedWord i t (⟨k,D⟩,u) = l} =
      numbersLaw B * seedsLaw {u | fixedWord i t (⟨k,D⟩,u) = l} := by
  obtain ⟨J,hJ,-⟩ := joinedDisk_spec D (P481.CapSphere_of ⟨k,D⟩ hk).1
  have hr (u) : rootNumbers (⟨k,D⟩,u) = P657.numbersAt J.interior.key u := by
    simp only [rootNumbers,hJ]; rfl
  have hW : MeasurableSet {u : Seeds | fixedWord i t (⟨k,D⟩,u) = l} :=
    ((fixedWord_measurable i t).comp (measurable_const.prodMk measurable_id))
      (measurableSet_singleton l)
  have h := (numbers_signs_indep J.interior.key).measure_inter_preimage_eq_mul _ _ hB hW
  have hs : signs ⁻¹' {u : Seeds | fixedWord i t (⟨k,D⟩,u) = l} =
      {u : Seeds | fixedWord i t (⟨k,D⟩,u) = l} := by
    ext u
    simp only [mem_preimage,mem_ofPred_eq,fixedWord_signs]
  rw [hs,← Measure.map_apply (P657.numbersAt_measurable _) hB,P657.numbersAt_law] at h
  simp only [hr]
  exact h

theorem fanLaw_apply (k : ℕ) {E : Set FanInput} (hE : MeasurableSet E) :
    fanLaw k E = ∫⁻ D : S03.Disk k, seedsLaw {u | ((⟨k,D⟩ : S08.Filling),u) ∈ E}
      ∂S03.criticalDisk k := by
  let _ := P657.seeds_probability
  rw [fanLaw,Measure.prod_apply hE,
    lintegral_map (measurable_measure_prodMk_left hE) (measurable_of_countable _)]
  rfl

/-- The complete numbers are independent of a word along a fixed route. -/
theorem numbers_word {k : ℕ} (hk : 0 < k) (i t : ℕ) {B : Set Numbers}
    (hB : MeasurableSet B) (l : List F14.Step) :
    fanLaw k {x | rootNumbers x ∈ B ∧ fixedWord i t x = l} =
      numbersLaw B * ((fanLaw k).map (fixedWord i t)) {l} := by
  have hW : MeasurableSet {x | fixedWord i t x = l} :=
    fixedWord_measurable i t (measurableSet_singleton l)
  rw [Measure.map_apply (fixedWord_measurable i t) (measurableSet_singleton l)]
  change _ = numbersLaw B * fanLaw k {x | fixedWord i t x = l}
  have hE : MeasurableSet {x | rootNumbers x ∈ B ∧ fixedWord i t x = l} :=
    (P657.rootNumbers_measurable hB).inter hW
  rw [fanLaw_apply k hE,fanLaw_apply k hW,
    ← lintegral_const_mul _ (measurable_of_countable _)]
  exact lintegral_congr fun D => fibre hk D i t hB l

theorem perimeter_ae (k : ℕ) : ∀ᵐ x ∂fanLaw k, x.1.1 = k := by
  have hm : MeasurableSet {x : FanInput | ¬ x.1.1 = k} :=
    measurable_fst (t := {D : S08.Filling | ¬ D.1 = k}) .of_discrete
  rw [ae_iff,fanLaw_apply k hm]
  simp

theorem record_ae {k : ℕ} (hk : 2 ≤ k) (w) (hw : P657.ValidWindow k w)
    (hg : ∀ᵐ z ∂numbersLaw, GoodNumbers k w z) :
    ∀ᵐ x ∂fanLaw k, (rootRecord w x).1 = numberSplit k w (rootNumbers x) ∧
      (rootRecord w x).2.1 = fixedWord (sourceSlot k w (rootNumbers x))
        (firstSlot k w (rootNumbers x)) x := by
  have hl : (fanLaw k).map rootNumbers = numbersLaw := P657.rootNumbers_law (by omega)
  rw [← hl] at hg
  filter_upwards [perimeter_ae k,
    ae_of_ae_map P657.rootNumbers_measurable.aemeasurable hg] with x hx hx'
  obtain ⟨D,u⟩ := x
  obtain rfl : D.1 = k := hx
  exact rootRecord_good D (by omega) u w hw hx'

theorem Gap2_of : CriticalFK.P798.Gap2 := by
  intro k hk w hw hg A b l hA
  have hr := record_ae hk w hw hg
  have hC := numberCell_measurable k w hA b
  constructor
  · rw [← show (fanLaw k).map rootNumbers = numbersLaw from P657.rootNumbers_law (by omega),
      Measure.map_apply P657.rootNumbers_measurable hC]
    apply measure_congr
    filter_upwards [hr] with x hx
    apply propext
    change (rootNumbers x ∈ A ∧ (rootRecord w x).1 = b) ↔
      (rootNumbers x ∈ A ∧ numberSplit k w (rootNumbers x) = b)
    rw [hx.1]
  · let g : Numbers → ℕ × ℕ := fun z => (sourceSlot k w z,firstSlot k w z)
    have hgm : Measurable g := (sourceSlot_measurable k w).prodMk (firstSlot_measurable k w)
    let B : ℕ × ℕ → Set Numbers := fun p => g ⁻¹' {p} ∩ numberCell k w A b
    have hB (p) : MeasurableSet (B p) := (hgm (measurableSet_singleton p)).inter hC
    let E : ℕ × ℕ → Set FanInput := fun p => {x | rootNumbers x ∈ B p ∧ fixedWord p.1 p.2 x = l}
    have hE (p) : MeasurableSet (E p) := (P657.rootNumbers_measurable (hB p)).inter
      (fixedWord_measurable p.1 p.2 (measurableSet_singleton l))
    have hd : Pairwise (Function.onFun Disjoint E) := by
      intro p q hpq
      refine Set.disjoint_left.2 fun x h1 h2 => hpq ?_
      exact (show g (rootNumbers x) = p from h1.1.1).symm.trans h2.1.1
    calc
      _ = fanLaw k (⋃ p, E p) := by
        apply measure_congr
        filter_upwards [hr] with x hx
        apply propext
        rw [hx.1,hx.2,mem_iUnion]
        constructor
        · rintro ⟨h1,h2,h3⟩
          exact ⟨g (rootNumbers x),⟨rfl,h1,h2⟩,h3⟩
        · rintro ⟨p,⟨h1,h2,h3⟩,h4⟩
          obtain rfl : g (rootNumbers x) = p := h1
          exact ⟨h2,h3,h4⟩
      _ = ∑' p : ℕ × ℕ, ((fanLaw k).map (fixedWord p.1 p.2)) {l} * numbersLaw (B p) := by
        rw [measure_iUnion hd hE]
        exact tsum_congr fun p => (numbers_word (by omega) p.1 p.2 (hB p) l).trans (mul_comm _ _)
      _ = ∫⁻ p, ((fanLaw k).map (fixedWord p.1 p.2)) {l}
            ∂((numbersLaw.restrict (numberCell k w A b)).map g) := by
        rw [lintegral_countable']
        refine tsum_congr fun p => ?_
        rw [Measure.map_apply hgm (measurableSet_singleton p),
          Measure.restrict_apply (hgm (measurableSet_singleton p))]
      _ = _ := lintegral_map (measurable_of_countable _) hgm

end CriticalFK.P953

#print axioms CriticalFK.P953.Gap2_of
