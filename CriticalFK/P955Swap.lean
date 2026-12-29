import CriticalFK.P842Construction
import CriticalFK.P480Tape

/-! P955: exchanging the coordinates copied into the children with the auxiliary ones. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal
namespace CriticalFK.P955
open I01 P842

abbrev Slots := ℕ × SeedKey
abbrev Total := Option ℕ × SeedKey

instance : IsProbabilityMeasure seedLaw := P657.seed_probability

def total : Measure (Total → ℝ) := Measure.infinitePi fun _ => seedLaw
def parts (ω : Total → ℝ) : Seeds × Tapes := (fun r => ω (none,r),fun i q => ω (some i,q))

theorem parts_measurable : Measurable parts :=
  (measurable_pi_iff.2 fun _ => measurable_pi_apply _).prodMk
    (measurable_pi_iff.2 fun _ => measurable_pi_iff.2 fun _ => measurable_pi_apply _)

theorem parts_law : total.map parts = seedsLaw.prod tapesLaw := by
  have h1 : total.map (MeasurableEquiv.curry (Option ℕ) SeedKey ℝ) =
      Measure.infinitePi fun _ : Option ℕ => seedsLaw :=
    Measure.infinitePi_map_curry fun (_ : Option ℕ) (_ : SeedKey) => seedLaw
  have h2 := P480.split_none (κ := ℕ) seedsLaw
  rw [← h1,Measure.map_map] at h2
  · exact h2
  · exact (measurable_pi_apply none).prodMk (measurable_pi_iff.2 fun k => measurable_pi_apply _)
  · exact MeasurableEquiv.measurable _

/-- Copied coordinates where the key map is defined, auxiliary ones elsewhere. -/
def mix (g : Slots → Option SeedKey) (p : Seeds × Tapes) : Tapes := fun i q =>
  match g (i,q) with
  | none => p.2 i q
  | some r => p.1 r

theorem mix_measurable (g : Slots → Option SeedKey) : Measurable (mix g) := by
  refine measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun q => ?_
  unfold mix
  cases g (i,q) with
  | none => exact (measurable_pi_apply q).comp ((measurable_pi_apply i).comp measurable_snd)
  | some r => exact (measurable_pi_apply r).comp measurable_fst

def swap (g : Slots → Option SeedKey) : Total → Total
  | (none,r) => if h : ∃ a, g a = some r then (some h.choose.1,h.choose.2) else (none,r)
  | (some i,q) => match g (i,q) with
    | none => (some i,q)
    | some r => (none,r)

variable {g : Slots → Option SeedKey}

theorem swap_some {i q r} (h : g (i,q) = some r) : swap g (some i,q) = (none,r) := by
  simp only [swap,h]
theorem swap_free {i q} (h : g (i,q) = none) : swap g (some i,q) = (some i,q) := by
  simp only [swap,h]
theorem swap_out {r} (h : ∀ a, g a ≠ some r) : swap g (none,r) = (none,r) := by
  simp only [swap,dite_eq_right (not_exists.2 h)]
theorem swap_in (hg : ∀ a b r, g a = some r → g b = some r → a = b)
    {i q r} (h : g (i,q) = some r) : swap g (none,r) = (some i,q) := by
  have hex : ∃ a, g a = some r := ⟨_,h⟩
  simp only [swap,dite_eq_left hex,hg _ _ _ hex.choose_spec h]

theorem swap_swap (hg : ∀ a b r, g a = some r → g b = some r → a = b) (x : Total) :
    swap g (swap g x) = x := by
  rcases x with ⟨_ | i,q⟩
  · by_cases h : ∃ a, g a = some q
    · obtain ⟨⟨i,p⟩,ha⟩ := h
      rw [swap_in hg ha,swap_some ha]
    · rw [swap_out (not_exists.1 h),swap_out (not_exists.1 h)]
  · cases h : g (i,q) with
    | none => rw [swap_free h,swap_free h]
    | some r => rw [swap_some h,swap_in hg h]

/-- An event which does not read the copied coordinates is independent of them. -/
theorem swap_law (hg : ∀ a b r, g a = some r → g b = some r → a = b)
    {A : Set Seeds} (hA : MeasurableSet A) {B : Set Tapes} (hB : MeasurableSet B)
    (hs : ∀ u u' : Seeds, (∀ r, (∀ a, g a ≠ some r) → u r = u' r) → (u ∈ A ↔ u' ∈ A)) :
    (seedsLaw.prod tapesLaw) {p | p.1 ∈ A ∧ mix g p ∈ B} = seedsLaw A * tapesLaw B := by
  have hm : MeasurableSet {p : Seeds × Tapes | p.1 ∈ A ∧ mix g p ∈ B} :=
    (measurable_fst hA).inter (mix_measurable g hB)
  have hr : total.map (fun ω x => ω (swap g x)) = total :=
    P348.infinitePi_reindex seedLaw (Function.LeftInverse.injective (swap_swap hg))
  have hrm : Measurable (fun (ω : Total → ℝ) x => ω (swap g x)) :=
    measurable_pi_iff.2 fun _ => measurable_pi_apply _
  have he : parts ⁻¹' {p | p.1 ∈ A ∧ mix g p ∈ B} =
      (fun (ω : Total → ℝ) x => ω (swap g x)) ⁻¹' (parts ⁻¹' (A ×ˢ B)) := by
    ext ω
    have h1 : (parts ω).1 ∈ A ↔ (parts fun x => ω (swap g x)).1 ∈ A :=
      hs _ _ fun r hr => by simp only [parts,swap_out hr]
    have h2 : mix g (parts ω) = (parts fun x => ω (swap g x)).2 := by
      funext i q
      cases h : g (i,q) with
      | none => simp only [mix,parts,h,swap_free h]
      | some r => simp only [mix,parts,h,swap_some h]
    simp only [mem_preimage,mem_ofPred_eq,mem_prod,h1,h2]
  rw [← parts_law,Measure.map_apply parts_measurable hm,he,
    ← Measure.map_apply hrm (parts_measurable (hA.prod hB)),hr,
    ← Measure.map_apply parts_measurable (hA.prod hB),parts_law,Measure.prod_prod]

/-- Adaptive freshness for one countable readout whose key map avoids what was read. -/
theorem adaptive {C X : Type*} [MeasurableSpace X] (T : Seeds → C)
    (hT : ∀ c, MeasurableSet {u | T u = c}) (hc : (range T).Countable)
    (key : C → Slots → Option SeedKey) {E : Seeds → X} (hE : Measurable E)
    (hinj : ∀ u a b r, key (T u) a = some r → key (T u) b = some r → a = b)
    (hs : ∀ u u' : Seeds, (∀ r, (∀ a, key (T u) a ≠ some r) → u r = u' r) →
      T u = T u' ∧ E u = E u')
    {A : Set X} (hA : MeasurableSet A) {B : Set Tapes} (hB : MeasurableSet B) :
    (seedsLaw.prod tapesLaw) {p | E p.1 ∈ A ∧ mix (key (T p.1)) p ∈ B} =
      seedsLaw (E ⁻¹' A) * tapesLaw B := by
  have : Countable (range T) := hc.to_subtype
  let S : range T → Set Seeds := fun c => {u | T u = c} ∩ E ⁻¹' A
  have hS : ∀ c, MeasurableSet (S c) := fun c => (hT c).inter (hE hA)
  have h1 : {p : Seeds × Tapes | E p.1 ∈ A ∧ mix (key (T p.1)) p ∈ B} =
      ⋃ c : range T, {p | p.1 ∈ S c ∧ mix (key c) p ∈ B} := by
    ext p
    simp only [mem_iUnion,mem_ofPred_eq,S,mem_inter_iff,mem_preimage]
    constructor
    · rintro ⟨ha,hb⟩
      exact ⟨⟨T p.1,p.1,rfl⟩,⟨rfl,ha⟩,hb⟩
    · rintro ⟨c,⟨h,ha⟩,hb⟩
      rw [h]
      exact ⟨ha,hb⟩
  have h2 : E ⁻¹' A = ⋃ c, S c := by
    ext u
    simp only [mem_iUnion,S,mem_inter_iff,mem_ofPred_eq]
    exact ⟨fun h => ⟨⟨T u,u,rfl⟩,rfl,h⟩,fun ⟨_,_,h⟩ => h⟩
  have hd : Pairwise (Function.onFun Disjoint S) := by
    intro c d hcd
    refine Set.disjoint_left.2 fun u hu hv => hcd (Subtype.ext ?_)
    exact hu.1.symm.trans hv.1
  rw [h1,h2,measure_iUnion,measure_iUnion hd hS,← ENNReal.tsum_mul_right]
  · congr 1
    funext c
    obtain ⟨c,u₀,rfl⟩ := c
    refine swap_law (hinj u₀) (hS _) hB ?_
    have hh : ∀ u u' : Seeds, (∀ r, (∀ a, key (T u₀) a ≠ some r) → u r = u' r) →
        u ∈ S ⟨T u₀,u₀,rfl⟩ → u' ∈ S ⟨T u₀,u₀,rfl⟩ := by
      rintro u u' h ⟨hu,ha⟩
      change T u = T u₀ at hu
      obtain ⟨h3,h4⟩ := hs u u' (by rw [hu]; exact h)
      refine ⟨h3.symm.trans hu,?_⟩
      change E u' ∈ A
      rw [← h4]
      exact ha
    exact fun u u' h => ⟨hh u u' h,hh u' u fun r hr => (h r hr).symm⟩
  · intro c d hcd
    refine Set.disjoint_left.2 fun p hu hv => ?_
    exact Set.disjoint_left.1 (hd hcd) hu.1 hv.1
  · exact fun c => (measurable_fst (hS c)).inter (mix_measurable _ hB)

end CriticalFK.P955

#print axioms CriticalFK.P955.adaptive
