import CriticalFK.P469Unique
import CriticalFK.P458Sort
import CriticalFK.P101DiskLaw
import MoT.S06O2R

/-! Measurable discovery times, lengths, and selection of a bead address.
The selector is total: an absent or ambiguous discovery returns `none`. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology MoT IGBlueprint
open scoped ENNReal NNReal Classical

namespace CriticalFK.P469

lemma measurable_nestRow (σ : List ℕ) :
    Measurable fun N : S42.Nest => N.row σ :=
  measurable_pi_iff.2 fun k => measurable_pi_apply (k :: σ)

lemma measurable_nestStart (σ : List ℕ) :
    Measurable fun N : S42.Nest => N.start σ := by
  induction σ with
  | nil => exact measurable_const
  | cons k σ ih =>
    exact ih.add ((P458.meas_before k).comp (measurable_nestRow σ))

lemma measurable_nodeOld (σ : List ℕ) :
    Measurable fun N : S42.Nest => ((N σ).map fun p => p.2.1).getD 0 := by
  have h := (S04J0.measurable_elim (0 : ℝ) measurable_snd.fst).comp
    (measurable_pi_apply (X := fun _ : List ℕ => Option (ℝ × (ℝ × ℝ))) σ)
  convert h using 1
  funext N
  dsimp only [Function.comp_def]
  cases N σ <;> rfl

lemma measurable_nodeTrunk (σ : List ℕ) :
    Measurable fun N : S42.Nest => ((N σ).map fun p => p.2.2).getD 0 := by
  have h := (S04J0.measurable_elim (0 : ℝ) measurable_snd.snd).comp
    (measurable_pi_apply (X := fun _ : List ℕ => Option (ℝ × (ℝ × ℝ))) σ)
  convert h using 1
  funext N
  dsimp only [Function.comp_def]
  cases N σ <;> rfl

lemma measurable_cellLens (s : Side) (σ : List ℕ) :
    Measurable fun N : S42.Nest => S44.cellLens s N σ := by
  have hm := (P458.meas_outer.comp (measurable_nestRow σ)).ennreal_toReal
  cases s
  · exact (measurable_nodeOld σ).prodMk hm
  · exact hm.prodMk (measurable_nodeOld σ)

lemma measurable_foundAt (σ : List ℕ) :
    Measurable fun N : S42.Nest => S44.foundAt N σ := by
  unfold S44.foundAt
  split_ifs
  · exact measurable_nestStart σ
  · exact (measurable_nestStart σ).add (measurable_nodeTrunk σ)

/-- A live nonroot node whose discovery is at the prescribed Cauchy time. -/
def Found (N : S42.Nest) (t : ℝ) (σ : List ℕ) : Prop :=
  σ ≠ [] ∧ (N σ).isSome ∧ 2 / Real.pi * S44.foundAt N σ = t

def addressAt (p : S42.Nest × ℝ) : Option (List ℕ) :=
  if h : ∃! σ, Found p.1 p.2 σ then some h.choose else none

lemma addressAt_some {N : S42.Nest} {t : ℝ} {σ : List ℕ} :
    addressAt (N, t) = some σ ↔ Found N t σ ∧ ∀ τ, Found N t τ → τ = σ := by
  unfold addressAt
  split_ifs with h
  · rw [Option.some.injEq]
    constructor
    · rintro rfl; exact h.choose_spec
    · rintro ⟨h1, -⟩; exact (h.choose_spec.2 σ h1).symm
  · simp only [false_iff]
    rintro ⟨h1, h2⟩
    exact h ⟨σ, h1, h2⟩

lemma measurableSet_found (σ : List ℕ) :
    MeasurableSet {p : S42.Nest × ℝ | Found p.1 p.2 σ} := by
  by_cases hσ : σ = []
  · simp [Found, hσ]
  · simp only [Found, ne_eq, hσ, not_false_eq_true, true_and]
    exact ((measurable_pi_apply σ).comp measurable_fst P458.meas_isSome).inter
      (measurableSet_eq_fun
        (measurable_const.mul ((measurable_foundAt σ).comp measurable_fst)) measurable_snd)

lemma measurableSet_addressAt (o : Option (List ℕ)) :
    MeasurableSet {p | addressAt p = o} := by
  have hs : ∀ σ, MeasurableSet {p | addressAt p = some σ} := by
    intro σ
    have he : {p | addressAt p = some σ} =
        {p | Found p.1 p.2 σ} ∩ ⋂ τ, {p | Found p.1 p.2 τ → τ = σ} := by
      ext ⟨N, t⟩
      simp only [mem_ofPred_eq, addressAt_some, mem_inter_iff, mem_iInter]
    rw [he]
    refine (measurableSet_found σ).inter (MeasurableSet.iInter fun τ => ?_)
    by_cases hτ : τ = σ
    · simp [hτ]
    · have he' : {p : S42.Nest × ℝ | Found p.1 p.2 τ → τ = σ} =
          {p | Found p.1 p.2 τ}ᶜ := by ext p; simp [hτ]
      rw [he']
      exact (measurableSet_found τ).compl
  cases o with
  | some σ => exact hs σ
  | none =>
    have he : {p | addressAt p = none} = (⋃ σ, {p | addressAt p = some σ})ᶜ := by
      ext p
      simp [Option.eq_none_iff_forall_ne_some]
    rw [he]
    exact (MeasurableSet.iUnion hs).compl

theorem measurable_addressAt : Measurable addressAt :=
  P458.meas_countable addressAt measurableSet_addressAt (fun o _ => o)
    (fun _ => measurable_const)

theorem addressAt_discovery {N : S42.Nest} {x : ℝ → ℝ}
    (hF : S42.Fills N) (hT : S42.Traces N x) {σ : List ℕ} (hσ : σ ≠ [])
    {p : ℝ × (ℝ × ℝ)} (hp : N σ = some p) :
    addressAt (N, 2 / Real.pi * S44.foundAt N σ) = some σ := by
  refine addressAt_some.2 ⟨⟨hσ, by simp [hp], rfl⟩, ?_⟩
  rintro τ ⟨hτ, ht, he⟩
  obtain ⟨q, hq⟩ := Option.isSome_iff_exists.1 ht
  exact foundAt_injective hF hT hτ hσ hq hp (mul_left_cancel₀ clockFactor_pos.ne' he)

theorem measurable_rootedDisk (e : Bool) :
    Measurable fun h => S44.rootedDisk h e :=
  ((P101.measurable_diskState 2).comp (measurable_chg 2 S06O2.conf_exp)).prodMk
    measurable_const

theorem measurable_rootedTest {f : S05.D → ℝ≥0∞} (hf : Measurable f) (e : Bool) :
    Measurable fun x : S44.Duo => f (S44.rootedDisk x.1 e) :=
  hf.comp ((measurable_rootedDisk e).comp measurable_fst)

end CriticalFK.P469

#print axioms CriticalFK.P469.measurable_addressAt
#print axioms CriticalFK.P469.addressAt_discovery
#print axioms CriticalFK.P469.measurable_rootedTest
