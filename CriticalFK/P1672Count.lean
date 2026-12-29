import CriticalFK.P170Count
import CriticalFK.P39Trace
import LQGMetric.Meas.UM

/-! P1672: a matching of finitely many loops with the occurrences of a collection, read from counts of multiplicities;
so "there is a matching" is a projection of a Borel set. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1672
open ST3 S08

local instance : PolishSpace Loop := loop_polish

/-- The matching of `S09.FullLoopComparison` at one stage and one tolerance. -/
def Mat {I : Type} (ε : ℝ) (a : I → Loop) (p q : I → ℝ) (Γ : LoopCollection) (l : Loop → ℝ) : Prop :=
  ∃ (A : Set I) (B : Set (Occurrence Γ)) (e : A ≃ B),
    (∀ i : A, dLoop (a i) (occurrenceLoop (e i).val) < ε ∧ |p i - l (occurrenceLoop (e i).val)| < ε ∧
      |q i - l (occurrenceLoop (e i).val)| < ε) ∧
    (∀ i, i ∉ A → (a i).diameter ≤ ε) ∧ (∀ j, j ∉ B → (occurrenceLoop j).diameter ≤ ε)

theorem Mat.mono {I : Type} {ε δ : ℝ} (h : ε ≤ δ) {a : I → Loop} {p q : I → ℝ} {Γ : LoopCollection} {l : Loop → ℝ}
    (H : Mat ε a p q Γ l) : Mat δ a p q Γ l := by
  obtain ⟨A,B,e,h1,h2,h3⟩ := H
  exact ⟨A,B,e,fun i => ⟨(h1 i).1.trans_le h,(h1 i).2.1.trans_le h,(h1 i).2.2.trans_le h⟩,fun i hi => (h2 i hi).trans h,
    fun j hj => (h3 j hj).trans h⟩

/-- The number of indices with a property. -/
def cnt {I : Type} [Fintype I] (P : I → Prop) : ℝ≥0∞ := ∑ i, if P i then 1 else 0

theorem cnt_eq {I : Type} [Fintype I] (P : I → Prop) : cnt P = (({i | P i}.encard : ℕ∞) : ℝ≥0∞) := by
  have h : {i | P i} = ((Finset.univ.filter P : Finset I) : Set I) := by ext i; simp
  rw [h, Set.encard_coe_eq_coe_finsetCard, cnt, Finset.sum_boole]
  simp

theorem counting_eq (Γ : LoopCollection) {S : Set Loop} (hS : MeasurableSet S) :
    loopCounting Γ S = (({j : Occurrence Γ | occurrenceLoop j ∈ S}.encard : ℕ∞) : ℝ≥0∞) := by
  unfold loopCounting
  rw [Measure.sum_apply _ hS]
  simp only [Measure.dirac_apply' _ hS]
  rw [← ENNReal.tsum_set_one]
  exact (tsum_subtype {j : Occurrence Γ | occurrenceLoop j ∈ S} fun _ => (1 : ℝ≥0∞)).symm

/-- The clauses for the set A of matched sources and their partners b. -/
def Clauses {I : Type} [Fintype I] (ε : ℝ) (a : I → Loop) (p q : I → ℝ) (Γ : LoopCollection) (l : Loop → ℝ)
    (A : Set I) (b : I → Loop) : Prop :=
  (∀ i, i ∈ A → dLoop (a i) (b i) < ε ∧ |p i - l (b i)| < ε ∧ |q i - l (b i)| < ε) ∧
  (∀ i, i ∉ A → (a i).diameter ≤ ε) ∧
  (∀ i, i ∈ A → cnt (fun k => k ∈ A ∧ b k = b i) ≤ loopCounting Γ {b i}) ∧
  loopCounting Γ {x | ε < x.diameter} ≤ cnt fun k => k ∈ A ∧ ε < (b k).diameter

theorem large_measurable (ε : ℝ) : MeasurableSet {x : Loop | ε < x.diameter} :=
  measurableSet_lt measurable_const P39.diameter_measurable

theorem mat_iff {I : Type} [Fintype I] {ε : ℝ} (hε : 0 < ε) (a : I → Loop) (p q : I → ℝ) (Γ : LoopCollection)
    (l : Loop → ℝ) : Mat ε a p q Γ l ↔ ∃ (A : Set I) (b : I → Loop), Clauses ε a p q Γ l A b := by
  constructor
  · rintro ⟨A,B,e,h1,h2,h3⟩
    let b : I → Loop := fun i => if h : i ∈ A then occurrenceLoop (e ⟨i,h⟩).val else a i
    have hb (i : I) (h : i ∈ A) : b i = occurrenceLoop (e ⟨i,h⟩).val := dite_eq_left h
    refine ⟨A,b,fun i hi => by rw [hb i hi]; exact h1 ⟨i,hi⟩,h2,fun i hi => ?_,?_⟩
    · rw [cnt_eq, counting_eq _ (measurableSet_singleton _), ENat.toENNReal_le]
      let f : I → Occurrence Γ := fun k => if h : k ∈ A then (e ⟨k,h⟩).val else (e ⟨i,hi⟩).val
      have hf (k : I) (h : k ∈ A) : f k = (e ⟨k,h⟩).val := dite_eq_left h
      refine Set.encard_le_encard_of_injOn (f := f) (fun k hk => ?_) fun k hk k' hk' h => ?_
      · change occurrenceLoop (f k) = b i
        rw [hf k hk.1, ← hb k hk.1]; exact hk.2
      · rw [hf k hk.1, hf k' hk'.1] at h
        exact congrArg Subtype.val (e.injective (Subtype.ext h))
    · rw [cnt_eq, counting_eq _ (large_measurable ε), ENat.toENNReal_le]
      have hB (j : Occurrence Γ) (hj : ε < (occurrenceLoop j).diameter) : j ∈ B := by
        by_contra h; exact absurd (h3 j h) (not_le.2 hj)
      let g : {j : Occurrence Γ | ε < (occurrenceLoop j).diameter} → {k | k ∈ A ∧ ε < (b k).diameter} := fun j =>
        ⟨(e.symm ⟨j.val,hB _ j.2⟩).val,(e.symm ⟨j.val,hB _ j.2⟩).2,by
          rw [hb _ (e.symm ⟨j.val,hB _ j.2⟩).2]
          change ε < (occurrenceLoop (e (e.symm ⟨j.val,hB _ j.2⟩)).val).diameter
          rw [Equiv.apply_symm_apply]; exact j.2⟩
      refine Function.Embedding.encard_le ⟨g,fun j j' h => ?_⟩
      have h' := e.symm.injective (Subtype.ext (congrArg (fun z => z.val) h))
      exact Subtype.ext (congrArg (fun z : B => z.val) h')
  · rintro ⟨A,b,h1,h2,h3,h4⟩
    have key (x : Loop) : ∃ f : I → Option (Occurrence Γ), ∀ k ∈ A, b k = x →
        (∃ j, f k = some j ∧ occurrenceLoop j = x) ∧ ∀ k' ∈ A, b k' = x → f k = f k' → k = k' := by
      by_cases hx : ∃ i ∈ A, b i = x
      · obtain ⟨i,hi,rfl⟩ := hx
        have h := h3 i hi
        rw [cnt_eq, counting_eq _ (measurableSet_singleton _), ENat.toENNReal_le] at h
        have hn : {j : Occurrence Γ | occurrenceLoop j ∈ ({b i} : Set Loop)}.Nonempty := by
          rw [← Set.encard_pos]
          have h' : {k | k ∈ A ∧ b k = b i}.Nonempty := ⟨i,hi,rfl⟩
          exact (Set.encard_pos.2 h').trans_le h
        have : Nonempty (Occurrence Γ) := ⟨hn.some⟩
        obtain ⟨f,hf,hi'⟩ := (Set.toFinite _).exists_injOn_of_encard_le h
        refine ⟨fun k => some (f k),fun k hk hb => ⟨⟨f k,rfl,?_⟩,fun k' hk' hb' e => ?_⟩⟩
        · exact hf (show k ∈ {k | k ∈ A ∧ b k = b i} from ⟨hk,hb⟩)
        · exact hi' (show k ∈ {k | k ∈ A ∧ b k = b i} from ⟨hk,hb⟩) (show k' ∈ {k | k ∈ A ∧ b k = b i} from ⟨hk',hb'⟩)
            (Option.some_injective _ e)
      · exact ⟨fun _ => none,fun k hk hb => (hx ⟨k,hk,hb⟩).elim⟩
    choose f hf using key
    have hs (k : A) : ∃ j, f (b k) k = some j ∧ occurrenceLoop j = b k := (hf (b k) k k.2 rfl).1
    choose φ hφ hφ' using hs
    have hinj : Function.Injective φ := fun k k' h => by
      have hb : b k = b k' := by rw [← hφ' k, ← hφ' k', h]
      refine Subtype.ext ((hf (b k) k k.2 rfl).2 k' k'.2 hb.symm ?_)
      rw [hφ k, h, ← hφ k', hb]
    refine ⟨A,range φ,Equiv.ofInjective φ hinj,fun i => ?_,h2,fun j hj => ?_⟩
    · change dLoop (a i) (occurrenceLoop (φ i)) < ε ∧ |p i - l (occurrenceLoop (φ i))| < ε ∧ |q i - l (occurrenceLoop (φ i))| < ε
      rw [hφ' i]; exact h1 i i.2
    · by_contra hc
      rw [cnt_eq, counting_eq _ (large_measurable ε), ENat.toENNReal_le] at h4
      let S : Set A := {k | ε < (b k).diameter}
      have h5 : {k | k ∈ A ∧ ε < (b k).diameter} = Subtype.val '' S := by
        ext k; simp [S, and_comm]
      rw [h5, Subtype.val_injective.encard_image, ← hinj.encard_image] at h4
      have h6 : φ '' S ⊆ {j : Occurrence Γ | ε < (occurrenceLoop j).diameter} := by
        rintro _ ⟨k,hk,rfl⟩
        change ε < (occurrenceLoop (φ k)).diameter
        rw [hφ' k]; exact hk
      have h4' : {j : Occurrence Γ | ε < (occurrenceLoop j).diameter}.encard ≤ (φ '' S).encard := h4
      have h7 := ((finite_large_occurrences Γ ε hε).subset h6).eq_of_subset_of_encard_le h6 h4'
      obtain ⟨k,-,rfl⟩ := h7.ge (not_le.1 hc : j ∈ {j : Occurrence Γ | ε < (occurrenceLoop j).diameter})
      exact hj ⟨k,rfl⟩

end CriticalFK.P1672
