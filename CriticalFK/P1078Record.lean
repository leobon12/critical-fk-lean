import CriticalFK.P1013Plan
import CriticalFK.P465Past

/-! Events represented, modulo null sets, by a single record. -/
noncomputable section
set_option autoImplicit false
open Set Filter MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal

namespace CriticalFK.P1078
open S10 P201

def recordSpace {Ω R : Type} [MeasurableSpace Ω] [MeasurableSpace R]
    (P : Measure Ω) (r : Ω → R) : MeasurableSpace Ω where
  MeasurableSet' E := ∃ C : Set R, MeasurableSet C ∧ E =ᵐ[P] r ⁻¹' C
  measurableSet_empty := ⟨∅, MeasurableSet.empty, by simp⟩
  measurableSet_compl := by
    rintro E ⟨C, hC, he⟩
    refine ⟨Cᶜ, hC.compl, ?_⟩
    filter_upwards [he] with x hx
    exact propext (not_congr (Iff.of_eq hx))
  measurableSet_iUnion := by
    intro E hE
    choose C hC he using hE
    refine ⟨⋃ n, C n, MeasurableSet.iUnion hC, ?_⟩
    filter_upwards [ae_all_iff.2 he] with x hx
    simp only [mem_iUnion, mem_preimage]
    exact propext (exists_congr fun n => Iff.of_eq (hx n))

theorem comap_le_recordSpace {Ω R : Type} [MeasurableSpace Ω] [MeasurableSpace R]
    (P : Measure Ω) (r : Ω → R) :
    MeasurableSpace.comap r inferInstance ≤ recordSpace P r := by
  rintro E ⟨C, hC, rfl⟩
  exact ⟨C, hC, Filter.EventuallyEq.rfl⟩

theorem recordSpace_mono {Ω R S : Type} [MeasurableSpace Ω] [MeasurableSpace R]
    [MeasurableSpace S] {P : Measure Ω} {r : Ω → R} {s : Ω → S}
    (hs : ∀ C : Set R, MeasurableSet C →
      ∃ D : Set S, MeasurableSet D ∧ ∀ᵐ x ∂P, r x ∈ C ↔ s x ∈ D) :
    recordSpace P r ≤ recordSpace P s := by
  rintro E ⟨C, hC, he⟩
  obtain ⟨D, hD, hd⟩ := hs C hC
  refine ⟨D, hD, he.trans ?_⟩
  exact hd.mono fun x hx => propext hx

theorem past_le_recordSpace {U : Window} {c : ℝ}
    (hs : ∀ n (C : Set Layer), MeasurableSet C →
      ∃ D : Set Layer, MeasurableSet D ∧
        ∀ᵐ h ∂gffLaw U (fun _ => c),
          P203.generationLayer U c n h ∈ C ↔ P203.generationLayer U c (n + 1) h ∈ D)
    (n : ℕ) :
    P1013.generationPast U c n ≤
      recordSpace (gffLaw U (fun _ => c)) (P203.generationLayer U c n) := by
  have hmono : ∀ m k : ℕ, m ≤ k →
      recordSpace (gffLaw U (fun _ => c)) (P203.generationLayer U c m) ≤
      recordSpace (gffLaw U (fun _ => c)) (P203.generationLayer U c k) := by
    intro m k hmk
    induction k, hmk using Nat.le_induction with
    | base => exact le_rfl
    | succ k hk ih => exact ih.trans (recordSpace_mono (hs k))
  apply iSup_le
  intro m
  exact (comap_le_recordSpace (gffLaw U (fun _ => c)) _).trans (hmono m n m.property)

theorem fresh_of_recovery
    (hr : ∀ (U : Window), IsDirichletDomain U → ∀ c n,
      IsRev U (gffLaw U (fun _ => c))
        (Icc (-P203.generationBound c n) (P203.generationBound c n))
        (P203.generationLayer U c n))
    (hs : ∀ (U : Window), IsDirichletDomain U → ∀ c n (C : Set Layer),
      MeasurableSet C → ∃ D : Set Layer, MeasurableSet D ∧
        ∀ᵐ h ∂gffLaw U (fun _ => c),
          P203.generationLayer U c n h ∈ C ↔ P203.generationLayer U c (n + 1) h ∈ D) :
    P1013.FixedFresh := by
  intro U hU c n E hE φ
  obtain ⟨C, hC, he⟩ := past_le_recordSpace (hs U hU c) n E hE
  rw [setIntegral_congr_set he, setIntegral_congr_set he]
  exact (hr U hU c n).ident C hC φ

theorem Gap4_outline
    (hr : S43.U6_1a → ∀ (U : Window), IsDirichletDomain U → ∀ c n,
      IsRev U (gffLaw U (fun _ => c))
        (Icc (-P203.generationBound c n) (P203.generationBound c n))
        (P203.generationLayer U c n))
    (hs : S43.U6_1a → ∀ (U : Window), IsDirichletDomain U → ∀ c n (C : Set Layer),
      MeasurableSet C → ∃ D : Set Layer, MeasurableSet D ∧
        ∀ᵐ h ∂gffLaw U (fun _ => c),
          P203.generationLayer U c n h ∈ C ↔ P203.generationLayer U c (n + 1) h ∈ D) :
    P1013.Gap4 := fun hF => fresh_of_recovery (hr hF) (hs hF)

end CriticalFK.P1078
