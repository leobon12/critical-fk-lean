import CriticalFK.P493RandomFill
import CriticalFK.P493Subsequence

/-! Reindexing an open step preserves its universal filling clause. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P493
open S48
variable {Ω : Type} [MeasurableSpace Ω]

theorem lateSmall_sub {T : TreeSpace Ω} {ω : Ω} {L : LevelData}
    (h : LateSmall T ω L) {r : ℕ → ℕ} (hr : Tendsto r atTop atTop) :
    LateSmall T ω (L.sub r) :=
  fun ε hε => hr.eventually (h ε hε)

theorem consistent_sub {T : TreeSpace Ω} {ω : Ω} {L : LevelData}
    (h : Consistent T ω L) {r : ℕ → ℕ} (hr : StrictMono r) :
    Consistent T ω (L.sub r) := by
  intro s hs
  exact h (r ∘ s) (hr.comp hs)

theorem extend_fillings (p r : ℕ → ℕ) (hr : Function.Injective r)
    (C : ℕ → FDisk) (hC : ∀ n, (C n).1.1 = p (r n)) :
    ∃ C' : ℕ → FDisk, (∀ n, (C' n).1.1 = p n) ∧ ∀ n, C' (r n) = C n := by
  have hex (n : ℕ) : ∃ D : FDisk, D.1.1 = p n := (finiteLaw_perimeter (p n)).exists
  choose D hD using hex
  refine ⟨Function.extend r C D, ?_, hr.extend_apply C D⟩
  intro n
  by_cases hn : ∃ i, r i = n
  · obtain ⟨i, rfl⟩ := hn
    rw [hr.extend_apply]
    exact hC i
  · rw [Function.extend_apply' C D n hn]
    exact hD n

def subOpenStep (O : OpenStep Ω) (r : ℕ → ℕ) : OpenStep Ω where
  Out := O.Out
  space := O.space
  law := O.law
  per n := O.per (r n)
  fill n := O.fill (r n)
  tree := O.tree

theorem subOpenStep_valid {O : OpenStep Ω} {T : TreeSpace Ω}
    {d : ℕ} {pick : S07.CornerPath → Option ℕ} {k : ℕ → ℕ}
    (hO : O.Valid T d pick k) {r : ℕ → ℕ} (hr : StrictMono r) :
    (subOpenStep O r).Valid T d pick (k ∘ r) := by
  refine ⟨hO.1, hO.2.1, fun n => hO.2.2.1 (r n),
    fun n => hO.2.2.2.1 (r n), hO.2.2.2.2.1,
    fun n => hO.2.2.2.2.2.1 (r n), hO.2.2.2.2.2.2.1, ?_⟩
  filter_upwards [hO.2.2.2.2.2.2.2] with z hz
  intro C hC
  obtain ⟨C', hp, he⟩ := extend_fillings (fun n => O.per n z.1) r hr.injective C hC
  obtain ⟨L, hLx, hL, hLate, hKids⟩ := hz C' hp
  refine ⟨L.sub r, fun n => ?_, level_sub hL hr.tendsto_atTop,
    lateSmall_sub hLate hr.tendsto_atTop, ?_⟩
  · change L.x (r n) = O.fill (r n) z.1 (C n)
    rw [hLx, he]
  · intro j hj
    have hj' := hKids j hj
    change (if pick (T.path (O.tree z.1 z.2)) = some j then
      T.shift j (O.tree z.1 z.2) = z.2 ∧
        ∀ᶠ n in atTop, L.child j (r n) = C n
      else ∀ ε > 0, ∀ᶠ n in atTop,
        Near T d ε (L.child j (r n)) (T.shift j (O.tree z.1 z.2)))
    by_cases heq : pick (T.path (O.tree z.1 z.2)) = some j
    · rw [if_pos heq] at hj' ⊢
      refine ⟨hj'.1, ?_⟩
      filter_upwards [hr.tendsto_atTop.eventually hj'.2] with n hn
      change L.child j (r n) = C n
      exact hn.trans (he n)
    · rw [if_neg heq] at hj' ⊢
      exact fun ε hε => hr.tendsto_atTop.eventually (hj' ε hε)

theorem subOpenStep_exterior {O : OpenStep Ω} {T : TreeSpace Ω}
    {pick : S07.CornerPath → Option ℕ} {k : ℕ → ℕ}
    (hE : O.Exterior T pick k) (r : ℕ → ℕ) :
    (subOpenStep O r).Exterior T pick (k ∘ r) := by
  obtain ⟨⟨N, hN, hv⟩, v, ξ, hm, hξ, he⟩ := hE
  exact ⟨⟨fun n => N (r n), fun n => hN (r n),
    hv.mono fun o ho n => ho (r n)⟩, v, ξ, hm, hξ, he⟩

theorem stepConsistency_on (hC : StepConsistency) {X : Type} [MeasurableSpace X]
    [StandardBorelSpace X] [StandardBorelSpace Ω]
    (μ : Measure X) [IsProbabilityMeasure μ] {T : TreeSpace Ω} (hT : IsDiskTree T)
    (x : ℕ → X → FDisk) (y : X → Ω)
    (hx : ∀ n, Measurable (x n)) (hy : Measurable y) (k : ℕ → ℕ)
    (hlaw : ∀ n, μ.map (x n) = finiteLaw (k n)) (hylaw : μ.map y = T.law)
    (hL : ∀ᵐ z ∂μ, ∃ L : LevelData, L.x = (fun n => x n z) ∧ Level T (y z) L) :
    ∃ r : ℕ → ℕ, StrictMono r ∧ ∀ᵐ z ∂μ, ∀ L : LevelData,
      L.x = (fun n => x n z) → Level T (y z) L → Consistent T (y z) (L.sub r) := by
  letI : MeasurableEq FDisk := P191.eq_prod
  letI : MeasurableEq (ℕ → FDisk) := P191.eq_seq
  letI : MeasurableEq ((ℕ → FDisk) × Ω) := P191.eq_prod
  let Φ : X → (ℕ → FDisk) × Ω := fun z => (fun n => x n z, y z)
  have hm : Measurable Φ := (Measurable.of_eval hx).prodMk hy
  have hQ : SequenceCoupling T k (μ.map Φ) := by
    refine ⟨inferInstance, fun n => ?_, ?_⟩
    · rw [Measure.map_map (show Measurable (fun z : (ℕ → FDisk) × Ω => z.1 n) from
        (measurable_pi_apply n).comp measurable_fst) hm]
      exact hlaw n
    · rw [Measure.map_map measurable_snd hm]
      exact hylaw
  obtain ⟨r, hr, hg⟩ := hC Ω T hT k (μ.map Φ) hQ (P192.ae_map_push hm hL)
  exact ⟨r, hr, ae_of_ae_map hm.aemeasurable hg⟩

#print axioms subOpenStep_valid
#print axioms stepConsistency_on
end CriticalFK.P493
