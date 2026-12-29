import CriticalFK.S48DefsFinite
import CriticalFK.P348Seeds

/-! P480: a tape is its own sequence together with the independent tapes of the pieces. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal
namespace CriticalFK.P480
open S48

theorem split_none {κ X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ] :
    (Measure.infinitePi fun _ : Option κ => μ).map (fun ω => (ω none, fun k => ω (some k))) =
      μ.prod (Measure.infinitePi fun _ : κ => μ) := by
  have hm : Measurable fun ω : Option κ → X => (ω none, fun k => ω (some k)) :=
    (measurable_pi_apply none).prodMk (measurable_pi_iff.2 fun k => measurable_pi_apply _)
  let cons : X × (κ → X) → Option κ → X := fun p o => o.elim p.1 p.2
  have hc : Measurable cons := measurable_pi_iff.2 fun o => by
    cases o with
    | none => exact measurable_fst
    | some k => exact (measurable_pi_apply k).comp measurable_snd
  have h1 : (μ.prod (Measure.infinitePi fun _ : κ => μ)).map cons = Measure.infinitePi fun _ : Option κ => μ := by
    refine Measure.eq_infinitePi _ fun s t ht => ?_
    rw [Measure.map_apply hc (MeasurableSet.pi s.countable_toSet fun i _ => ht i)]
    let t' : Option κ → Set X := fun i => if i ∈ s then t i else univ
    have ht' : ∀ i, MeasurableSet (t' i) := fun i => by simp only [t']; split_ifs; exacts [ht i, MeasurableSet.univ]
    have h2 : cons ⁻¹' (s : Set (Option κ)).pi t =
        t' none ×ˢ ((Finset.eraseNone s : Finset κ) : Set κ).pi fun k => t' (some k) := by
      ext ⟨x, ω⟩
      simp only [mem_preimage, mem_pi, Finset.mem_coe, mem_prod, Finset.mem_eraseNone]
      constructor
      · intro h
        refine ⟨?_, fun k hk => ?_⟩
        · by_cases hs : none ∈ s
          · simp only [t', hs, ite_true]; exact h none hs
          · simp only [t', hs, ite_false]; trivial
        · simp only [t', hk, ite_true]; exact h (some k) hk
      · rintro ⟨h, h'⟩ (_ | k) hk
        · simp only [t', hk, ite_true] at h; exact h
        · have := h' k hk
          simp only [t', hk, ite_true] at this; exact this
    have hs : s ⊆ Finset.insertNone (Finset.eraseNone s) := by
      rintro (_ | k) hk
      · simp
      · simpa using hk
    rw [h2, Measure.prod_prod, Measure.infinitePi_pi _ fun k _ => ht' (some k),
      ← Finset.prod_insertNone (fun i => μ (t' i)),
      ← Finset.prod_subset hs fun i _ hi => by simp only [t', hi, ite_false, measure_univ]]
    exact Finset.prod_congr rfl fun i hi => by simp only [t', hi, ite_true]
  rw [← h1, Measure.map_map hm hc]
  exact Measure.map_id

/-- The parts of a tape: target, coins, tapes of the pieces. -/
def parts (τ : Tape) : (unitInterval × (ℕ → unitInterval)) × (ℕ → Tape) :=
  ((τ [] 0, fun i => τ [] (i + 1)), fun i => childTape τ i)

theorem parts_law : tapeLaw.map parts =
    ((volume : Measure unitInterval).prod (Measure.infinitePi fun _ : ℕ => (volume : Measure unitInterval))).prod
      (Measure.infinitePi fun _ : ℕ => tapeLaw) := by
  let γ : Measure (ℕ → unitInterval) := Measure.infinitePi fun _ : ℕ => (volume : Measure unitInterval)
  let e : Option (ℕ × List ℕ) → List ℕ := fun o => o.elim [] fun p => p.1 :: p.2
  have he : Function.Injective e := by
    rintro (_ | ⟨i, v⟩) (_ | ⟨j, w⟩) h
    · rfl
    · exact (List.cons_ne_nil _ _ h.symm).elim
    · exact (List.cons_ne_nil _ _ h).elim
    · obtain ⟨rfl, rfl⟩ := List.cons.inj h; rfl
  let X := ℕ → unitInterval
  let f1 : (List ℕ → X) → Option (ℕ × List ℕ) → X := fun ω k => ω (e k)
  let f2 : (Option (ℕ × List ℕ) → X) → X × (ℕ × List ℕ → X) := fun ω => (ω none, fun k => ω (some k))
  let f3 : X × (ℕ × List ℕ → X) → (unitInterval × X) × (ℕ → List ℕ → X) :=
    Prod.map (fun ω => (ω 0, fun n => ω (n + 1))) (MeasurableEquiv.curry ℕ (List ℕ) X)
  have m1 : Measurable f1 := measurable_pi_iff.2 fun k => measurable_pi_apply _
  have m2 : Measurable f2 := (measurable_pi_apply none).prodMk (measurable_pi_iff.2 fun k => measurable_pi_apply _)
  have m0 : Measurable fun ω : X => (ω 0, fun n => ω (n + 1)) :=
    (measurable_pi_apply 0).prodMk (measurable_pi_iff.2 fun n => measurable_pi_apply _)
  have m3 : Measurable f3 := m0.prodMap (MeasurableEquiv.measurable _)
  have h1 : (Measure.infinitePi fun _ : List ℕ => γ).map f1 = Measure.infinitePi fun _ => γ :=
    P348.infinitePi_reindex γ he
  have h2 : (Measure.infinitePi fun _ : Option (ℕ × List ℕ) => γ).map f2 = γ.prod (Measure.infinitePi fun _ => γ) :=
    split_none γ
  have h3 : (Measure.infinitePi fun _ : ℕ × List ℕ => γ).map (MeasurableEquiv.curry ℕ (List ℕ) X) =
      Measure.infinitePi fun _ : ℕ => tapeLaw := Measure.infinitePi_map_curry fun _ _ => γ
  have h4 : γ.map (fun ω => (ω 0, fun n => ω (n + 1))) = (volume : Measure unitInterval).prod γ :=
    P348.infinitePi_head_tail _
  change (Measure.infinitePi fun _ : List ℕ => γ).map (f3 ∘ f2 ∘ f1) = _
  rw [← Measure.map_map m3 (m2.comp m1), ← Measure.map_map m2 m1, h1, h2,
    ← Measure.map_prod_map _ _ m0 (MeasurableEquiv.measurable _), h3, h4]

theorem parts_measurable : Measurable parts := by
  have h : ∀ (v : List ℕ) (n : ℕ), Measurable fun τ : Tape => τ v n := fun v n =>
    (measurable_pi_apply n).comp (measurable_pi_apply v)
  exact ((h _ _).prodMk (measurable_pi_iff.2 fun i => h _ _)).prodMk
    (measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun v => measurable_pi_iff.2 fun n => h _ _)

end CriticalFK.P480
