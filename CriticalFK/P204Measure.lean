import CriticalFK.P204Kernels

/-! Sigma-finiteness of counted samples from distinct enumeration slots.
No Minkowski content or arc-marginal assumption is used. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal Classical

namespace CriticalFK.P204

/-- Finite outer-measure windows and an almost-everywhere cover suffice. -/
theorem sigmaFinite_of_ae_cover {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (s : ℕ → Set X)
    (hfin : ∀ n, μ (s n) < ∞) (hcover : ∀ᵐ x ∂μ, ∃ n, x ∈ s n) :
    SigmaFinite μ := by
  let N : Set X := (⋃ n, s n)ᶜ
  have hN : μ N = 0 := by
    have heq : N = {x | ¬ ∃ n, x ∈ s n} := by ext x; simp [N]
    rw [heq]
    exact ae_iff.mp hcover
  refine ⟨⟨⟨fun n => s n ∪ N, fun _ => trivial, ?_, ?_⟩⟩⟩
  · intro n
    exact (measure_union_le _ _).trans_lt (by simpa [hN] using hfin n)
  · ext x
    simp only [Set.mem_iUnion, Set.mem_union, Set.mem_univ, iff_true]
    by_cases hx : ∃ n, x ∈ s n
    · obtain ⟨n, hn⟩ := hx
      exact ⟨n, Or.inl hn⟩
    · exact ⟨0, Or.inr (by simpa [N] using hx)⟩

/-- Keeping the original sample and a distinct occupied slot yields a
sigma-finite counting measure. The finite windows are one slot crossed
with one finite window of the source. -/
theorem sigmaFinite_counted_graph {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableEq Y]
    (μ : Measure X) [SigmaFinite μ]
    (s : ℕ → Set X) (hs : ∀ n, MeasurableSet (s n))
    (f : ℕ → X → Y) (hf : ∀ n, Measurable (f n))
    (hu : ∀ᵐ x ∂μ, ∀ n m, x ∈ s n → x ∈ s m → f n x = f m x → n = m) :
    SigmaFinite (Measure.sum (fun n => (μ.restrict (s n)).map (fun x => (x, f n x)))) := by
  have hg (n : ℕ) : Measurable (fun x => (x, f n x)) := measurable_id.prodMk (hf n)
  let ν := Measure.sum (fun n => (μ.restrict (s n)).map (fun x => (x, f n x)))
  let A : ℕ × ℕ → Set (X × Y) := fun i =>
    {z | z.1 ∈ s i.1 ∧ z.1 ∈ spanningSets μ i.2 ∧ z.2 = f i.1 z.1}
  have hA (i : ℕ × ℕ) : MeasurableSet (A i) :=
    (hs i.1 |>.preimage measurable_fst).inter
      ((measurableSet_spanningSets μ i.2 |>.preimage measurable_fst).inter
        (measurableSet_eq_fun measurable_snd ((hf i.1).comp measurable_fst)))
  have hfin (i : ℕ × ℕ) : ν (A i) < ∞ := by
    have hz (n : ℕ) (hn : n ≠ i.1) :
        (μ.restrict (s n)).map (fun x => (x, f n x)) (A i) = 0 := by
      rw [Measure.map_apply (hg n) (hA i),
        Measure.restrict_apply ((hA i).preimage (hg n))]
      apply measure_mono_null (t := {x | ¬ ∀ n m, x ∈ s n → x ∈ s m →
        f n x = f m x → n = m}) ?_ (ae_iff.mp hu)
      intro x hx hu'
      exact hn (hu' n i.1 hx.2 hx.1.1 hx.1.2.2)
    change (Measure.sum _) (A i) < ∞
    rw [Measure.sum_apply _ (hA i), tsum_eq_single i.1 (fun n hn => hz n hn)]
    rw [Measure.map_apply (hg i.1) (hA i),
      Measure.restrict_apply ((hA i).preimage (hg i.1))]
    exact (measure_mono (fun x hx => hx.1.2.1)).trans_lt
      (measure_spanningSets_lt_top μ i.2)
  have hc : ∀ᵐ z ∂ν, ∃ i, z ∈ A i := by
    rw [Measure.ae_sum_iff]
    intro n
    rw [(measurableEmbedding_graph (hf n)).ae_map_iff, ae_restrict_iff' (hs n)]
    exact ae_of_all _ fun x hx => by
      obtain ⟨k, hk⟩ := mem_iUnion.1 (show x ∈ ⋃ k, spanningSets μ k by
        rw [iUnion_spanningSets]; trivial)
      exact ⟨(n, k), hx, hk, rfl⟩
  obtain ⟨e, he⟩ := exists_surjective_nat (ℕ × ℕ)
  apply sigmaFinite_of_ae_cover ν (fun n => A (e n)) (fun n => hfin (e n))
  filter_upwards [hc] with z hz
  obtain ⟨i, hi⟩ := hz
  obtain ⟨n, rfl⟩ := he i
  exact ⟨n, hi⟩

/-- Clause 6 follows from the two-side Palm sample measure and the
no-repetitions clause of the component enumeration. -/
theorem arcCampbell_sigmaFinite_of (h : S10.U6_1b) (p : Bool) (B : Window)
    (hB : S10.ArcEnumerator B (S10.arcEnumeration B)) :
    SigmaFinite (S10.arcCampbell p B) := by
  let := arcData_measurableEq
  let : SigmaFinite (S10.wallCampbell (S10.preliminaryLaw p)) :=
    (h p).1.2.2.2.2.2.1
  unfold S10.arcCampbell
  apply sigmaFinite_counted_graph (S10.wallCampbell (S10.preliminaryLaw p))
    (fun n => {x | (S10.arcEnumeration B x.2 n).isSome})
    (fun n => (measurableSet_arcSlot hB.1 n).preimage measurable_snd)
    (fun n x => S10.arcAt B x.2 n)
    (fun n => (measurable_arcAt hB.1 n).comp measurable_snd)
  filter_upwards [wallCampbell_enumeration_of h p B hB] with x hx
  intro n m hn hm he
  cases hfn : S10.arcEnumeration B x.2 n with
  | none => simp [hfn] at hn
  | some a =>
    cases hfm : S10.arcEnumeration B x.2 m with
    | none => simp [hfm] at hm
    | some b =>
      have hab : a = b := by
        simpa [S10.arcAt, hfn, hfm] using congrArg S10.ArcData.arc he
      subst b
      exact hx.2 n m a hfn hfm

/-- Restrictions to nonterminal stopped samples remain sigma finite. -/
theorem stoppedArcCampbell_sigmaFinite_of (h : S10.U6_1b)
    (p : Bool) (B : Window) (hB : S10.ArcEnumerator B (S10.arcEnumeration B))
    (S : PrefixStop) :
    SigmaFinite ((S10.arcCampbell p B).restrict {x | S10.arcRemainder x ∈ S.live}) := by
  let := arcCampbell_sigmaFinite_of h p B hB
  infer_instance

end CriticalFK.P204
