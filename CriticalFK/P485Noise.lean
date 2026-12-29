import Mathlib.Probability.ProductMeasure
import Mathlib.Probability.Independence.InfinitePi

/-! P485: product laws on the addresses: the root apart, and pairs of sequences. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal Classical
namespace CriticalFK.P485

variable {I A B : Type} [MeasurableSpace I] [MeasurableSpace A] [MeasurableSpace B]

/-- Labels of the addresses from the label of the root and the labels behind each first step. -/
def graft (z : I × (ℕ → List ℕ → I)) : List ℕ → I
  | [] => z.1
  | n :: a => z.2 n a

lemma measurable_graft : Measurable (graft : I × (ℕ → List ℕ → I) → List ℕ → I) := by
  refine Measurable.of_eval fun l => ?_
  cases l with
  | nil => exact measurable_fst
  | cons n a => exact (measurable_pi_apply a).comp ((measurable_pi_apply n).comp measurable_snd)

theorem graft_law (ν : Measure I) [IsProbabilityMeasure ν] :
    MeasurePreserving graft (ν.prod (Measure.infinitePi fun _ : ℕ => Measure.infinitePi fun _ : List ℕ => ν))
      (Measure.infinitePi fun _ : List ℕ => ν) := by
  refine ⟨measurable_graft, Measure.eq_infinitePi _ fun s t ht => ?_⟩
  set c : ℕ × List ℕ → List ℕ := fun q => q.1 :: q.2 with hc
  have hci : Function.Injective c := fun a b h => by
    obtain ⟨h1, h2⟩ := List.cons.inj h; exact Prod.ext h1 h2
  set s' : Finset (ℕ × List ℕ) := s.preimage c hci.injOn with hs'
  set t' : List ℕ → Set I := fun l => if l ∈ s then t l else univ with ht'
  have mt' : ∀ l, MeasurableSet (t' l) := fun l => by
    simp only [ht']; split_ifs; exacts [ht l, MeasurableSet.univ]
  have hcur := Measure.infinitePi_map_curry_symm (X := I) fun (_ : ℕ) (_ : List ℕ) => ν
  have mbox : MeasurableSet (Set.pi (s : Set (List ℕ)) t) := MeasurableSet.pi (Finset.countable_toSet s) fun l _ => ht l
  have mbox' : MeasurableSet (Set.pi (s' : Set (ℕ × List ℕ)) fun q => t' (c q)) :=
    MeasurableSet.pi (Finset.countable_toSet s') fun l _ => mt' _
  have e : graft ⁻¹' (Set.pi (s : Set (List ℕ)) t) =
      (t' []) ×ˢ ((MeasurableEquiv.curry ℕ (List ℕ) I).symm ⁻¹' (Set.pi (s' : Set (ℕ × List ℕ)) fun q => t' (c q))) := by
    ext ⟨r, V⟩
    simp only [mem_preimage, Set.mem_pi, Finset.mem_coe, mem_prod]
    constructor
    · intro h
      refine ⟨?_, fun q hq => ?_⟩
      · simp only [ht']; split_ifs with h0
        · exact h [] h0
        · trivial
      · have hq' : c q ∈ s := Finset.mem_preimage.1 hq
        simp only [ht', ite_eq_left hq']
        exact h (c q) hq'
    · rintro ⟨h1, h2⟩ l hl
      cases l with
      | nil => simp only [ht', ite_eq_left hl] at h1; exact h1
      | cons n a =>
        have := h2 (n, a) (Finset.mem_preimage.2 hl)
        simp only [ht'] at this
        rw [ite_eq_left (show c (n, a) ∈ s from hl)] at this
        exact this
  rw [Measure.map_apply measurable_graft mbox, e, Measure.prod_prod,
    ← Measure.map_apply (MeasurableEquiv.measurable _) mbox', hcur,
    Measure.infinitePi_pi (μ := fun _ : ℕ × List ℕ => ν) fun q _ => mt' _]
  have h1 : ∏ l ∈ s, ν (t l) = ∏ l ∈ insert [] (s'.map ⟨c, hci⟩), ν (t' l) := by
    have h2 : ∏ l ∈ s, ν (t l) = ∏ l ∈ s, ν (t' l) := Finset.prod_congr rfl fun l hl => by simp only [ht', ite_eq_left hl]
    rw [h2]
    refine Finset.prod_subset (fun l hl => ?_) fun l _ hl => ?_
    · cases l with
      | nil => exact Finset.mem_insert_self _ _
      | cons n a =>
        exact Finset.mem_insert_of_mem (Finset.mem_map.2 ⟨(n, a), Finset.mem_preimage.2 hl, rfl⟩)
    · simp only [ht', ite_eq_right hl]; exact measure_univ
  rw [h1, Finset.prod_insert (by simp [hc]), Finset.prod_map]
  rfl

/-- Two independent sequences, read as one sequence of pairs. -/
theorem zip_law (α : Measure A) (β : Measure B) [IsProbabilityMeasure α] [IsProbabilityMeasure β] :
    MeasurePreserving (fun z : (ℕ → A) × (ℕ → B) => fun n => (z.1 n, z.2 n))
      ((Measure.infinitePi fun _ : ℕ => α).prod (Measure.infinitePi fun _ : ℕ => β))
      (Measure.infinitePi fun _ : ℕ => α.prod β) := by
  have hm : Measurable fun z : (ℕ → A) × (ℕ → B) => fun n => (z.1 n, z.2 n) := by fun_prop
  refine ⟨hm, Measure.eq_infinitePi _ fun s t ht => ?_⟩
  have mbox : MeasurableSet (Set.pi (s : Set ℕ) t) := MeasurableSet.pi (Finset.countable_toSet s) fun l _ => ht l
  rw [Measure.map_apply hm mbox, Measure.prod_apply (hm mbox)]
  have mb : ∀ n, Measurable fun a : A => β (Prod.mk a ⁻¹' t n) := fun n => measurable_measure_prodMk_left (ht n)
  have e : ∀ x : ℕ → A, (Measure.infinitePi fun _ : ℕ => β)
      (Prod.mk x ⁻¹' ((fun z : (ℕ → A) × (ℕ → B) => fun n => (z.1 n, z.2 n)) ⁻¹' Set.pi (s : Set ℕ) t)) =
      ∏ n ∈ s, β (Prod.mk (x n) ⁻¹' t n) := fun x =>
    Measure.infinitePi_pi (μ := fun _ : ℕ => β) (t := fun n => Prod.mk (x n) ⁻¹' t n)
      fun n _ => measurable_prodMk_left (ht n)
  simp_rw [e]
  have hi : iIndepFun (fun (n : ℕ) (x : ℕ → A) => β (Prod.mk (x n) ⁻¹' t n)) (Measure.infinitePi fun _ : ℕ => α) :=
    iIndepFun_infinitePi (P := fun _ : ℕ => α) (X := fun n a => β (Prod.mk a ⁻¹' t n)) fun n => mb n
  rw [lintegral_prod_eq_prod_lintegral_of_indepFun s _ hi fun n => (mb n).comp (measurable_pi_apply n)]
  refine Finset.prod_congr rfl fun n _ => ?_
  rw [Measure.prod_apply (ht n)]
  have h2 := lintegral_map (μ := Measure.infinitePi fun _ : ℕ => α) (mb n) (measurable_pi_apply n)
  rw [Measure.infinitePi_map_eval] at h2
  exact h2.symm

end CriticalFK.P485
