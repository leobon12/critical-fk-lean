import CriticalFK.P1894Coins

/-! P1894: a list of seeds, some of which show different coins of one list, is again a list of independent uniform seeds. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1894
open CriticalFK.I01 P1759

/-- Two independent lists are one list. -/
theorem sum_law {α β : Type} : ((Measure.infinitePi fun _ : α => seedLaw).prod (Measure.infinitePi fun _ : β => seedLaw)).map
    (fun p => Sum.elim p.1 p.2) = Measure.infinitePi fun _ : α ⊕ β => seedLaw := by
  have hm : Measurable fun p : (α → ℝ) × (β → ℝ) => (Sum.elim p.1 p.2 : α ⊕ β → ℝ) := measurable_pi_iff.2 fun i => by
    cases i with
    | inl a => exact (measurable_pi_apply a).comp measurable_fst
    | inr b => exact (measurable_pi_apply b).comp measurable_snd
  refine Measure.eq_infinitePi _ fun s t ht => ?_
  rw [Measure.map_apply hm (.pi s.countable_toSet fun i _ => ht i)]
  have e : (fun p : (α → ℝ) × (β → ℝ) => (Sum.elim p.1 p.2 : α ⊕ β → ℝ)) ⁻¹' (s : Set (α ⊕ β)).pi t =
      ((s.toLeft : Set α).pi fun a => t (.inl a)) ×ˢ ((s.toRight : Set β).pi fun b => t (.inr b)) := by
    ext p; simp [Set.mem_pi]
  rw [e, Measure.prod_prod, Measure.infinitePi_pi _ (fun a _ => ht _), Measure.infinitePi_pi _ (fun b _ => ht _)]
  conv_rhs => rw [← Finset.toLeft_disjSum_toRight (u := s), Finset.prod_disjSum]

section
variable {ι : Type} (H : ι → ℕ → Prop) (ref : ℕ → Bool)

/-- Seed i shows coin n if H i n, against the reference `ref n`. -/
def shown (p : (ℕ → Bool) × (ι → ℝ)) (i : ι) : ℝ := tilt (∃ n, H i n ∧ p.1 n = ref n) (∃ n, H i n ∧ p.1 n ≠ ref n) (p.2 i)

theorem shown_measurable : Measurable (shown H ref) := measurable_pi_iff.2 fun i => by
  have hb : ∀ n, Measurable fun p : (ℕ → Bool) × (ι → ℝ) => p.1 n := fun n => (measurable_pi_apply n).comp measurable_fst
  refine tilt_measurable ?_ ?_ ((measurable_pi_apply i).comp measurable_snd)
  · simp only [ofPred_exists, ofPred_and]
    exact .iUnion fun n => (MeasurableSet.const _).inter (hb n (measurableSet_singleton _))
  · simp only [ofPred_exists, ofPred_and]
    exact .iUnion fun n => (MeasurableSet.const _).inter (hb n (measurableSet_singleton _).compl)

/-- Coins and seeds from one list. -/
def cut (ω : (ℕ ⊕ ι) ⊕ ι → ℝ) : (ℕ → Bool) × (ι → ℝ) := (fun n => flip (ω (.inl (.inl n))),fun i => ω (.inr i))

theorem cut_measurable : Measurable (cut (ι := ι)) :=
  (measurable_pi_iff.2 fun _ => flip_measurable.comp (measurable_pi_apply _)).prodMk (measurable_pi_iff.2 fun _ => measurable_pi_apply _)

theorem cut_law : (Measure.infinitePi fun _ : (ℕ ⊕ ι) ⊕ ι => seedLaw).map cut = coins.prod (Measure.infinitePi fun _ : ι => seedLaw) := by
  have a1 : (Measure.infinitePi fun _ : ℕ ⊕ ι => seedLaw).map (fun ω n => ω (.inl n)) = Measure.infinitePi fun _ : ℕ => seedLaw :=
    Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℕ ⊕ ι => seedLaw) Sum.inl_injective
  have a2 : (Measure.infinitePi fun _ : ℕ => seedLaw).map (fun ω n => flip (ω n)) = coins := by
    rw [Measure.infinitePi_map_pi (fun _ : ℕ => seedLaw) (f := fun _ => flip) fun _ => flip_measurable]
    simp only [flip_law]; rfl
  have m1 : Measurable fun (ω : ℕ ⊕ ι → ℝ) (n : ℕ) => ω (.inl n) := measurable_pi_iff.2 fun n => measurable_pi_apply _
  have m2 : Measurable fun (ω : ℕ → ℝ) (n : ℕ) => flip (ω n) := measurable_pi_iff.2 fun n => flip_measurable.comp (measurable_pi_apply _)
  have m3 : Measurable fun p : (ℕ ⊕ ι → ℝ) × (ι → ℝ) => (Sum.elim p.1 p.2 : (ℕ ⊕ ι) ⊕ ι → ℝ) := measurable_pi_iff.2 fun i => by
    cases i with
    | inl a => exact (measurable_pi_apply a).comp measurable_fst
    | inr b => exact (measurable_pi_apply b).comp measurable_snd
  rw [← sum_law, Measure.map_map cut_measurable m3, ← a2, ← a1, Measure.map_map m2 m1]
  conv_rhs => rw [← Measure.map_id (μ := Measure.infinitePi fun _ : ι => seedLaw)]
  rw [Measure.map_prod_map _ _ (m2.comp m1) measurable_id]
  rfl

/-- Two entries of the list for each seed. -/
def place (q : ι × Bool) : (ℕ ⊕ ι) ⊕ ι := if q.2 then .inr q.1 else .inl (if h : ∃ n, H q.1 n then .inl h.choose else .inr q.1)

theorem place_true (i : ι) : place H (i, true) = .inr i := rfl
theorem place_some {i : ι} (h : ∃ n, H i n) : place H (i, false) = .inl (.inl h.choose) := by simp only [place, Bool.false_eq_true, ite_false, dite_eq_left h]
theorem place_none {i : ι} (h : ¬ ∃ n, H i n) : place H (i, false) = .inl (.inr i) := by simp only [place, Bool.false_eq_true, ite_false, dite_eq_right h]

theorem place_injective (h2 : ∀ i j n, H i n → H j n → i = j) : Function.Injective (place H) := by
  rintro ⟨i, b⟩ ⟨j, c⟩ h
  cases b <;> cases c
  · by_cases h3 : ∃ n, H i n <;> by_cases h4 : ∃ n, H j n
    · rw [place_some H h3, place_some H h4] at h
      have h5 : h3.choose = h4.choose := Sum.inl.inj (Sum.inl.inj h)
      rw [h2 i j _ h3.choose_spec (h5 ▸ h4.choose_spec)]
    · rw [place_some H h3, place_none H h4] at h; cases h
    · rw [place_none H h3, place_some H h4] at h; cases h
    · rw [place_none H h3, place_none H h4] at h; rw [Sum.inr.inj (Sum.inl.inj h)]
  · rw [place_true] at h; unfold place at h; simp at h
  · rw [place_true] at h; unfold place at h; simp at h
  · rw [place_true, place_true] at h; rw [Sum.inr.inj h]

/-- Seed i from its two entries. -/
def join (i : ι) (y : Bool → ℝ) : ℝ :=
  if h : ∃ n, H i n then tilt (flip (y false) = ref h.choose) (flip (y false) ≠ ref h.choose) (y true) else y true

theorem join_law (i : ι) : Measurable (join H ref i) ∧ (Measure.infinitePi fun _ : Bool => seedLaw).map (join H ref i) = seedLaw := by
  by_cases h : ∃ n, H i n
  · have e : join H ref i = (fun y : ℝ × ℝ => tilt (flip y.1 = ref h.choose) (flip y.1 ≠ ref h.choose) y.2) ∘ fun y : Bool → ℝ => (y false, y true) := by
      funext y; simp only [join, dite_eq_left h, Function.comp]
    have hE : MeasurableSet {c : ℝ | flip c = ref h.choose} := flip_measurable (measurableSet_singleton _)
    have m1 : Measurable fun y : ℝ × ℝ => tilt (flip y.1 = ref h.choose) (flip y.1 ≠ ref h.choose) y.2 :=
      tilt_measurable (measurable_fst hE) (measurable_fst hE.compl) measurable_snd
    have m2 : Measurable fun y : Bool → ℝ => (y false, y true) := (measurable_pi_apply _).prodMk (measurable_pi_apply _)
    refine ⟨by rw [e]; exact m1.comp m2, ?_⟩
    rw [e, ← Measure.map_map m1 m2, Measure.infinitePi_map_eval_prod (P := fun _ : Bool => seedLaw) (by simp : false ≠ true)]
    exact show_law _
  · have e : join H ref i = fun y => y true := by funext y; simp only [join, dite_eq_right h]
    rw [e]; exact ⟨measurable_pi_apply _, Measure.infinitePi_map_eval (fun _ : Bool => seedLaw) true⟩

theorem shown_cut (h1 : ∀ i n m, H i n → H i m → n = m) (ω : (ℕ ⊕ ι) ⊕ ι → ℝ) (i : ι) :
    shown H ref (cut ω) i = join H ref i fun b => ω (place H (i, b)) := by
  by_cases h : ∃ n, H i n
  · have e1 : ∀ q : ℕ → Prop, (∃ n, H i n ∧ q n) ↔ q h.choose := fun q =>
      ⟨fun ⟨n, hn, hq⟩ => h1 i _ _ hn h.choose_spec ▸ hq, fun hq => ⟨_, h.choose_spec, hq⟩⟩
    simp only [shown, join, dite_eq_left h, place_some H h, place_true, cut, e1]
  · have e1 : ∀ q : ℕ → Prop, ¬ ∃ n, H i n ∧ q n := fun q ⟨n, hn, _⟩ => h ⟨n, hn⟩
    simp only [shown, join, dite_eq_right h, place_true, tilt, e1, ite_false, cut]

/-- **Seeds which show different coins are independent uniform seeds.** -/
theorem list_law (h1 : ∀ i n m, H i n → H i m → n = m) (h2 : ∀ i j n, H i n → H j n → i = j) :
    (coins.prod (Measure.infinitePi fun _ : ι => seedLaw)).map (shown H ref) = Measure.infinitePi fun _ : ι => seedLaw := by
  have l2 : ((Measure.infinitePi fun _ : (ℕ ⊕ ι) ⊕ ι => seedLaw).map fun ω (q : ι × Bool) => ω (place H q)) = Measure.infinitePi fun _ : ι × Bool => seedLaw :=
    Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : (ℕ ⊕ ι) ⊕ ι => seedLaw) (place_injective H h2)
  have l3 := Measure.infinitePi_map_curry (fun (_ : ι) (_ : Bool) => seedLaw)
  have l4 := Measure.infinitePi_map_pi (fun _ : ι => Measure.infinitePi fun _ : Bool => seedLaw) (f := join H ref) fun i => (join_law H ref i).1
  simp only [fun i => (join_law H ref i).2] at l4
  have mτ : Measurable fun (ω : (ℕ ⊕ ι) ⊕ ι → ℝ) (q : ι × Bool) => ω (place H q) := measurable_pi_iff.2 fun q => measurable_pi_apply _
  have mG : Measurable fun (y : ι → Bool → ℝ) i => join H ref i (y i) := measurable_pi_iff.2 fun i => (join_law H ref i).1.comp (measurable_pi_apply i)
  rw [← cut_law, Measure.map_map (shown_measurable H ref) cut_measurable]
  refine Eq.trans ?_ l4
  rw [← l3, ← l2, Measure.map_map (MeasurableEquiv.measurable _) mτ, Measure.map_map mG ((MeasurableEquiv.measurable _).comp mτ)]
  congr 1
  funext ω i
  exact shown_cut H ref h1 ω i

end

end CriticalFK.P1894
