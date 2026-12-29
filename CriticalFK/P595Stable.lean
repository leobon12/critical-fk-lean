import CriticalFK.P1295Limit
import CriticalFK.P369Cuts

/-! P595: reading a number of the sample from a stable limit. The finite readings G j converge to F only in law, jointly with
all events of r. If finite readings f m are squeezed between numbers W i j of the sample on events which are open in F, then the
limit readings give the regularized number Y(r). No geometry. The events V m k need not be measurable. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P595

variable {Z R X : Type} [MeasurableSpace Z] [MeasurableSpace R] [TopologicalSpace X] [MeasurableSpace X]

/-- Stable convergence on events E j whose lower limit is S. -/
structure Stable (ν : Measure Z) (E : ℕ → Set Z) (S : Set Z) (r : Z → R) (G : ℕ → Z → X) (F : Z → X) : Prop where
  sub : ∀ z ∈ S, ∀ᶠ j in atTop, z ∈ E j
  null : NullMeasurableSet S ν
  fin : ν S ≠ ∞
  read : AEMeasurable r ν
  stage : ∀ j, Measurable (G j)
  limit : Measurable F
  weak : ∀ A : Set R, MeasurableSet A →
    S03.WeakLimit (fun j => ((ν.restrict (E j)).restrict (r ⁻¹' A)).map (G j)) (((ν.restrict S).restrict (r ⁻¹' A)).map F)

/-- The points whose reading lies in one of finitely many rectangles. -/
def hits (l : List (Set R × Set X)) (r : Z → R) (φ : Z → X) : Set Z := {z | ∃ p ∈ l, r z ∈ p.1 ∧ φ z ∈ p.2}

def Boxes (l : List (Set R × Set X)) : Prop := ∀ p ∈ l, MeasurableSet p.1 ∧ IsOpen p.2

variable {ν : Measure Z} {E : ℕ → Set Z} {S : Set Z} {r : Z → R} {G : ℕ → Z → X} {F : Z → X}

/-- Up to mass ε, the limit event V lies in a rectangle on which the finite readings avoid `Bad`. -/
def Secure (ν : Measure Z) (E : ℕ → Set Z) (S : Set Z) (r : Z → R) (G : ℕ → Z → X) (F : Z → X)
    (V : Set Z) (Bad : ℕ → Set Z) : Prop :=
  ∀ ε : ℝ≥0∞, ε ≠ 0 → ∃ (A : Set R) (O : Set X), MeasurableSet A ∧ IsOpen O ∧
    ν.restrict S (V \ {z | r z ∈ A ∧ F z ∈ O}) ≤ ε ∧
    ∀ᶠ j in atTop, ν.restrict (E j) ({z | r z ∈ A ∧ G j z ∈ O} ∩ Bad j) ≤ ε

omit [MeasurableSpace X] in
theorem Secure.mono {V V' : Set Z} {B B' : ℕ → Set Z} (h : Secure ν E S r G F V B) (hV : V' ⊆ V)
    (hB : ∀ j, B' j ⊆ B j) : Secure ν E S r G F V' B' := fun ε hε => by
  obtain ⟨A, O, hA, hO, h1, h2⟩ := h ε hε
  exact ⟨A, O, hA, hO, (measure_mono (sdiff_subset_sdiff_left hV)).trans h1,
    h2.mono fun j hj => (measure_mono (inter_subset_inter_right _ (hB j))).trans hj⟩

omit [MeasurableSpace X] in
theorem Secure.union {V : Set Z} {B B' : ℕ → Set Z} (h : Secure ν E S r G F V B) (h' : Secure ν E S r G F V B') :
    Secure ν E S r G F V fun j => B j ∪ B' j := fun ε hε => by
  have h2 : ε / 2 ≠ 0 := (ENNReal.half_pos hε).ne'
  obtain ⟨A, O, hA, hO, a1, a2⟩ := h _ h2
  obtain ⟨A', O', hA', hO', b1, b2⟩ := h' _ h2
  refine ⟨A ∩ A', O ∩ O', hA.inter hA', hO.inter hO', ?_, ?_⟩
  · calc _ ≤ ν.restrict S ((V \ {z | r z ∈ A ∧ F z ∈ O}) ∪ (V \ {z | r z ∈ A' ∧ F z ∈ O'})) := by
          refine measure_mono ?_
          rintro z ⟨hz, hn⟩
          by_cases h1 : r z ∈ A ∧ F z ∈ O
          · exact Or.inr ⟨hz, fun h2 => hn ⟨⟨h1.1,h2.1⟩,h1.2,h2.2⟩⟩
          · exact Or.inl ⟨hz, h1⟩
      _ ≤ ε / 2 + ε / 2 := (measure_union_le _ _).trans (add_le_add a1 b1)
      _ = ε := ENNReal.add_halves ε
  · filter_upwards [a2, b2] with j c1 c2
    calc _ ≤ ν.restrict (E j) (({z | r z ∈ A ∧ G j z ∈ O} ∩ B j) ∪ ({z | r z ∈ A' ∧ G j z ∈ O'} ∩ B' j)) := by
          refine measure_mono ?_
          rintro z ⟨⟨h1, h2⟩, h3 | h3⟩
          · exact Or.inl ⟨⟨h1.1,h2.1⟩,h3⟩
          · exact Or.inr ⟨⟨h1.2,h2.2⟩,h3⟩
      _ ≤ ε / 2 + ε / 2 := (measure_union_le _ _).trans (add_le_add c1 c2)
      _ = ε := ENNReal.add_halves ε

omit [MeasurableSpace X] in
theorem secure_empty (V : Set Z) : Secure ν E S r G F V fun _ => ∅ := fun ε _ =>
  ⟨univ, univ, .univ, isOpen_univ, by simp, by simp⟩

omit [MeasurableSpace X] in
theorem Secure.finite {V : Set Z} {B : ℕ → ℕ → Set Z} (n : ℕ) (h : ∀ i < n, Secure ν E S r G F V (B i)) :
    Secure ν E S r G F V fun j => {z | ∃ i < n, z ∈ B i j} := by
  induction n with
  | zero => simpa using secure_empty V
  | succ n ih =>
    refine ((ih fun i hi => h i (by omega)).union (h n (by omega))).mono subset_rfl fun j z => ?_
    rintro ⟨i, hi, hz⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
    · exact Or.inl ⟨i, hi, hz⟩
    · exact Or.inr hz

namespace Stable
variable [BorelSpace X] [TopologicalSpace.PseudoMetrizableSpace X] (h : Stable ν E S r G F)
include h

omit [BorelSpace X] [TopologicalSpace.PseudoMetrizableSpace X] in
theorem stage_fin (j : ℕ) : ν (E j) ≠ ∞ := by
  have h1 := (h.weak univ .univ).1 j
  have h2 := measure_lt_top (((ν.restrict (E j)).restrict (r ⁻¹' univ)).map (G j)) univ
  rw [Measure.map_apply (h.stage j) .univ] at h2
  simpa using h2.ne

omit [BorelSpace X] [TopologicalSpace.PseudoMetrizableSpace X] in
/-- The finite events converge to S in measure. -/
theorem outside : Tendsto (fun j => ν (E j \ S)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun j => ν (E j)) atTop (𝓝 (ν S)) := by
    have := P1290.mass_tendsto (h.weak univ .univ)
    simpa [Measure.map_apply (h.stage _) MeasurableSet.univ, Measure.map_apply h.limit MeasurableSet.univ] using this
  have h2 : Tendsto (fun j => ν (E j ∩ S)) atTop (𝓝 (ν S)) := by
    let D : ℕ → Set Z := fun n => {z | z ∈ S ∧ ∀ j ≥ n, z ∈ E j}
    have hD : Monotone D := fun a b hab z hz => ⟨hz.1, fun j hj => hz.2 j (hab.trans hj)⟩
    have hU : ⋃ n, D n = S := by
      ext z
      simp only [mem_iUnion]
      exact ⟨fun ⟨_, hz⟩ => hz.1, fun hz => (eventually_atTop.1 (h.sub z hz)).imp fun _ hn => ⟨hz, hn⟩⟩
    have h3 := tendsto_measure_iUnion_atTop (μ := ν) hD
    rw [hU] at h3
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le h3 tendsto_const_nhds
      (fun j => measure_mono fun z hz => ⟨hz.2 j le_rfl, hz.1⟩) fun j => measure_mono inter_subset_right
  have h3 := ENNReal.Tendsto.sub h1 h2 (Or.inl h.fin)
  rw [tsub_self] at h3
  refine h3.congr fun j => ?_
  rw [← measure_inter_add_sdiff₀ (E j) h.null]
  exact ENNReal.add_sub_cancel_left (measure_ne_top_of_subset inter_subset_left (h.stage_fin j))

omit [BorelSpace X] [TopologicalSpace.PseudoMetrizableSpace X] in
theorem stage_le (j : ℕ) (D : Set Z) : ν.restrict (E j) D ≤ ν.restrict S D + ν (E j \ S) := by
  have h1 : ν.restrict (E j) ≤ ν.restrict S + ν.restrict (E j \ S) := by
    refine (Measure.restrict_mono_set ν (?_ : E j ⊆ S ∪ (E j \ S))).trans (Measure.restrict_union_le _ _)
    intro z hz
    by_cases hS : z ∈ S
    · exact Or.inl hS
    · exact Or.inr ⟨hz, hS⟩
  refine (h1 D).trans ?_
  rw [Measure.add_apply]
  exact add_le_add le_rfl ((measure_mono (subset_univ _)).trans_eq (Measure.restrict_apply_univ _))

omit [BorelSpace X] [TopologicalSpace.PseudoMetrizableSpace X] in
/-- Sets which almost no point meets infinitely often lose their mass. -/
theorem vanish {C : ℕ → Set Z} (hC : ∀ j, NullMeasurableSet (C j) ν)
    (hz : ∀ᵐ z ∂ν.restrict S, ∀ᶠ j in atTop, z ∉ C j) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∀ᶠ j in atTop, ν.restrict (E j) (C j) ≤ ε := by
  have : IsFiniteMeasure (ν.restrict S) := isFiniteMeasure_restrict.2 h.fin
  have h1 : Tendsto (fun j => ν.restrict S (C j)) atTop (𝓝 0) := by
    have h2 : Tendsto (fun j => ∫⁻ z, (C j).indicator 1 z ∂ν.restrict S) atTop (𝓝 (∫⁻ _, 0 ∂ν.restrict S)) := by
      refine tendsto_lintegral_of_dominated_convergence' (fun _ => 1)
        (fun j => (aemeasurable_const (b := (1 : ℝ≥0∞))).indicator₀
          ((hC j).mono_ac Measure.restrict_le_self.absolutelyContinuous))
        (fun j => .of_forall fun z => indicator_le_self' (by simp) z) (by simp [h.fin]) ?_
      filter_upwards [hz] with z hz
      exact tendsto_const_nhds.congr' (hz.mono fun j hj => (indicator_of_notMem hj _).symm)
    simp only [lintegral_zero] at h2
    refine h2.congr fun j => ?_
    exact lintegral_indicator_one₀ ((hC j).mono_ac Measure.restrict_le_self.absolutelyContinuous)
  have h3 := h1.add h.outside
  rw [add_zero] at h3
  filter_upwards [h3.eventually (ge_mem_nhds (pos_iff_ne_zero.2 hε))] with j hj
  exact (h.stage_le j _).trans hj

/-- One open set and one event of r. -/
theorem box_le {A : Set R} (hA : MeasurableSet A) {O : Set X} (hO : IsOpen O) :
    ν.restrict S (r ⁻¹' A ∩ F ⁻¹' O) ≤ liminf (fun j => ν.restrict (E j) (r ⁻¹' A ∩ G j ⁻¹' O)) atTop := by
  have hw := h.weak A hA
  have e1 : ((ν.restrict S).restrict (r ⁻¹' A)).map F O = ν.restrict S (r ⁻¹' A ∩ F ⁻¹' O) := by
    rw [Measure.map_apply h.limit hO.measurableSet, Measure.restrict_apply (h.limit hO.measurableSet), inter_comm]
  have e2 (j) : ((ν.restrict (E j)).restrict (r ⁻¹' A)).map (G j) O = ν.restrict (E j) (r ⁻¹' A ∩ G j ⁻¹' O) := by
    rw [Measure.map_apply (h.stage j) hO.measurableSet, Measure.restrict_apply (h.stage j hO.measurableSet), inter_comm]
  by_contra hn
  obtain ⟨c, h1, h2⟩ := exists_between (not_le.1 hn)
  obtain ⟨s, hs, hsc⟩ := extraction_of_frequently_atTop (frequently_lt_of_liminf_lt (by isBoundedDefault) h1)
  have hw' : S03.WeakLimit (fun k => ((ν.restrict (E (s k))).restrict (r ⁻¹' A)).map (G (s k)))
      (((ν.restrict S).restrict (r ⁻¹' A)).map F) :=
    ⟨fun k => hw.1 (s k), hw.2.1, fun f => (hw.2.2 f).comp hs.tendsto_atTop⟩
  have h3 := P1295.open_le hw' hO (ε := c) h2.ne_top (Eventually.of_forall fun k => by rw [e2]; exact (hsc k).le)
  rw [e1] at h3
  exact absurd h3 (not_le.2 h2)

theorem hits_liminf (l : List (Set R × Set X)) (hl : Boxes l) : ∀ (A : Set R) (O : Set X), MeasurableSet A → IsOpen O →
    ν.restrict S (r ⁻¹' A ∩ (F ⁻¹' O ∪ hits l r F)) ≤
      liminf (fun j => ν.restrict (E j) (r ⁻¹' A ∩ (G j ⁻¹' O ∪ hits l r (G j)))) atTop := by
  induction l with
  | nil => intro A O hA hO; simpa [hits] using h.box_le hA hO
  | cons p l ih =>
    intro A O hA hO
    obtain ⟨hp, hl⟩ := List.forall_mem_cons.1 hl
    have hn (μ : Measure Z) (hμ : μ ≤ ν) : NullMeasurableSet (r ⁻¹' p.1) μ :=
      (h.read.nullMeasurableSet_preimage hp.1).mono_ac hμ.absolutelyContinuous
    have split (μ : Measure Z) (hμ : μ ≤ ν) (φ : Z → X) : μ (r ⁻¹' A ∩ (φ ⁻¹' O ∪ hits (p :: l) r φ)) =
        μ (r ⁻¹' (A ∩ p.1) ∩ (φ ⁻¹' (O ∪ p.2) ∪ hits l r φ)) + μ (r ⁻¹' (A ∩ p.1ᶜ) ∩ (φ ⁻¹' O ∪ hits l r φ)) := by
      rw [← measure_inter_add_sdiff₀ _ (hn μ hμ)]
      congr 2
      · ext z
        simp only [hits, List.mem_cons, exists_eq_or_imp, mem_inter_iff, mem_preimage, mem_union, mem_ofPred_eq]
        tauto
      · ext z
        simp only [hits, List.mem_cons, exists_eq_or_imp, mem_inter_iff, mem_preimage, mem_union, mem_ofPred_eq,
          Set.mem_sdiff, mem_compl_iff]
        tauto
    rw [split _ Measure.restrict_le_self]
    simp only [split _ (Measure.restrict_le_self (s := E _))]
    exact (add_le_add (ih hl _ _ (hA.inter hp.1) (hO.union hp.2)) (ih hl _ _ (hA.inter hp.1.compl) hO)).trans
      (P369.add_liminf_le _ _)

theorem hits_le {l : List (Set R × Set X)} (hl : Boxes l) {ε : ℝ≥0∞}
    (hj : ∀ᶠ j in atTop, ν.restrict (E j) (hits l r (G j)) ≤ ε) : ν.restrict S (hits l r F) ≤ ε := by
  have h1 := h.hits_liminf l hl univ ∅ .univ isOpen_empty
  simp only [preimage_univ, preimage_empty, empty_union, univ_inter] at h1
  exact h1.trans (liminf_le_of_frequently_le' hj.frequently)

end Stable
end CriticalFK.P595
