import CriticalFK.P539Regauge
import CriticalFK.P705State
import CriticalFK.P705Sides
import CriticalFK.P192Limit
import CriticalFK.P192LimitSet

/-! P539: the almost sure facts about the marked limit sphere, and the event of opposite ends has positive measure. -/
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P539
open I01 S09 ST3

local instance : PolishSpace ST3.Loop := ST3.loop_polish
local instance : PolishSpace ST3.LoopCollection := ST3.collection_polish

theorem side_measurable (η : Loop) (b : Bool) : MeasurableSet (S08.sideDomain η b) := by
  have h : Measurable fun p : ST3.Sphere => (((η,b),p) : (ST3.Loop × Bool) × ST3.Sphere) := measurable_prodMk_left
  exact h P170.measurableSet_side

theorem nonempty_loops (hC : S02.CLE4SphereLaw) : ∀ᵐ Γ ∂(cle4Law : Measure LoopCollection), Nonempty (Occurrence Γ) := by
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hC.2.2.2.2] with Γ b
  by_contra hc
  apply b
  have hz : ∀ l, Γ.multiplicity l = 0 := by
    intro l
    by_contra hl
    exact hc ⟨⟨(l, 0), Nat.pos_of_ne_zero hl⟩⟩
  obtain ⟨m, hm⟩ := Γ
  have : m = fun _ => 0 := funext hz
  subst this
  rfl

theorem marks_separate {a : ST2.State} {A B : Set ST3.Sphere} (hA : (a.2 : Measure ST3.Sphere) A ≠ 0)
    (hB : (a.2 : Measure ST3.Sphere) B ≠ 0) {p : (Fin 3 → ST3.Sphere) → Prop}
    (h : ∀ᵐ q ∂ST2.threeAreaMarks (a.2 : Measure ST2.Sphere), p q) : ∃ q, p q ∧ q 0 ∈ A ∧ q 2 ∈ B := by
  have hm : Measurable fun q : ST2.Sphere × ST2.Sphere × ST2.Sphere => (![q.1, q.2.1, q.2.2] : Fin 3 → ST2.Sphere) :=
    measurable_pi_iff.2 fun i => by fin_cases i <;> simp <;> fun_prop
  have h1 := ae_of_ae_map hm.aemeasurable h
  have h2 : ((a.2 : Measure ST3.Sphere).prod ((a.2 : Measure ST3.Sphere).prod (a.2 : Measure ST3.Sphere)))
      (A ×ˢ (univ ×ˢ B)) ≠ 0 := by
    rw [Measure.prod_prod, Measure.prod_prod, measure_univ, one_mul]
    exact mul_ne_zero hA hB
  obtain ⟨q, hq, hq'⟩ := (frequently_ae_iff.2 (show _ ≠ (0 : ℝ≥0∞) from h2)).and_eventually h1 |>.exists
  exact ⟨_, hq', hq.1, hq.2.2⟩

/-- Opposite ends have positive measure. -/
theorem ends_positive (hC : S02.CLE4SphereLaw) (h9 : S08.P5_9) : sphereMarkedLaw {z | OrdinaryEnds z} ≠ 0 := by
  intro h0
  have h : ∀ᵐ z ∂sphereMarkedLaw, ¬ OrdinaryEnds z := measure_eq_zero_iff_ae_notMem.1 h0
  rw [P192.sphereMarkedLaw_eq] at h
  have h1 : ∀ᵐ s ∂sphereSamplingLaw, ∀ i : Occurrence s.1.2, ¬ OrdinaryEnds (s,occurrenceLoop i,false) := by
    filter_upwards [Measure.ae_ae_of_ae_bind P192.measurable_limMark.aemeasurable h] with s hs i hi
    have h2 := Measure.ae_ae_of_ae_prod (ae_of_ae_map measurable_prodMk_left.aemeasurable hs)
    have h3 := (P189.ae_counting (p := fun η => ∀ᵐ b ∂S08.fairSide, ¬ OrdinaryEnds (s,η,b))).1 h2 i
    have h4 : S08.fairSide {false} = 0 := by
      refine measure_mono_null (fun b hb => ?_) (ae_iff.1 h3)
      rw [mem_singleton_iff.1 hb]
      exact fun h => h hi
    simp [S08.fairSide] at h4
  have h2 := P705.base_of_sample (p := fun a => ∀ i : Occurrence a.2, ∀ b,
    0 < (a.1.2 : Measure ST3.Sphere) (S08.sideDomain (occurrenceLoop i) b))
      ((P192.loops_two_sided h9).mono fun y hy i => (P192.two_sided_facts (hy i)).2.2)
  have h3 : ∀ᵐ a ∂P705.baseLaw, Nonempty (Occurrence a.2) := Measure.quasiMeasurePreserving_snd.ae (nonempty_loops hC)
  obtain ⟨a, h4, h5, ⟨i⟩⟩ :=
    ((Measure.ae_ae_of_ae_bind P189.sampling_measurable.aemeasurable h1).and (h2.and h3)).exists
  obtain ⟨q, h6, h7, h8⟩ := marks_separate (h5 i false).ne' (h5 i true).ne'
    (ae_of_ae_map measurable_prodMk_left.aemeasurable h4)
  exact h6 i ⟨rfl, Or.inl ⟨h7, h8⟩⟩

/-- What is used about the limit sphere, with the Borel version `L` of the length and the reader `ρ` of the state. -/
structure Facts (L : ST2.State × Loop → ℝ) (ρ : ST2.SphereProbability → ST2.State) (S : SphereMarked) : Prop where
  good : GoodLimit S
  first : S.1.2 0 ∉ S.2.1.trace
  last : S.1.2 2 ∉ S.2.1.trace
  length : intrinsicLength S.1.1.1 S.2.1 = L (S.1.1.1,S.2.1)
  state : ρ (P513.normalized S.1).1.2 = (P513.normalized S.1).1

theorem facts_ae (hP : S01.P2_9) (hC : S02.CLE4SphereLaw) (h9 : S08.P5_9) :
    ∃ (L : ST2.State × Loop → ℝ) (ρ : ST2.SphereProbability → ST2.State), Measurable L ∧ Measurable ρ ∧
      ∀ᵐ z ∂sphereMarkedLaw, z.2.2 = false → Facts L ρ z := by
  obtain ⟨⟨L, hL, h1, h2⟩, -, -, h3⟩ : IntrinsicLengthCorrect := P189.length_core h9.1 P192.intrinsic_version_closed
  obtain ⟨ρ, hρ, h4⟩ := P705.StateFromArea_of hP hC
  rw [P701.normalized_eq] at h4
  refine ⟨L, ρ, hL, hρ, ?_⟩
  filter_upwards [h2, P192.marked_is_loop, P192.marked_of_sample (P705.good_sample hC h9), P192.marked_of_sample h3,
    P192.marked_of_sample h4, P192.marked_of_sample (P192.loops_two_sided h9)] with z k1 k2 k3 k4 k5 k6 hz
  obtain ⟨i, hi⟩ := k2
  refine ⟨⟨k3.1, fun i => (k3.2 i).1, fun i => (k3.2 i).2.1, fun i => (P192.two_sided_facts (k6 i)).2.1, k4, ⟨i, hi⟩, hz⟩,
    ?_, ?_, k1, k5⟩
  · rw [← hi]; exact (k3.2 i).2.2.1
  · rw [← hi]; exact (k3.2 i).2.2.2

end CriticalFK.P539
