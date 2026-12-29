import CriticalFK.P502Reader
import CriticalFK.P502Interpolation
import CriticalFK.P502ObservationTopology

/-! P502: measurability of every numerical buffered-path observation. -/
noncomputable section
open MeasureTheory Set Topology
open scoped Classical ENNReal
namespace CriticalFK.P502
open I01

theorem accepted_marks_open {k : ℕ} (c : ST1.F (ST4.size k))
    (w : WalkCode) (q r : ℕ) (u : Seeds) :
    IsOpen {m : ST1.MarkTriple (ST1.representative c).1.val |
      w.Valid (⟨⟨c,m⟩,u⟩ : FiniteSample k) ∧
        (tests q r).Accepts (walkPoint (⟨⟨c,m⟩,u⟩ : FiniteSample k) w)} := by
  by_cases hv : ∃ m : ST1.MarkTriple (ST1.representative c).1.val,
      w.Valid (⟨⟨c,m⟩,u⟩ : FiniteSample k)
  · obtain ⟨m₀, hm₀⟩ := hv
    have hm (m : ST1.MarkTriple (ST1.representative c).1.val) :
        w.Valid (⟨⟨c,m⟩,u⟩ : FiniteSample k) := (valid_marks c w m₀ m u u).mp hm₀
    have hc := liftWalk_continuous (⟨⟨c,m₀⟩,u⟩ : FiniteSample k) w hm₀
    let F : ST1.MarkTriple (ST1.representative c).1.val → C(ℝ,ST1.Sphere) :=
      fun m => (ST4.uniformization (ST1.representative c).1 m).comp ⟨_, hc⟩
    have hF : Continuous F :=
      (ContinuousMap.continuous_precomp ⟨_, hc⟩).comp (P266.family_continuous _)
    have he : {m : ST1.MarkTriple (ST1.representative c).1.val |
        w.Valid (⟨⟨c,m⟩,u⟩ : FiniteSample k) ∧
          (tests q r).Accepts (walkPoint (⟨⟨c,m⟩,u⟩ : FiniteSample k) w)} =
        F ⁻¹' {p : C(ℝ,ST1.Sphere) | (tests q r).Accepts p} := by
      ext m
      simp only [mem_setOf_eq, hm, true_and, mem_preimage]
      have hf : walkPoint (⟨⟨c,m⟩,u⟩ : FiniteSample k) w = F m := by
        funext t
        exact walkPoint_eq _ _ _
      rw [hf]
    rw [he]
    exact (accepts_open _ (tests_open q r).1 (tests_open q r).2.1
      (tests_open q r).2.2).preimage hF
  · have he : {m : ST1.MarkTriple (ST1.representative c).1.val |
        w.Valid (⟨⟨c,m⟩,u⟩ : FiniteSample k) ∧
          (tests q r).Accepts (walkPoint (⟨⟨c,m⟩,u⟩ : FiniteSample k) w)} = ∅ := by
      ext m
      simp only [mem_setOf_eq, mem_empty_iff_false, iff_false, not_and]
      exact fun h => (hv ⟨m,h⟩).elim
    rw [he]
    exact isOpen_empty

theorem accepted_measurableSet {k : ℕ} (w : WalkCode) (q r : ℕ) :
    MeasurableSet {x : FiniteSample k |
      w.Valid x ∧ (tests q r).Accepts (walkPoint x w)} := by
  have h : MeasurableSet {s : ST1.Sample (ST4.size k) |
      w.Valid (s, (fun _ => 0)) ∧ (tests q r).Accepts (walkPoint (s, (fun _ => 0)) w)} := by
    apply sigma_measurableSet
    intro c
    exact (accepted_marks_open c w q r _).measurableSet
  exact h.preimage measurable_fst

theorem read_marks_measurableSet {k : ℕ} (c : ST1.F (ST4.size k))
    (w : WalkCode) (q r : ℕ) (u : Seeds) :
    MeasurableSet {m : ST1.MarkTriple (ST1.representative c).1.val |
      w.Valid (⟨⟨c,m⟩,u⟩ : FiniteSample k) ∧
        (tests q r).Reads (walkPoint (⟨⟨c,m⟩,u⟩ : FiniteSample k) w)} := by
  by_cases hv : ∃ m : ST1.MarkTriple (ST1.representative c).1.val,
      w.Valid (⟨⟨c,m⟩,u⟩ : FiniteSample k)
  · obtain ⟨m₀, hm₀⟩ := hv
    have hc := liftWalk_continuous (⟨⟨c,m₀⟩,u⟩ : FiniteSample k) w hm₀
    let F : ST1.MarkTriple (ST1.representative c).1.val → C(ℝ,ST1.Sphere) :=
      fun m => (ST4.uniformization (ST1.representative c).1 m).comp ⟨_, hc⟩
    have hF : Continuous F :=
      (ContinuousMap.continuous_precomp ⟨_, hc⟩).comp (P266.family_continuous _)
    let _ : MeasurableSpace C(ℝ,ST1.Sphere) := borel _
    have : BorelSpace C(ℝ,ST1.Sphere) := ⟨rfl⟩
    convert hF.measurable (reads_measurableSet q r) using 1
    ext m
    have hf : walkPoint (⟨⟨c,m⟩,u⟩ : FiniteSample k) w = F m := by
      funext t
      exact walkPoint_eq _ _ _
    simp only [mem_ofPred_eq, (valid_marks c w m₀ m u u).mp hm₀, true_and, mem_preimage, hf]
  · convert MeasurableSet.empty using 1
    ext m
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
    exact fun h => (hv ⟨m,h⟩).elim

theorem read_measurableSet {k : ℕ} (w : WalkCode) (q r : ℕ) :
    MeasurableSet {x : FiniteSample k |
      w.Valid x ∧ (tests q r).Reads (walkPoint x w)} := by
  have h : MeasurableSet {s : ST1.Sample (ST4.size k) |
      w.Valid (s, (fun _ => 0)) ∧ (tests q r).Reads (walkPoint (s, (fun _ => 0)) w)} := by
    apply sigma_measurableSet
    intro c
    exact read_marks_measurableSet c w q r _
  exact h.preimage measurable_fst

theorem measurable_iInf_prop {Ω : Type*} [MeasurableSpace Ω] {p : Ω → Prop}
    (hp : MeasurableSet {ω | p ω}) {f : Ω → ℝ≥0∞} (hf : Measurable f) :
    Measurable fun ω => ⨅ (_ : p ω), f ω := by
  have he : (fun ω => ⨅ (_ : p ω), f ω) = fun ω => if p ω then f ω else ∞ := by
    funext ω
    by_cases h : p ω <;> simp [h]
  rw [he]
  exact Measurable.ite hp hf measurable_const

theorem ObservationMeasurability_of : I01.ObservationMeasurability := by
  intro Ω _ x hx T j q k
  change Measurable fun ω =>
    ⨅ w : {w : WalkCode // w.Valid (x.finite j ω) ∧
      (tests q k).Reads (walkPoint (x.finite j ω) w)},
      ENNReal.ofReal ((w.val.steps.length:ℝ) / T (x.index j))
  simp only [iInf_subtype]
  apply Measurable.iInf
  intro w
  exact measurable_iInf_prop ((read_measurableSet w q k).preimage (hx j)) measurable_const

#print axioms ObservationMeasurability_of
end CriticalFK.P502
