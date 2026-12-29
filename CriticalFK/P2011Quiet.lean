import CriticalFK.P2011Chart
import CriticalFK.P1311Fan

/-! P2011, two facts for the assembly `GapLevel_plan` (repaired `P1491.Traced`, `P1491.Caught`): almost surely the path of the root step does not jump at a rational
time in the unit of the pair (`pair_quiet`: the common length has no atoms), and every paired sample has the base of its design (`paired_base`). -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped Classical BigOperators ENNReal NNReal
namespace CriticalFK.P2011
open I01 P579 P1491 S48

theorem isJump_measurable : MeasurableSet {p : S07.CornerPath × (ℝ≥0 × S07.Side) | S07.IsJump p.1 p.2} := by
  have h : Measurable fun p : S07.CornerPath × (ℝ≥0 × S07.Side) => S07.sideJump p.1 p.2.2 p.2.1 :=
    P662.measurable_jump_side.comp (measurable_fst.snd.prodMk measurable_snd)
  exact (measurableSet_lt measurable_const measurable_snd.fst).inter
    ((measurableSet_lt measurable_snd.fst.coe_nnreal_ennreal measurable_fst.fst).inter (h (measurableSet_singleton 0)).compl)

theorem jumps_countable (v : S07.CornerPath) (a : S07.Side) : {t : ℝ≥0 | S07.IsJump v (t, a)}.Countable := by
  refine (countable_range fun n => ((S07.jumpEnumeration v n).getD (0, a)).1).mono fun t ht => ?_
  obtain ⟨n, hn⟩ := ((P142.isJumpEnumeration.2 v).1 (t, a)).1 ht
  exact ⟨n, by simp [hn]⟩

/-- **No jump at a rational time.** The time `q / (s / a)` moves with the common length `s`, whose law has no atoms, and a path has countably many jumps. -/
theorem pair_quiet {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] {T : TreeSpace Ω} {Φ : FanSpace T Z} (h : IsFan Φ) (red : Bool) (a : ℝ) :
    ∀ᵐ q ∂pairFanLaw Φ, ∀ t : ℚ, 0 < t → ∀ b, ¬ S07.IsJump (stepOf Φ q red).path (Real.toNNReal ((t : ℝ) / (q.1 / a)), b) := by
  have := h.2.2.2.1
  have hd := P661.mixedLength_diffuse
  have s1 : SFinite mixedLength := by unfold mixedLength S09.normalizedFinite; infer_instance
  refine ae_all_iff.2 fun t => ?_
  by_cases ht : 0 < t
  swap
  · exact .of_forall fun _ h => absurd h ht
  have key : ∀ b, ∀ᵐ q ∂pairFanLaw Φ, ¬ S07.IsJump (stepOf Φ q red).path (Real.toNNReal ((t : ℝ) / (q.1 / a)), b) := fun b => by
    have m1 : Measurable fun q : ℝ × (Bool → Z) => (stepOf Φ q red).path :=
      h.1.2.2.1.comp ((h.2.2.2.2.1 []).comp ((measurable_pi_apply red).comp measurable_snd))
    have m2 : Measurable fun q : ℝ × (Bool → Z) => ((stepOf Φ q red).path, ((Real.toNNReal ((t : ℝ) / (q.1 / a)), b) : ℝ≥0 × S07.Side)) :=
      m1.prodMk ((by fun_prop : Measurable fun q : ℝ × (Bool → Z) => Real.toNNReal ((t : ℝ) / (q.1 / a))).prodMk measurable_const)
    have hS := m2 isJump_measurable
    suffices h0 : pairFanLaw Φ ((fun q : ℝ × (Bool → Z) => ((stepOf Φ q red).path, ((Real.toNNReal ((t : ℝ) / (q.1 / a)), b) : ℝ≥0 × S07.Side))) ⁻¹'
        {p | S07.IsJump p.1 p.2}) = 0 from measure_eq_zero_iff_ae_notMem.1 h0
    unfold pairFanLaw
    rw [Measure.prod_apply_symm hS]
    refine (lintegral_congr fun f => ?_).trans lintegral_zero
    let v : S07.CornerPath := (T.step (Φ.node (f red) [])).path
    have hc : mixedLength ((fun u : ℝ≥0 => (t : ℝ) / u * a) '' {u | S07.IsJump v (u, b)}) = 0 := ((jumps_countable v b).image _).measure_zero _
    refine measure_mono_null (fun s hs => ?_) hc
    have hj : S07.IsJump v (Real.toNNReal ((t : ℝ) / (s / a)), b) := hs
    refine ⟨_, hj, ?_⟩
    have h0 : 0 < (t : ℝ) / (s / a) := Real.toNNReal_pos.1 hj.1
    have h1 : s / a ≠ 0 := fun h => by rw [h, div_zero] at h0; exact h0.false
    have h2 : a ≠ 0 := fun h => h1 (by rw [h, div_zero])
    have h3 : (t : ℝ) ≠ 0 := by exact_mod_cast ht.ne'
    change (t : ℝ) / (Real.toNNReal ((t : ℝ) / (s / a)) : ℝ) * a = s
    rw [Real.coe_toNNReal _ h0.le]
    field_simp
  exact (ae_all_iff.2 key).mono fun q hq _ => hq

/-- **The base** of a paired sample is that of its design. -/
theorem paired_base (red : Bool) (e : PassageCase) (δ : TargetedDesign) (r P : ℝ) :
    ∀ᵐ w ∂pairedLaw red e δ r P, w.2.base = ⌊(δ.time : ℝ) * r⌋₊ := by
  let S : Set TargetedSample := {y | y.base = ⌊(δ.time : ℝ) * r⌋₊}
  have h0 : pairedLaw red e δ r P (Prod.snd ⁻¹' Sᶜ) = 0 := by
    rw [P1490.paired_snd]
    refine (lintegral_congr fun z => ?_).trans lintegral_zero
    have hm : ∀ y, y ∈ S → targetedInner e r y Sᶜ = 0 := fun y hy => by
      unfold targetedInner
      rw [Measure.map_apply .of_discrete .of_discrete]
      refine measure_mono_null (fun w hw => ?_) measure_empty
      exact absurd hy hw
    rw [H19.inner, Measure.bind_apply .of_discrete (Measurable.of_discrete).aemeasurable, exploreMain,
      lintegral_map .of_discrete .of_discrete]
    exact (lintegral_congr fun w => hm _ rfl).trans lintegral_zero
  exact measure_eq_zero_iff_ae_notMem.1 h0 |>.mono fun w hw => not_not.1 hw

end CriticalFK.P2011
#print axioms CriticalFK.P2011.pair_quiet
#print axioms CriticalFK.P2011.paired_base
