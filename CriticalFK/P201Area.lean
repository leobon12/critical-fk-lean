import CriticalFK.P201Branch
import CriticalFK.P201Mono
import QuantumZipper.Proofs.Complex.JSArea

/-! P201: the area of the nodes which are not final, in the unit disc: the sum over nodes none of which
is below another is at most the area which the final cells of the first generations do not fill; the mean
of this area tends to zero. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace IGBlueprint
open scoped ENNReal Classical
namespace CriticalFK.P201
open CriticalFK.P25 hiding Typed

/-- The conformal map onto the unit disc. -/
def F0 (z : ℂ) : ℂ := cayley (IGBlueprint.pt z)

theorem F0_diff : DifferentiableOn ℂ F0 H := by
  have : DifferentiableOn ℂ (fun z : ℂ => (z - Complex.I) / (z + Complex.I)) H :=
    ((differentiable_id.sub_const _).differentiableOn).div ((differentiable_id.add_const _).differentiableOn)
      fun z hz h => by
        have h0 : 0 < z.im := hz
        have := congrArg Complex.im h
        simp at this; linarith
  exact this

theorem F0_inj : InjOn F0 H := fun a ha b hb h =>
  OnePoint.coe_injective (MoT.S26F.cayley_inj (subset_closure ⟨a, ha, rfl⟩) (subset_closure ⟨b, hb, rfl⟩) h)

theorem F0_ball : F0 '' H ⊆ ball 0 1 := by
  rintro _ ⟨z, hz, rfl⟩
  rw [mem_ball_zero_iff]; exact MoT.S26TR7.norm_cayley ⟨z, hz, rfl⟩

/-- The area in the disc. -/
def mu0 : Measure ℂ := (volume.restrict H).withDensity fun z => ‖deriv F0 z‖ₑ ^ 2

theorem meas_d0 : Measurable fun z : ℂ => ‖deriv F0 z‖ₑ ^ 2 := (measurable_deriv F0).enorm.pow_const 2

theorem mu0_eq {A : Set ℂ} (hA : IsOpen A) (hAH : A ⊆ H) : mu0 A = volume (F0 '' A) := by
  unfold mu0
  rw [withDensity_apply _ hA.measurableSet, Measure.restrict_restrict hA.measurableSet, inter_eq_left.2 hAH]
  exact (QuantumZipper.JS.volume_image_eq_lintegral_normSq_deriv hA (F0_diff.mono hAH) (F0_inj.mono hAH)).symm

theorem mu0_fin : IsFiniteMeasure mu0 := ⟨by
  have hHo : IsOpen H := QuantumZipper.isOpen_H
  have h1 : mu0 univ = mu0 H := by
    unfold mu0
    rw [withDensity_apply _ MeasurableSet.univ, withDensity_apply _ hHo.measurableSet,
      Measure.restrict_univ, Measure.restrict_restrict hHo.measurableSet, inter_self]
  rw [h1, mu0_eq hHo subset_rfl]
  exact (measure_mono F0_ball).trans_lt measure_ball_lt_top⟩

theorem ae_mu0 {p : ℂ → Prop} (h : ∀ z ∈ H, p z) : ∀ᵐ z ∂mu0, p z :=
  (withDensity_absolutelyContinuous _ _).ae_le ((ae_restrict_iff' QuantumZipper.isOpen_H.measurableSet).2
    (ae_of_all _ h))

/-- The chart of a node in the disc. -/
def Fn (f : SphereMap) (z : ℂ) : ℂ := F0 (localCoord f z)

theorem Fn_diff {f : SphereMap} (hf : Gd f) : DifferentiableOn ℂ (Fn f) H :=
  F0_diff.comp hf.diff fun _ hz => (hf.coe hz).1

theorem Fn_inj {f : SphereMap} (hf : Gd f) : InjOn (Fn f) H :=
  F0_inj.comp hf.injOn fun _ hz => (hf.coe hz).1

theorem Fn_area {f : SphereMap} (hf : Gd f) : volume (Fn f '' H) = mu0 (V f) := by
  rw [mu0_eq hf.V_open hf.V_sub, V, image_image]; rfl

theorem Fn_eq {f : SphereMap} (hf : Gd f) {z : ℂ} (hz : z ∈ H) : Fn f z = cayley (f (IGBlueprint.pt z)) := by
  rw [(hf.coe hz).2]; rfl

variable {T : Tr} {p : Ps} {τ : Nd → Ty} {B : ℝ}

/-- The nodes which are not final before the generation `n + 1`. -/
def Nn (p : Ps) (τ : Nd → Ty) (n : ℕ) : Set Nd := {ν | ¬ (p.Leaf (τ ν) ∧ ν.length ≤ n)}

/-- The part which is not yet filled. -/
def Un (T : Tr) (p : Ps) (τ : Nd → Ty) (n : ℕ) (ω : Om) : Set ℂ := H \ T.rg (Nn p τ n) ω

theorem V_Un (hT : Typed T p τ 0) (h : T.Ok B) {ν : Nd} (hν : ¬ p.Leaf (τ ν)) {n : ℕ} (hn : n ≤ ν.length) {ω : Om}
    (hω : ω ∈ T.ex ν) : V (T.ch ν ω) ⊆ Un T p τ n ω := by
  intro z hz
  refine ⟨(h.gd ν ω).V_sub hz, fun hr => ?_⟩
  simp only [Tr.rg, mem_iUnion] at hr
  obtain ⟨κ, hκ, hzκ⟩ := hr
  obtain ⟨h1, h2⟩ : p.Leaf (τ κ) ∧ κ.length ≤ n := not_not.1 hκ.1.2
  obtain ⟨l, rfl⟩ := tail_of h ⟨hκ.2, hzκ⟩ ⟨hω, hz⟩ (h2.trans hn)
  exact hν (by rw [hT.leaf_app h1 l]; exact h1)

/-- **The sum over an antichain.** -/
theorem anti_sum (hT : Typed T p τ 0) (h : T.Ok B) {K : Set Nd} {n : ℕ} (hK : ∀ ν ∈ K, ¬ p.Leaf (τ ν) ∧ n ≤ ν.length)
    (hA : ∀ ν ∈ K, ∀ l : Nd, l ≠ [] → l ++ ν ∉ K) (ω : Om) :
    ∑' ν : Nd, (if ν ∈ K ∧ ω ∈ T.ex ν then mu0 (V (T.ch ν ω)) else 0) ≤ mu0 (Un T p τ n ω) := by
  let W : Nd → Set ℂ := fun ν => if ν ∈ K ∧ ω ∈ T.ex ν then V (T.ch ν ω) else ∅
  have e : ∀ ν, (if ν ∈ K ∧ ω ∈ T.ex ν then mu0 (V (T.ch ν ω)) else 0) = mu0 (W ν) := fun ν => by
    simp only [W]; split_ifs <;> simp
  have hW : ∀ {ν z}, z ∈ W ν → ν ∈ K ∧ T.on z ν ω := fun {ν z} hz => by
    simp only [W] at hz
    split_ifs at hz with h1
    · exact ⟨h1.1, h1.2, hz⟩
    · exact absurd hz (notMem_empty z)
  simp only [e]
  rw [← measure_iUnion]
  · refine measure_mono (iUnion_subset fun ν z hz => ?_)
    obtain ⟨h1, h2⟩ := hW hz
    exact V_Un hT h (hK ν h1).1 (hK ν h1).2 h2.1 h2.2
  · intro ν κ hne
    refine disjoint_left.2 fun z h1 h2 => ?_
    obtain ⟨a1, a2⟩ := hW h1
    obtain ⟨b1, b2⟩ := hW h2
    rcases le_total ν.length κ.length with hl | hl
    · obtain ⟨l, rfl⟩ := tail_of h a2 b2 hl
      exact hA ν a1 l (fun e => hne (by simp [e])) b1
    · obtain ⟨l, rfl⟩ := tail_of h b2 a2 hl
      exact hA κ b1 l (fun e => hne (by simp [e])) a1
  · intro ν
    simp only [W]
    split_ifs
    · exact (h.gd ν ω).V_open.measurableSet
    · exact MeasurableSet.empty

theorem meas_Un (h : T.Ok B) (n : ℕ) : MeasurableSet {q : Om × ℂ | q.2 ∈ Un T p τ n q.1} :=
  (measurable_snd QuantumZipper.isOpen_H.measurableSet).diff (h.meas_rg _)

/-- **The unfilled area tends to zero in the mean.** -/
theorem lim_Un (hT : Typed T p τ 0) (h : T.Ok B) :
    Tendsto (fun n => ∫⁻ ω, mu0 (Un T p τ n ω) ∂T.P) atTop (𝓝 0) := by
  have hP := h.prob
  have hf := mu0_fin
  have e : ∀ n, ∫⁻ ω, mu0 (Un T p τ n ω) ∂T.P = ∫⁻ z, T.P {ω | z ∈ Un T p τ n ω} ∂mu0 := fun n =>
    (Measure.prod_apply (μ := T.P) (ν := mu0) (meas_Un h n)).symm.trans (Measure.prod_apply_symm (meas_Un h n))
  have hmono : ∀ {m n} (_ : m ≤ n) (ω : Om), Un T p τ n ω ⊆ Un T p τ m ω := fun {m n} hmn ω z hz => by
    refine ⟨hz.1, fun hr => hz.2 ?_⟩
    simp only [Tr.rg, mem_iUnion] at hr ⊢
    obtain ⟨κ, hκ, hzκ⟩ := hr
    obtain ⟨h1, h2⟩ : p.Leaf (τ κ) ∧ κ.length ≤ m := not_not.1 hκ.1.2
    have h3 : κ ∉ Nn p τ n := not_not.2 ⟨h1, h2.trans hmn⟩
    refine ⟨κ, ⟨⟨?_, h3⟩, hκ.2⟩, hzκ⟩
    have key : ∀ ι : Nd, Tr.tl (Nn p τ m) ι → Tr.tl (Nn p τ n) ι ∨ ∃ l κ', ι = l ++ κ' ∧ l ≠ [] ∧ p.Leaf (τ κ') := by
      intro ι
      induction ι with
      | nil => exact fun _ => Or.inl trivial
      | cons i ι ih =>
        rintro ⟨g1, g2⟩
        rcases ih g1 with g3 | ⟨l, κ', rfl, -, g4⟩
        · by_cases g5 : ι ∈ Nn p τ n
          · exact Or.inl ⟨g3, g5⟩
          · exact Or.inr ⟨[i], ι, rfl, by simp, (not_not.1 g5).1⟩
        · exact Or.inr ⟨i :: l, κ', rfl, by simp, g4⟩
    rcases key κ hκ.1.1 with g | ⟨l, κ', rfl, g1, g2⟩
    · exact g
    · exact absurd (tl_mem g1 hκ.1.1) (show κ' ∉ Nn p τ m from not_not.2 ⟨g2, by
        have := h2; rw [List.length_append] at this; omega⟩)
  simp only [e]
  have hlim : ∀ᵐ z ∂mu0, Tendsto (fun n => T.P {ω | z ∈ Un T p τ n ω}) atTop (𝓝 0) := ae_mu0 fun z hz => by
    have hm : ∀ n, MeasurableSet {ω | z ∈ Un T p τ n ω} := fun n => measurable_prodMk_right (meas_Un h n)
    have h1 := tendsto_measure_iInter_atTop (μ := T.P) (s := fun n => {ω | z ∈ Un T p τ n ω})
      (fun n => (hm n).nullMeasurableSet) (fun m n hmn ω hω => hmono hmn ω hω) ⟨0, measure_ne_top _ _⟩
    have h2 : T.P (⋂ n, {ω | z ∈ Un T p τ n ω}) = 0 := by
      refine measure_mono_null (fun ω hω => ?_) (ae_iff.1 (hT.reach h hz))
      rintro ⟨ν, -, h3, h4⟩
      have h5 := (mem_iInter.1 hω ν.length).2
      rcases P25.Typed.first h (A := Nn p τ ν.length) h4 with h6 | ⟨κ, h6, h7⟩
      · exact h5 (mem_iUnion.2 ⟨ν, mem_iUnion.2 ⟨⟨⟨h6, not_not.2 ⟨h3, le_rfl⟩⟩, h4.1⟩, h4.2⟩⟩)
      · exact h5 (mem_iUnion.2 ⟨κ, mem_iUnion.2 ⟨h6, h7⟩⟩)
    rwa [h2] at h1
  have h3 := tendsto_lintegral_of_dominated_convergence (μ := mu0) (fun _ => (1 : ℝ≥0∞))
    (F := fun n z => T.P {ω | z ∈ Un T p τ n ω}) (f := fun _ => 0)
    (fun n => measurable_measure_prodMk_right (meas_Un h n)) (fun n => ae_of_all _ fun z => prob_le_one)
    (by rw [lintegral_one]; exact measure_ne_top _ _) hlim
  rwa [lintegral_zero] at h3

end CriticalFK.P201
