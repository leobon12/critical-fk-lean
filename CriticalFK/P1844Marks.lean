import CriticalFK.P1159Quiet
import CriticalFK.P560Reach

/-! P1844: a mark, or a combination of a mark with positive weight and another mark or a jump, is no jump time of a limit tree. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped NNReal ENNReal Classical
namespace CriticalFK.P1844
open I01 P1153 P1159

instance : IsProbabilityMeasure seedLaw := ⟨by simp [seedLaw]⟩

/-- Two marks with weights b > 0, c ≥ 0, of the same number or not, avoid a countable set. -/
theorem seeds_avoid {S : Set ℝ} (hS : S.Countable) (k k' : ℕ) (A : ℝ) {b c : ℝ} (hb : 0 < b) (hc : 0 ≤ c) :
    ∀ᵐ m ∂mosaicMarkLaw, A + b * m.1 (4, [], k) + c * m.1 (4, [], k') ∉ S := by
  have one : ∀ {A b : ℝ}, 0 < b → ∀ᵐ u ∂seedLaw, A + b * u ∉ S := fun {A b} hb =>
    ae_restrict_of_ae ((hS.preimage (f := fun u : ℝ => A + b * u) fun x y h => mul_left_cancel₀ hb.ne' (add_left_cancel h)).ae_notMem volume)
  refine Measure.quasiMeasurePreserving_fst.ae (p := fun s : Seeds => A + b * s (4, [], k) + c * s (4, [], k') ∉ S) ?_
  by_cases hk : k = k'
  · subst hk
    filter_upwards [(measurePreserving_eval_infinitePi (fun _ : SeedKey => seedLaw) (4, [], k)).quasiMeasurePreserving.ae
      (one (A := A) (add_pos_of_pos_of_nonneg hb hc))] with s hs
    rwa [add_mul, ← add_assoc] at hs
  · have hne : ((4, [], k) : SeedKey) ≠ (4, [], k') := fun h => hk (congrArg (fun x : SeedKey => x.2.2) h)
    have mp : MeasurePreserving (fun s : Seeds => (s (4, [], k), s (4, [], k'))) seedsLaw (seedLaw.prod seedLaw) :=
      ⟨(measurable_pi_apply _).prodMk (measurable_pi_apply _), Measure.infinitePi_map_eval_prod (P := fun _ : SeedKey => seedLaw) hne⟩
    refine mp.quasiMeasurePreserving.ae (p := fun u : ℝ × ℝ => A + b * u.1 + c * u.2 ∉ S) ?_
    have mS : MeasurableSet {u : ℝ × ℝ | A + b * u.1 + c * u.2 ∈ S} :=
      ((measurable_fst.const_mul b).const_add A |>.add (measurable_snd.const_mul c)) hS.measurableSet
    refine measure_eq_zero_iff_ae_notMem.1 (?_ : (seedLaw.prod seedLaw) {u : ℝ × ℝ | A + b * u.1 + c * u.2 ∈ S} = 0)
    rw [Measure.prod_apply_symm mS]
    refine lintegral_eq_zero_of_ae_eq_zero (.of_forall fun y => measure_eq_zero_iff_ae_notMem.2 ?_)
    filter_upwards [one (A := A + c * y) hb] with u hu h
    refine hu ?_
    have h : A + b * u + c * y ∈ S := h
    rwa [show A + c * y + b * u = A + b * u + c * y by ring]

variable {Ω : Type} [MeasurableSpace Ω]

/-- Fubini: a function of the marks which avoids every countable set, plus a multiple of a start or jump, is no jump. -/
theorem mix_ae {μ : Measure Ω} [SFinite μ] {f : Ω → S12.PrimaryInput} (hf : Measurable f) (a : S12.Address) {C : MosaicMarks → ℝ} (hC : Measurable C)
    (hd : ∀ S : Set ℝ, S.Countable → ∀ᵐ m ∂mosaicMarkLaw, C m ∉ S) (r : ℝ) :
    ∀ᵐ z ∂μ.prod mosaicMarkLaw, ∀ θ σ : ℝ≥0, (θ = 0 ∨ jumpAt a (f z.1, θ) ≠ 0) → (σ : ℝ) = C z.2 + r * θ → jumpAt a (f z.1, σ) = 0 := by
  have := P599.Cut.markLaw_sfinite
  let N : Set (Ω × MosaicMarks) := {z | ∃ p : ℝ≥0 × ℝ≥0, (z, p) ∈ {q : (Ω × MosaicMarks) × ℝ≥0 × ℝ≥0 |
    ((q.2.1 = 0 ∨ jumpAt a (f q.1.1, q.2.1) ≠ 0) ∧ jumpAt a (f q.1.1, q.2.2) ≠ 0) ∧ (q.2.2 : ℝ) = C q.1.2 + r * q.2.1}}
  have hN : NullMeasurableSet N (μ.prod mosaicMarkLaw) := by
    refine MoT.Pf.S18_N7m.nullMeasurableSet_proj _ ?_
    have m1 : Measurable fun q : (Ω × MosaicMarks) × ℝ≥0 × ℝ≥0 => q.2.1 := measurable_snd.fst
    have m2 : Measurable fun q : (Ω × MosaicMarks) × ℝ≥0 × ℝ≥0 => q.2.2 := measurable_snd.snd
    have mj : ∀ g : (Ω × MosaicMarks) × ℝ≥0 × ℝ≥0 → ℝ≥0, Measurable g → MeasurableSet {q | jumpAt a (f q.1.1, g q) ≠ 0} := fun g hg =>
      (((jumpAt_measurable a).comp ((hf.comp measurable_fst.fst).prodMk hg)) (measurableSet_singleton 0)).compl
    exact (((m1 (measurableSet_singleton 0)).union (mj _ m1)).inter (mj _ m2)).inter
      (measurableSet_eq_fun m2.coe_nnreal_real ((hC.comp measurable_fst.snd).add (m1.coe_nnreal_real.const_mul r)))
  have h0 : (μ.prod mosaicMarkLaw) N = 0 := by
    rw [Measure.prod_apply₀ hN]
    refine lintegral_eq_zero_of_ae_eq_zero (.of_forall fun ω => measure_eq_zero_iff_ae_notMem.2 ?_)
    have hj : {τ : ℝ≥0 | jumpAt a (f ω, τ) ≠ 0}.Countable := by
      rcases h : f ω a with u | v
      · simp [jumpAt, h]
      · simpa [jumpAt, h] using jumps_countable (path v)
    have hc : ((fun p : ℝ≥0 × ℝ≥0 => (p.2 : ℝ) - r * p.1) '' (({0} ∪ {τ | jumpAt a (f ω, τ) ≠ 0}) ×ˢ {τ | jumpAt a (f ω, τ) ≠ 0})).Countable :=
      (((countable_singleton 0).union hj).prod hj).image _
    filter_upwards [hd _ hc] with m hm
    rintro ⟨⟨θ, σ⟩, ⟨a1, a2⟩, a3⟩
    refine hm ⟨(θ, σ), ⟨a1, a2⟩, ?_⟩
    dsimp only at a3 ⊢
    rw [a3]; ring
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with z hz θ σ h1 h2
  by_contra h3
  exact hz ⟨(θ, σ), ⟨h1, h3⟩, h2⟩

end CriticalFK.P1844
#print axioms CriticalFK.P1844.mix_ae
