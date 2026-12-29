import CriticalFK.P25Mean

/-! P1142: variables which agree almost surely with a variable of a record. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory
open scoped ENNReal
namespace CriticalFK.P1142

/-- `X` has a version which is measurable for the record `𝒥`. -/
def Rec {Ω : Type} (𝒥 : MeasurableSpace Ω) [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → ℝ) :
    Prop := ∃ Z : Ω → ℝ, Measurable[𝒥] Z ∧ X =ᵐ[P] Z

theorem lim_meas {Ω : Type} [MeasurableSpace Ω] {Z : ℕ → Ω → ℝ} (h : ∀ n, Measurable (Z n)) :
    Measurable fun ω => limUnder atTop fun n => Z n ω :=
  (StronglyMeasurable.limUnder fun n => (h n).stronglyMeasurable).measurable

theorem add_meas {Ω : Type} [MeasurableSpace Ω] {Z Z' : Ω → ℝ} (h : Measurable Z)
    (h' : Measurable Z') : Measurable fun ω => Z ω + Z' ω := h.add h'

theorem ind_meas {Ω : Type} [MeasurableSpace Ω] {Z : Ω → ℝ} (h : Measurable Z) {E : Set Ω}
    (hE : MeasurableSet E) : Measurable (E.indicator Z) := h.indicator hE

theorem mul_meas {Ω : Type} [MeasurableSpace Ω] {Z : Ω → ℝ} (h : Measurable Z) (c : ℝ) :
    Measurable fun ω => Z ω * c := h.mul_const c

variable {Ω : Type} {𝒥 : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω}

theorem Rec.of_meas {X : Ω → ℝ} (h : Measurable[𝒥] X) : Rec 𝒥 P X := ⟨X, h, EventuallyEq.rfl⟩

theorem Rec.congr {X Y : Ω → ℝ} (h : Rec 𝒥 P X) (e : Y =ᵐ[P] X) : Rec 𝒥 P Y := by
  obtain ⟨Z, hZ, hX⟩ := h
  exact ⟨Z, hZ, e.trans hX⟩

theorem Rec.add {X Y : Ω → ℝ} (h : Rec 𝒥 P X) (h' : Rec 𝒥 P Y) :
    Rec 𝒥 P fun ω => X ω + Y ω := by
  obtain ⟨Z, hZ, hX⟩ := h
  obtain ⟨Z', hZ', hY⟩ := h'
  refine ⟨fun ω => Z ω + Z' ω, @add_meas Ω 𝒥 Z Z' hZ hZ', ?_⟩
  filter_upwards [hX, hY] with ω a b
  rw [a, b]

theorem Rec.sum {ι : Type*} (s : Finset ι) {X : ι → Ω → ℝ} (h : ∀ i ∈ s, Rec 𝒥 P (X i)) :
    Rec 𝒥 P fun ω => ∑ i ∈ s, X i ω := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Rec.of_meas (P := P) (@measurable_const _ _ _ 𝒥 (0 : ℝ))
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem Rec.indicator {X : Ω → ℝ} (h : Rec 𝒥 P X) {E : Set Ω} (hE : MeasurableSet[𝒥] E) :
    Rec 𝒥 P (E.indicator X) := by
  obtain ⟨Z, hZ, hX⟩ := h
  refine ⟨E.indicator Z, @ind_meas Ω 𝒥 Z hZ E hE, ?_⟩
  filter_upwards [hX] with ω a
  by_cases hω : ω ∈ E
  · rw [indicator_of_mem hω, indicator_of_mem hω, a]
  · rw [indicator_of_notMem hω, indicator_of_notMem hω]

theorem Rec.mul_const {X : Ω → ℝ} (h : Rec 𝒥 P X) (c : ℝ) : Rec 𝒥 P fun ω => X ω * c := by
  obtain ⟨Z, hZ, hX⟩ := h
  exact ⟨fun ω => Z ω * c, @mul_meas Ω 𝒥 Z hZ c,
    hX.mono fun ω a => by simp only; rw [a]⟩

/-- Almost sure limits. -/
theorem Rec.lim {X : ℕ → Ω → ℝ} {Y : Ω → ℝ} (h : ∀ n, Rec 𝒥 P (X n))
    (hl : ∀ᵐ ω ∂P, Tendsto (fun n => X n ω) atTop (𝓝 (Y ω))) : Rec 𝒥 P Y := by
  choose Z hZ hX using h
  refine ⟨fun ω => limUnder atTop fun n => Z n ω, ?_, ?_⟩
  · exact @lim_meas Ω 𝒥 Z hZ
  · filter_upwards [hl, ae_all_iff.2 hX] with ω a b
    refine (Tendsto.limUnder_eq ?_).symm
    exact a.congr fun n => b n

/-- Approximation in probability. -/
theorem Rec.approx [IsFiniteMeasure P] {Y : Ω → ℝ}
    (h : ∀ ε : ℝ≥0∞, 0 < ε → ε ≠ ⊤ → ∃ Z : Ω → ℝ, Rec 𝒥 P Z ∧
      P {ω | ε ≤ ENNReal.ofReal |Y ω - Z ω|} ≤ ε) : Rec 𝒥 P Y := by
  have hp : ∀ n : ℕ, (0 : ℝ≥0∞) < ((n : ℝ≥0∞) + 1)⁻¹ := fun n => by
    simp [ENNReal.add_eq_top]
  have ht : ∀ n : ℕ, ((n : ℝ≥0∞) + 1)⁻¹ ≠ ⊤ := fun n => by simp
  have hlim : Tendsto (fun n : ℕ => ((n : ℝ≥0∞) + 1)⁻¹) atTop (𝓝 0) := by
    have := ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)
    refine this.congr fun n => ?_
    simp
  choose Z hZ hb using fun n : ℕ => h _ (hp n) (ht n)
  have hm : TendstoInMeasure P Z atTop Y := by
    intro ε hε
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [hlim.eventually (gt_mem_nhds hε)] with n hn
    refine (measure_mono fun ω hω => ?_).trans (hb n)
    have h1 : ε ≤ edist (Z n ω) (Y ω) := hω
    rw [edist_dist, dist_comm, Real.dist_eq] at h1
    exact hn.le.trans h1
  obtain ⟨ns, -, hns⟩ := hm.exists_seq_tendsto_ae
  exact Rec.lim (fun n => hZ (ns n)) hns

end CriticalFK.P1142
