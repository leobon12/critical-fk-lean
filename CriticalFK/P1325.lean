import CriticalFK.P1308Plan

/-! P1325: `P1308.Gap3`. The avoidance identities on the events `below (stab n) E` pass to every
event read from the random window `E` on which the support of the direction survives. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint LQGMetric
open scoped Classical ENNReal
namespace CriticalFK.P1325
open S10 P801 P1171 P1308

variable {Ω : Type} [mΩ : MeasurableSpace Ω]

/-- The event that the set `L` lies in the random open set. -/
def inside (L : Set ℂ) (E : Ω → Window) : Set Ω := {ω | L ⊆ points (E ω)}

omit mΩ in
theorem inside_union (L L' : Set ℂ) (E : Ω → Window) :
    inside (L ∪ L') E = inside L E ∩ inside L' E := by
  ext ω; exact union_subset_iff

theorem measurable_inside {L : Set ℂ} (hL : IsCompact L) {E : Ω → Window} (hE : Measurable E) :
    MeasurableSet (inside L E) := hE (MoT.S05M2.meas_sub hL)

/-- The compact containment events. -/
def events (E : Ω → Window) : Set (Set Ω) := {A | ∃ L : Set ℂ, IsCompact L ∧ A = inside L E}

omit mΩ in
theorem isPiSystem_events (E : Ω → Window) : IsPiSystem (events E) := by
  rintro _ ⟨L, hL, rfl⟩ _ ⟨L', hL', rfl⟩ _
  exact ⟨L ∪ L', hL.union hL', (inside_union L L' E).symm⟩

omit mΩ in
/-- They generate all events read from the window. -/
theorem comap_le (E : Ω → Window) :
    MeasurableSpace.comap E inferInstance ≤ MeasurableSpace.generateFrom (events E) := by
  have h : Measurable[MeasurableSpace.generateFrom (events E)] E :=
    (@MoT.S05M2.window_iff Ω (MeasurableSpace.generateFrom (events E)) E).2 fun q r _ =>
      MeasurableSpace.measurableSet_generateFrom ⟨_, isCompact_closedBall _ _, rfl⟩
  exact h.comap_le

/-- Stable neighbourhoods which shrink to a compact set. -/
theorem exists_shrink {L : Set ℂ} (hL : IsCompact L) {U : Window} (hLU : L ⊆ points U) :
    ∃ n : ℕ → ℕ, (∀ k, L ⊆ points (stab (n k)) ∧ closure (points (stab (n k))) ⊆ points U) ∧
      ∀ O : Set ℂ, IsOpen O → L ⊆ O → ∀ᶠ k in atTop, closure (points (stab (n k))) ⊆ O := by
  have h : ∀ k : ℕ, ∃ n, L ⊆ points (stab n) ∧
      closure (points (stab n)) ⊆ Metric.thickening (1 / ((k : ℝ) + 1)) L ∩ points U := fun k =>
    exists_stab hL (Metric.isOpen_thickening.inter U.isOpen)
      (subset_inter (Metric.self_subset_thickening Nat.one_div_pos_of_nat L) hLU)
  choose n h1 h2 using h
  refine ⟨n, fun k => ⟨h1 k, (h2 k).trans inter_subset_right⟩, fun O hO hLO => ?_⟩
  obtain ⟨δ, hδ, hs⟩ := hL.exists_thickening_subset_open hO hLO
  filter_upwards [(tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually (gt_mem_nhds hδ)]
    with k hk
  exact ((h2 k).trans inter_subset_left).trans ((Metric.thickening_mono hk.le L).trans hs)

variable {P : Measure Ω} {E : Ω → Window} {U : Window} {Z : Ω → ℂ}

/-- An integral which vanishes on the avoidance events around `K` vanishes on the containment
events of all compact sets which contain `K`. -/
theorem zero_inside (hE : Measurable E) (hEU : ∀ᵐ ω ∂P, E ω ≤ U) (hZ : Integrable Z P) {K : Set ℂ}
    (h : ∀ n, closure (points (stab n)) ⊆ points U → K ⊆ points (stab n) →
      ∫ ω in below (stab n) E, Z ω ∂P = 0) {L : Set ℂ} (hL : IsCompact L) (hKL : K ⊆ L) :
    ∫ ω in inside L E, Z ω ∂P = 0 := by
  by_cases hLU : L ⊆ points U
  swap
  · refine setIntegral_measure_zero _ ?_
    refine measure_mono_null (fun ω (hω : L ⊆ points (E ω)) => ?_) (ae_iff.1 hEU)
    exact fun hle => hLU (hω.trans hle)
  obtain ⟨n, hn, hO⟩ := exists_shrink hL hLU
  have hm : ∀ k, MeasurableSet (below (stab (n k)) E) := fun k =>
    measurable_inside (stab_stable (n k)).2.isCompact_closure hE
  have ht : Tendsto (fun k => ∫ ω, (below (stab (n k)) E).indicator Z ω ∂P) atTop
      (𝓝 (∫ ω, (inside L E).indicator Z ω ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun ω => ‖Z ω‖)
      (fun k => hZ.aestronglyMeasurable.indicator (hm k)) hZ.norm
      (fun k => ae_of_all _ fun ω => norm_indicator_le_norm_self _ _) (ae_of_all _ fun ω => ?_)
    refine tendsto_const_nhds.congr' ?_
    by_cases hω : ω ∈ inside L E
    · filter_upwards [hO _ (E ω).isOpen hω] with k hk
      rw [indicator_of_mem hω, indicator_of_mem (show ω ∈ below (stab (n k)) E from hk)]
    · refine Eventually.of_forall fun k => ?_
      show _ = (below (stab (n k)) E).indicator Z ω
      rw [indicator_of_notMem hω, indicator_of_notMem fun hk : ω ∈ below (stab (n k)) E =>
        hω (((hn k).1.trans subset_closure).trans hk)]
  have h0 : ∀ k, ∫ ω, (below (stab (n k)) E).indicator Z ω ∂P = 0 := fun k => by
    rw [integral_indicator (hm k)]
    exact h _ (hn k).2 (hKL.trans (hn k).1)
  simp only [h0] at ht
  rw [← integral_indicator (measurable_inside hL hE)]
  exact (tendsto_nhds_unique ht tendsto_const_nhds)

/-- The monotone class step. -/
theorem zero_event (hE : Measurable E) (hEU : ∀ᵐ ω ∂P, E ω ≤ U) (hZ : Integrable Z P) {K : Set ℂ}
    (hK : IsCompact K) (h : ∀ n, closure (points (stab n)) ⊆ points U → K ⊆ points (stab n) →
      ∫ ω in below (stab n) E, Z ω ∂P = 0) {A : Set Ω}
    (hA : MeasurableSet[MeasurableSpace.comap E inferInstance] A)
    (hAK : ∀ ω ∈ A, K ⊆ points (E ω)) : ∫ ω in A, Z ω ∂P = 0 := by
  have hB := measurable_inside hK hE
  have hle : MeasurableSpace.generateFrom (events E) ≤ mΩ := by
    refine MeasurableSpace.generateFrom_le ?_
    rintro _ ⟨L, hL, rfl⟩
    exact measurable_inside hL hE
  have hZ' : Integrable Z (P.restrict (inside K E)) := hZ.integrableOn
  have key : ∀ s, MeasurableSet[MeasurableSpace.generateFrom (events E)] s →
      ∫ ω in s, Z ω ∂(P.restrict (inside K E)) = 0 := by
    intro s hs
    refine MeasurableSpace.induction_on_inter (m := MeasurableSpace.generateFrom (events E))
      (C := fun s _ => ∫ ω in s, Z ω ∂(P.restrict (inside K E)) = 0) rfl (isPiSystem_events E)
      (by simp) ?_ ?_ ?_ s hs
    · rintro _ ⟨L, hL, rfl⟩
      rw [Measure.restrict_restrict (measurable_inside hL hE), ← inside_union]
      exact zero_inside hE hEU hZ h (hL.union hK) subset_union_right
    · intro t ht h0
      rw [setIntegral_compl (hle t ht) hZ', h0, sub_zero]
      exact zero_inside hE hEU hZ h hK subset_rfl
    · intro f hd hf h0
      rw [integral_iUnion (fun i => hle _ (hf i)) hd hZ'.integrableOn]
      simp [h0]
  have hAm := comap_le E A hA
  have h1 := key A hAm
  rwa [Measure.restrict_restrict (hle A hAm), inter_eq_self_of_subset_left (show A ⊆ inside K E from hAK)] at h1

/-- The defect of the character identity. -/
def defect (h : Ω → Fld U) (θ χ : Test U) (a : ℝ) (ω : Ω) : ℂ :=
  cis (h ω (χ + a • lap U θ)) - factor θ χ a * cis (h ω χ)

variable [IsFiniteMeasure P] {h : Ω → Fld U}

theorem cis_int (hh : Measurable h) (φ : Test U) : Integrable (fun ω => cis (h ω φ)) P :=
  P1155.cis_int ((measurable_distOn_apply φ).comp hh)

theorem defect_int (hh : Measurable h) (θ χ : Test U) (a : ℝ) :
    Integrable (defect h θ χ a) P := (cis_int hh _).sub ((cis_int hh _).const_mul _)

theorem directionOn_iff (hh : Measurable h) (θ : Test U) (A : Set Ω) :
    DirectionOn P U h θ A ↔ ∀ (a : ℝ) (χ : Test U), ∫ ω in A, defect h θ χ a ω ∂P = 0 := by
  refine forall_congr' fun a => forall_congr' fun χ => ?_
  have e : ∫ ω in A, defect h θ χ a ω ∂P = (∫ ω in A, cis (h ω (χ + a • lap U θ)) ∂P) -
      factor θ χ a * ∫ ω in A, cis (h ω χ) ∂P := by
    rw [← integral_const_mul]
    exact integral_sub (cis_int hh _).integrableOn ((cis_int hh _).const_mul _).integrableOn
  rw [e, sub_eq_zero]

/-- **The third piece of the plan of P1308.** -/
theorem Gap3_of : CriticalFK.P1308.Gap3 := by
  intro U Ω _ P _ h E hh hE hEU hav θ A hA hAθ
  rw [directionOn_iff hh]
  intro a χ
  exact zero_event hE hEU (defect_int hh θ χ a) θ.hasCompactSupport.isCompact
    (fun n hn hθ => (directionOn_iff hh θ _).1 (hav n hn θ hθ) a χ) hA hAθ

#print axioms Gap3_of
end CriticalFK.P1325
