import CriticalFK.P1349Trace
import CriticalFK.P1349Geometry
import CriticalFK.P1208Mul
import CriticalFK.P1207Assembly

/-! P1349: the event of the readout is fresh in every direction in `D`, also for the lift which has
the prescribed height at the cell. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory TopologicalSpace IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1349
open S10 P801 P1018 P1065 P1207 P1208 P1180 LQGMetric.MarkovZB IGBlueprint.Lib
open IGBlueprint.Lib.N27_3Fin (Rat3 Bq)

/-- `P1208.fresh_of_record` when the mean only does not see the direction. -/
theorem fresh_rec {Ω : Type} [MeasurableSpace Ω] {M : Measure Ω} {h g : Ω → PlaneField}
    {O : Ω → Window} {E : Set Ω} (hE : MeasurableSet E)
    (hcond : ∀ φ : PlaneTest, ∫ ω in E, cis (h ω φ) ∂M =
      ∫ ω in E, charGaussian (g ω φ) (greenCov (points (O ω)) φ φ) ∂M)
    {θ : Dir} (hO : ∀ᵐ ω ∂M, ω ∈ E → LQGMetric.ZBAdmissible (O ω) ∧ tsupport θ.1 ⊆ points (O ω) ∧
      g ω (lap θ) = 0) : Fresh M h θ (E.indicator fun _ => 1) := by
  intro t χ
  have key : ∀ φ : PlaneTest, ∫ ω, E.indicator (fun _ => (1 : ℂ)) ω * cis (h ω φ) ∂M =
      ∫ ω in E, charGaussian (g ω φ) (greenCov (points (O ω)) φ φ) ∂M := fun φ => by
    rw [← hcond φ, ← integral_indicator hE]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    by_cases hω : ω ∈ E <;> simp [hω]
  rw [key, key, ← integral_const_mul]
  refine integral_congr_ae ((ae_restrict_iff' hE).2 ?_)
  filter_upwards [hO] with ω hω hωE
  obtain ⟨hA, hs, h0⟩ := hω hωE
  have h1 : g ω (χ + t • lap θ) = g ω χ := by rw [map_add, map_smul, h0, smul_zero, add_zero]
  show charGaussian (g ω (χ + t • lap θ)) _ = _
  rw [h1, green_add_lap hA hs]
  exact charGaussian_shift _ _ _ _ _

/-- A recorded shift of the lift keeps a recorded event fresh. -/
theorem fresh_shift {Ω : Type} {𝒮 : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {M : Measure Ω}
    [IsFiniteMeasure M] (h𝒮 : 𝒮 ≤ mΩ) {K : Ω → PlaneField} (hK : Measurable K) {a : Ω → ℝ}
    (ha : Measurable[𝒮] a) {θ : Dir} {E : Set Ω} (hE : MeasurableSet[𝒮] E)
    (h : ∀ E' ⊆ E, MeasurableSet[𝒮] E' → Fresh M K θ (E'.indicator fun _ => 1)) :
    Fresh M (fun ω => shift (K ω) (a ω)) θ (E.indicator fun _ => 1) := by
  intro t χ
  have hEm := h𝒮 _ hE
  have i₀ : ∀ {A : Set Ω}, MeasurableSet A → Integrable (A.indicator fun _ => (1 : ℂ)) M :=
    fun hA => (integrable_const 1).indicator hA
  let Z : Ω → ℂ := fun ω => E.indicator (fun _ => 1) ω * defect K θ t χ ω
  have hZ : Integrable Z M := defect_int hK (i₀ hEm) θ t χ
  let Y : Ω → ℂ := fun ω => cis (a ω * mass χ)
  have hY : Measurable[𝒮] Y := P1155.cis_meas.comp (ha.mul_const _)
  have h0 := P1155.pull h𝒮 hZ (fun B hB => by
    have hEB : MeasurableSet[𝒮] (E ∩ B) := @MeasurableSet.inter _ 𝒮 _ _ hE hB
    have h1 := (fresh_iff hK (i₀ (h𝒮 _ hEB)) θ).1 (h _ inter_subset_left hEB) t χ
    rw [← integral_indicator (h𝒮 _ hB), ← h1]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    by_cases h2 : ω ∈ E <;> by_cases h3 : ω ∈ B <;> simp [Z, h2, h3]) hY.stronglyMeasurable
    fun ω => (P1155.cis_norm _).le
  have hm : mass (χ + t • lap θ : PlaneTest) = mass χ := by
    have h1 : mass (lap θ) = 0 := N25_1Fin.mass_lap θ
    have h2 : mass (χ + t • lap θ : PlaneTest) = mass χ + t * mass (lap θ) := by
      unfold mass
      rw [← integral_const_mul, ← integral_add (χ.continuous.integrable_of_hasCompactSupport
        χ.hasCompactSupport) (((lap θ).continuous.integrable_of_hasCompactSupport
        (lap θ).hasCompactSupport).const_mul t)]
      rfl
    rw [h2, h1, mul_zero, add_zero]
  have hKm : ∀ φ : PlaneTest, Measurable fun ω => K ω φ := fun φ =>
    (LQGMetric.measurable_distOn_apply φ).comp hK
  have hYm : Measurable Y := hY.mono h𝒮 le_rfl
  have hint : ∀ φ : PlaneTest, Integrable
      (fun ω => Y ω * (E.indicator (fun _ => 1) ω * cis (K ω φ))) M := fun φ =>
    (P1155.mul_cis_int (i₀ hEm) (hKm φ)).bdd_mul (c := 1) hYm.aestronglyMeasurable
      (ae_of_all _ fun ω => (P1155.cis_norm _).le)
  have e : ∀ φ : PlaneTest, mass φ = mass χ →
      ∫ ω, E.indicator (fun _ => 1) ω * cis (shift (K ω) (a ω) φ) ∂M =
        ∫ ω, Y ω * (E.indicator (fun _ => 1) ω * cis (K ω φ)) ∂M := fun φ hφ =>
    integral_congr_ae (ae_of_all _ fun ω => by
      show E.indicator (fun _ => 1) ω * cis (shift (K ω) (a ω) φ) =
        cis (a ω * mass χ) * (E.indicator (fun _ => 1) ω * cis (K ω φ))
      rw [N21_2.shift_apply, P1155.cis_add, hφ]; ring)
  rw [e _ hm, e _ rfl, ← sub_eq_zero, ← integral_const_mul,
    ← integral_sub (hint _) ((hint _).const_mul _), ← h0]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  show Y ω * (_ * cis (K ω (χ + t • lap θ))) - _ = Y ω * (E.indicator (fun _ => 1) ω * defect K θ t χ ω)
  unfold defect
  ring

section
variable {σ : Measure WallSample} {r : Side}

/-- The event that the cell, or one of its children, holds the closed window. -/
def holdsEv (H : Half σ r) (D : Window) (child : Bool) : Set WallSample :=
  if child then {x | Inner (H.OC x) D}
  else {x | closure (points D) ⊆ points (sideWindow (H.wall x) r)}

theorem inner_meas (D : Window) : MeasurableSet {O : Window | Inner O D} := by
  have e : {O : Window | Inner O D} = ⋃ F : Rat3, {O | (IsConnected (points (Bq F)) ∧
      closure (points D) ⊆ points (Bq F)) ∧ Bq F ≤ O} := by
    ext O; simp only [mem_iUnion]; rfl
  rw [e]
  refine MeasurableSet.iUnion fun F => ?_
  by_cases h : IsConnected (points (Bq F)) ∧ closure (points D) ⊆ points (Bq F)
  · simp only [h, true_and]
    exact P206.measurableSet_window_le (Bq F)
  · simp only [h, false_and]
    exact MeasurableSet.empty

/-- The record which sees the event. -/
@[instance_reducible] def recd (H : Half σ r) (child : Bool) : MeasurableSpace WallSample := if child then H.𝓒 else H.𝓑

theorem recd_le (H : Half σ r) (child : Bool) : recd H child ≤ Prod.instMeasurableSpace := by
  cases child
  · exact leB H
  · exact H.leC

theorem le_recd (H : Half σ r) (child : Bool) : H.𝓑 ≤ recd H child := by
  cases child
  · exact le_rfl
  · exact H.le

theorem holds_meas (H : Half σ r) {D : Window} (hD : Bornology.IsBounded (points D))
    (child : Bool) : MeasurableSet[recd H child] (holdsEv H D child) := by
  cases child
  · exact H.mwall (P206.measurableSet_side hD.isCompact_closure r)
  · exact H.mOC (inner_meas D)

variable {b : ST3.Sphere}

theorem holds_iff (h : RootLaw b σ) (H : Half σ r) {D : Window}
    (hD : Bornology.IsBounded (points D)) (child : Bool) : ∀ᵐ x ∂σ, x ∈ away H b →
      (x ∈ holdsEv H D child ↔ P1247.Holds x.2 (H.wall x) r D child) := by
  filter_upwards [h.valid, H.layer] with x h1 h2 hx
  cases child
  · show closure (points D) ⊆ points (sideWindow (H.wall x) r) ↔ pt '' closure (points D) ⊆ _
    rw [P206.points_side, image_subset_iff]
  · show Inner (H.OC x) D ↔ _
    rw [(h2 hx.1).1]
    exact inner_iff h1 (H.occurs x hx.1) hx.2 hD

/-- **The event is fresh for the lift of the experiment.** -/
theorem half_fresh [IsProbabilityMeasure σ] (h : RootLaw b σ) (H : Half σ r) {D : Window}
    (child : Bool) {θ : Dir} (hθ : tsupport θ.1 ⊆ points D)
    {E : Set WallSample} (hE : MeasurableSet[recd H child] E)
    (hsub : E ⊆ away H b ∩ holdsEv H D child) : Fresh σ H.K θ (E.indicator fun _ => 1) := by
  have hm0 : mass (lap θ) = 0 := N25_1Fin.mass_lap θ
  have hEm := recd_le H child _ hE
  cases child
  · refine fresh_rec hEm (H.condB E hE fun x hx => (hsub hx).1.1) ?_
    filter_upwards [h.valid, H.mean] with x h1 h2 hxE
    obtain ⟨hA, hx⟩ := hsub hxE
    have hx' : closure (points D) ⊆ points (sideWindow (H.wall x) r) := hx
    have hs := hθ.trans (subset_closure.trans hx')
    refine ⟨P206.side_admissible (P202.valid_of h1 (H.occurs x hA.1)) r, hs, ?_⟩
    rw [(h2 hA.1 _ ((tsupport_lap θ).trans hs)).1, hm0, mul_zero]
  · refine fresh_rec hEm (H.condC E hE fun x hx => (hsub hx).1.1) ?_
    filter_upwards [h.valid, H.mean, H.layer] with x h1 h2 h3 hxE
    obtain ⟨hA, hx⟩ := hsub hxE
    obtain ⟨F, ⟨f1, f2⟩, f3⟩ := (show Inner (H.OC x) D from hx)
    have hocc := H.occurs x hA.1
    have hle : H.OC x ≤ sideWindow (H.wall x) r := by
      rw [(h3 hA.1).1]; exact P1206.child_le h1 _ r
    have hs : tsupport θ.1 ⊆ points (Bq F) := hθ.trans (subset_closure.trans f2)
    refine ⟨InteractingSLE.GFF.zbAdmissible_mono hle
      (P206.side_admissible (P202.valid_of h1 hocc) r), hs.trans f3, ?_⟩
    rw [(h2 hA.1 _ (((tsupport_lap θ).trans hs).trans (f3.trans hle))).2]
    rw [(h3 hA.1).1] at f3
    obtain ⟨Z, u, a1, a2, a3⟩ := conn_in_child h1 hocc hA.2 f1 f3
    obtain ⟨z₀, hz₀⟩ := f1.nonempty
    set c := childValue x.2 (H.wall x) r (H.κ x) ((H.wall x).datum r) with hc
    have e : ∀ z, c z * lap θ z = c z₀ * lap θ z := fun z => by
      by_cases hz : z ∈ tsupport (lap θ : ℂ → ℝ)
      · rw [hc, childValue_const h1 hocc hA.2 _ _ a1 a2
          (a3 (mem_image_of_mem _ (hs (tsupport_lap θ hz)))) (a3 (mem_image_of_mem _ hz₀))]
      · rw [image_eq_zero_of_notMem_tsupport hz, mul_zero, mul_zero]
    simp only [e]
    rw [integral_const_mul]
    exact mul_eq_zero_of_right _ hm0
end
end CriticalFK.P1349
