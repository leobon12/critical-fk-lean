import CriticalFK.P1746Shell
import CriticalFK.P1465Metric
import CriticalFK.I01StatementsActualConversion

/-! P1875: the metric of an ordinary extraction in the place w ↦ z + r w, read from the zoomed field (as `P1746.shell_metric`,
for any place), as a function of the field and of two points of the plane. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1875
open I01 P546 P02

/-- The point w in the place (z,r). -/
def mv (z : ℂ) (r : ℝ) (w : ℂ) : ℂ := z + (r : ℂ) * w

theorem mv_back {z : ℂ} {r : ℝ} (hr : 0 < r) (w : ℂ) : (mv z r w - z) / (r : ℂ) = w := by
  have h : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
  unfold mv; field_simp; ring

theorem mv_to {z : ℂ} {r : ℝ} (hr : 0 < r) (w : ℂ) : mv z r ((w - z) / (r : ℂ)) = w := by
  have h : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
  unfold mv; field_simp; ring

theorem mv_mv (z z' : ℂ) (r r' : ℝ) (w : ℂ) : mv z' r' (mv z r w) = mv (mv z' r' z) (r' * r) w := by
  unfold mv; push_cast; ring

/-- The window U in the place (z,r). -/
def plc (z : ℂ) (r : ℝ) (U : Window) : Window := ⟨(fun w => (w - z) / (r : ℂ)) ⁻¹' (U : Set ℂ), U.isOpen.preimage (by fun_prop)⟩

theorem mem_plc {z : ℂ} {r : ℝ} (hr : 0 < r) {U : Window} {w : ℂ} : mv z r w ∈ (plc z r U : Set ℂ) ↔ w ∈ (U : Set ℂ) := by
  change (mv z r w - z) / _ ∈ (U : Set ℂ) ↔ _
  rw [mv_back hr]

theorem mem_plc_iff {z : ℂ} {r : ℝ} (hr : 0 < r) {U : Window} {p : ℂ} :
    p ∈ (plc z r U : Set ℂ) ↔ ∃ w ∈ (U : Set ℂ), mv z r w = p :=
  ⟨fun h => ⟨_, h, mv_to hr p⟩, fun ⟨_, hw, h⟩ => h ▸ (mem_plc hr).2 hw⟩

theorem mv_onto {z : ℂ} {r : ℝ} (hr : 0 < r) (U : Window) :
    SupercriticalConformalCovariance.IsConformalBijection (mv z r) U (plc z r U) :=
  ⟨by unfold mv; fun_prop, fun _ hw => (mem_plc hr).2 hw,
    fun u _ v _ h => by rw [← mv_back hr u, h, mv_back hr], fun p hp => ⟨_, hp, mv_to hr p⟩⟩

theorem mv_conf {z : ℂ} {r : ℝ} (hr : 0 < r) (U V : Window) (h : ∀ w ∈ (U : Set ℂ), mv z r w ∈ (V : Set ℂ)) :
    MoT.Conf (mv z r) U V :=
  ⟨by unfold mv; fun_prop, fun u _ v _ h => by rw [← mv_back hr u, h, mv_back hr], h⟩

theorem chg_mv {z : ℂ} {r : ℝ} (hr : 0 < r) (U : Window) (h : Fld (plc z r U)) :
    MoT.chg 2 U (mv z r) h = shift (MoT.S03F1.comp U (mv z r) h) (2 * Real.log r) := by
  have hd (w : ℂ) : deriv (mv z r) w = (r : ℂ) := by
    have h := ((hasDerivAt_id w).const_mul (r : ℂ)).const_add z
    rw [mul_one] at h
    exact h.deriv
  have e : MoT.corr 2 (mv z r) = fun _ => 2 * Real.log r := by
    funext w
    rw [MoT.corr, hd, Complex.norm_real, Real.norm_of_nonneg hr.le]
    norm_num [MoT.Q, QuantumZipper.Qc]
  rw [MoT.chg, e]
  exact P213.pullAdd_const (mv_onto hr U) _ h

/-- The zoomed field in U. -/
theorem zoom_restrict {z : ℂ} {r : ℝ} (hr : 0 < r) (U : Window) (H : PlaneField) (t τ : ℝ) (J : S10.AuxiliaryField) :
    restrictField U (zoomFields z r τ (shift H t, J)).1 =
      shift (MoT.chg 2 U (mv z r) (restrictField (plc z r U) H)) (t + τ) := by
  have hT : MoT.Conf (mv z r) ⊤ ⊤ := mv_conf hr _ _ fun _ _ => trivial
  have hUT : MoT.Conf (mv z r) U ⊤ := mv_conf hr _ _ fun _ _ => trivial
  have h1 : (zoomFields z r τ (shift H t, J)).1 = shift (MoT.S03F1.comp ⊤ (mv z r) (shift H t))
      (2 * Real.log ‖(r : ℂ)‖ + τ) := rfl
  rw [h1, Complex.norm_real, Real.norm_of_nonneg hr.le, restrictField_shift_general le_top, P53.rest_comp hT le_top,
    P53.comp_shift hUT, chg_mv hr, MoT.S03S2.comp_rest (MoT.ConfOnto.conf (mv_onto hr U)) le_top, P1746.shift_shift', P1746.shift_shift']
  congr 1; ring

theorem place_metric {ξ : Ioi (0 : ℝ)} {D : ST2.DGMetric} (hD : ST2.IsCriticalDG ξ D) {Ω : Type} [MeasurableSpace Ω]
    {x : OrdinaryData Ω} (hx : IsOrdinaryExtraction x) (z : ℂ) {r : ℝ} (hr : 0 < r) (τ : ℝ) (U : Window)
    (hO : (plc z r U : Set ℂ) ⊆ prototypeChart.1) :
    ∀ᵐ ω ∂x.law, ∀ (J : S10.AuxiliaryField) (u v : U),
      internalDistance (x.metric ξ D ω) {p | p.1 ∈ (plc z r U : Set ℂ)}
          ⟨mv z r u, hO ((mem_plc hr).2 u.2)⟩ ⟨mv z r v, hO ((mem_plc hr).2 v.2)⟩ =
        ENNReal.ofReal (Real.exp (-(ξ.val * τ))) *
          S02.localMetric ξ D U (restrictField U (zoomFields z r τ (x.field ω, J)).1) (u, v) := by
  have hL := P02.L2_10_of.2 ξ D hD
  have hac := P46.locallyAC_restrict (ST2.Pcrit : Measure ST2.State) _
    (P46.sampledPlane_locallyAC P02.L2_10_of P1437.sphere_area_input) (V := plc z r U) hO
  have hcov := proposition_2_14 ξ D hD _ hL.1 U (plc z r U) (mv z r) (mv_onto hr U) _ _ hac
  filter_upwards [state_ae hx hcov, P548.ordinary_metric P1437.sphere_area_input hD hx hO] with ω h1 h2 J u v
  have hO' : plc z r U ≤ S01.sampledPlaneWindow := hO
  have h3 := h1 u v
  rw [confPullbackField_eq_chg, restrictField_restrict hO' le_top] at h3
  refine (h2.2 ⟨mv z r u, (mem_plc hr).2 u.2⟩ ⟨mv z r v, (mem_plc hr).2 v.2⟩).trans ?_
  rw [OrdinaryData.field, zoom_restrict hr U, restrictField_shift_general le_top, hL.1.homogeneous, hL.1.homogeneous, h3,
    ← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  congr 3
  ring

/-! ### Distances of a local field between points of the plane -/

/-- The metric of the field f in U, as a function of two points of the plane. -/
def ld (ξ : Ioi (0 : ℝ)) (D : ST2.DGMetric) (U : Window) {W : Window} (f : Fld W) (u v : ℂ) : ℝ≥0∞ :=
  if h : u ∈ (U : Set ℂ) ∧ v ∈ (U : Set ℂ) then S02.localMetric ξ D U (restrictField U f) (⟨u, h.1⟩, ⟨v, h.2⟩) else ∞

theorem ld_restrict (ξ : Ioi (0 : ℝ)) (D : ST2.DGMetric) {U W : Window} (h : U ≤ W) (f : PlaneField) (u v : ℂ) :
    ld ξ D U (restrictField W f) u v = ld ξ D U f u v := by
  unfold ld; rw [P02.restrictField_restrict h le_top]

theorem ld_measurable {ξ : Ioi (0 : ℝ)} {D : ST2.DGMetric} (hD : ST2.IsCriticalDG ξ D) {U W : Window} (hW : U ≤ W) :
    Measurable fun q : Fld W × (ℂ × ℂ) => ld ξ D U q.1 q.2.1 q.2.2 := by
  have hs : MeasurableSet {q : Fld W × (ℂ × ℂ) | q.2.1 ∈ (U : Set ℂ) ∧ q.2.2 ∈ (U : Set ℂ)} :=
    (U.isOpen.measurableSet.preimage measurable_snd.fst).inter (U.isOpen.measurableSet.preimage measurable_snd.snd)
  have hM : Measurable fun f : Fld W => S02.localMetric ξ D U (restrictField U f) :=
    ((P02.L2_10_of.2 ξ D hD).1.measurable _).comp (Lib.N25_2.measurable_restrictField hW)
  have hE := P373.measurable_eval hM
  refine Measurable.dite (s := {q : Fld W × (ℂ × ℂ) | q.2.1 ∈ (U : Set ℂ) ∧ q.2.2 ∈ (U : Set ℂ)})
    (f := fun q => S02.localMetric ξ D U (restrictField U q.1.1) (⟨q.1.2.1, q.2.1⟩, ⟨q.1.2.2, q.2.2⟩))
    (g := fun _ => ∞) ?_ measurable_const hs
  refine hE.comp ((measurable_fst.comp measurable_subtype_coe).prodMk (Measurable.prodMk ?_ ?_))
  · exact (measurable_snd.fst.comp measurable_subtype_coe).subtype_mk
  · exact (measurable_snd.snd.comp measurable_subtype_coe).subtype_mk

/-- A bound on a dense part of a subset holds on the subset. -/
theorem ld_dense (ξ : Ioi (0 : ℝ)) (D : ST2.DGMetric) {U W : Window} (f : Fld W) {v : ℂ} (hv : v ∈ (U : Set ℂ))
    {T N : Set ℂ} (hT : T ⊆ U) (hN : T ⊆ closure N) {e : ℝ≥0∞} (h : ∀ u ∈ N, ld ξ D U f u v ≤ e) :
    ∀ u ∈ T, ld ξ D U f u v ≤ e := by
  intro u hu
  by_contra hc
  have hcont : ContinuousOn (fun u => ld ξ D U f u v) (U : Set ℂ) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have h : (U : Set ℂ).domRestrict (fun u => ld ξ D U f u v) = fun u : U =>
        S02.localMetric ξ D U (restrictField U f) (u, ⟨v, hv⟩) := by
      funext u
      exact dite_eq_left (⟨u.2, hv⟩ : u.1 ∈ (U : Set ℂ) ∧ v ∈ (U : Set ℂ))
    rw [h]
    exact (ContinuousMap.continuous _).comp (by fun_prop)
  have h1 := (hcont.continuousAt (U.isOpen.mem_nhds (hT hu))).eventually (lt_mem_nhds (not_le.1 hc))
  obtain ⟨w, hw, hw'⟩ := (mem_closure_iff_frequently.1 (hN hu)).and_eventually h1 |>.exists
  exact absurd (h w hw) (not_le.2 hw')

/-- The metric of the extraction in a place, for all pairs of points of the plane. -/
theorem place_ld {ξ : Ioi (0 : ℝ)} {D : ST2.DGMetric} (hD : ST2.IsCriticalDG ξ D) {Ω : Type} [MeasurableSpace Ω]
    {x : OrdinaryData Ω} (hx : IsOrdinaryExtraction x) (z : ℂ) {r : ℝ} (hr : 0 < r) (τ : ℝ) (U : Window)
    (hO : (plc z r U : Set ℂ) ⊆ prototypeChart.1) :
    ∀ᵐ ω ∂x.law, ∀ (J : S10.AuxiliaryField) (u v : ℂ) (p q : prototypeChart.1), p.1 = mv z r u → q.1 = mv z r v →
      internalDistance (x.metric ξ D ω) {p | p.1 ∈ (plc z r U : Set ℂ)} p q =
        ENNReal.ofReal (Real.exp (-(ξ.val * τ))) * ld ξ D U (zoomFields z r τ (x.field ω, J)).1 u v := by
  filter_upwards [place_metric hD hx z hr τ U hO] with ω h J u v p q hp hq
  by_cases huv : u ∈ (U : Set ℂ) ∧ v ∈ (U : Set ℂ)
  · rw [ld, dite_eq_left huv]
    have h1 := h J ⟨u, huv.1⟩ ⟨v, huv.2⟩
    have ep : p = ⟨mv z r u, hO ((mem_plc hr).2 huv.1)⟩ := Subtype.ext hp
    have eq : q = ⟨mv z r v, hO ((mem_plc hr).2 huv.2)⟩ := Subtype.ext hq
    rw [ep, eq]; exact h1
  · rw [ld, dite_eq_right huv, ENNReal.mul_top (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne']
    refine le_antisymm le_top (le_iInf fun γ => le_iInf fun h0 => le_iInf fun h1 => le_iInf fun hγ => ?_)
    refine absurd ⟨?_, ?_⟩ huv
    · have := hγ 0; rw [h0] at this
      have h2 : p.1 ∈ (plc z r U : Set ℂ) := this
      rw [hp] at h2; exact (mem_plc hr).1 h2
    · have := hγ 1; rw [h1] at this
      have h2 : q.1 ∈ (plc z r U : Set ℂ) := this
      rw [hq] at h2; exact (mem_plc hr).1 h2

end CriticalFK.P1875
