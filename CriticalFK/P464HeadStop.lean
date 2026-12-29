import CriticalFK.P464HeadBd
import IGBlueprint.Lib.N78_MxuStp

/-! P464, `Q13_grid`, 6: **stops at a fixed capacity `T`**, the proof of `N78_Mxu.stops_head` for the constant time. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical
namespace CriticalFK.P464
open IGBlueprint.Lib IGBlueprint.E3 CurveBorel PathMeasurable N4_1 N4_1Hit N4_1Cut N78_Kmn N78_Mxu
open IGBlueprint.Lib.N7_3Fin (Facts)
attribute [local instance] sphMetric sph_secondCountable PathMeasurable.sph_borel
attribute [-instance] curveTopology

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {q : ℝ} {w : Word} {P : Measure Ω} {F : Filtration ℝ≥0 mΩ} {X : Ω → Stage} {B : ℝ≥0 → Ω → ℝ} {h : Ω → HField}

/-- **Stops at the capacity `T`**, with the announcing times of the lifetime; the head is measurable for the information at the stops. -/
theorem stops_at (hq : 0 < q) (hw : w.ready) (hC : SignedCoupling q w P F X B h) (hXm : Measurable X)
    (hfg : ∀ᵐ ω ∂P, (X ω).toDrive.frozen w ∧ (X ω).generated) (hfa : ∀ᵐ ω ∂P, Facts w (X ω)) (hli : ∀ᵐ ω ∂P, (X ω).life = ⊤)
    (r : RecordedDrive w X) (T : ℝ≥0) :
    ∃ (R τ : ℕ → Ω → ℝ≥0∞) (_ : ∀ n, IsStoppingTime (driveInfo P w X r) (R n))
      (hτ : ∀ n, IsStoppingTime (driveInfo P w X r) (τ n)),
      Monotone R ∧ Monotone τ ∧ τ ≤ R ∧ (∀ n, ∀ᵐ ω ∂P, R n ω < (X ω).life) ∧
      (∀ᵐ ω ∂P, Tendsto (fun n => R n ω) atTop (𝓝 (X ω).life)) ∧
      ∃ Z : Ω → Curve, Measurable[⨆ n, (hτ n).measurableSpace] Z ∧ (∀ᵐ ω ∂P, Z ω = (RootData.stopped (X ω) T).path) ∧
        ∀ᵐ ω ∂P, Halt X Z R τ ω := by
  have hreg : N4_1Hit.Regular X P := regular_of_coupling (q := q) (h := h) ⟨hXm, ⟨F, B, hC⟩, hfg⟩
  obtain ⟨R, hRst, hRae⟩ := N2_2.announced_of_coupling hq hw hC r
  let Rm := N4_1.runMax R
  let τ (n : ℕ) (ω : Ω) : ℝ≥0∞ := min (T : ℝ≥0∞) (Rm n ω)
  have hτ (n : ℕ) : IsStoppingTime (driveInfo P w X r) (τ n) :=
    (isStoppingTime_const _ T).min (isStoppingTime_runMax hRst n)
  let ℓ (n : ℕ) (ω : Ω) : ℝ≥0 := (τ n ω).toNNReal
  have hfin (n : ℕ) (ω : Ω) : τ n ω = (ℓ n ω : ℝ≥0∞) :=
    (ENNReal.coe_toNNReal (ne_top_of_le_ne_top ENNReal.coe_ne_top (min_le_left _ _))).symm
  have hmono : Monotone τ := fun m n hmn ω => min_le_min le_rfl (runMax_mono R ω hmn)
  have hRm (n : ℕ) : ∀ᵐ ω ∂P, Rm n ω < (X ω).life := by
    filter_upwards [hRae] with ω ⟨hm, hl, _⟩
    rw [show Rm n ω = R n ω from runMax_eq hm n]; exact (hl n).1
  have hRt : ∀ᵐ ω ∂P, Tendsto (fun n => Rm n ω) atTop (𝓝 (X ω).life) := by
    filter_upwards [hRae] with ω ⟨hm, _, ht⟩
    simpa only [Rm, runMax_eq hm] using ht
  let T' (n : ℕ) (ω : Ω) := (stopSt (stopF (fun s => etaC X s ω) (ℓ n ω)) (ℓ n ω)).path
  have hT'm (n : ℕ) : Measurable[(hτ n).measurableSpace] (T' n) := by
    have hlevm : Measurable[(hτ n).measurableSpace] fun ω => ℓ n ω := by
      have h := (hτ n).measurable.untopA
      convert h using 1
      funext ω
      rw [hfin n ω]
      rfl
    have hstage : Measurable[(hτ n).measurableSpace] fun ω => stopSt (stopF (fun t => etaC X t ω) (ℓ n ω)) (ℓ n ω) := by
      refine measurable_stopSt (mΩ := (hτ n).measurableSpace) hlevm (fun s => ?_) (fun ω => continuous_etaC X ω)
      have h := measurable_stopped_etaC r hXm hreg (hτ n) s
      convert h using 1
      funext ω
      have key : ∀ x : WithTop ℝ≥0, x = ((ℓ n ω : ℝ≥0) : WithTop ℝ≥0) → min (ℓ n ω) s = (min x (s : WithTop ℝ≥0)).untopA := by
        rintro x rfl
        rw [← WithTop.coe_min]
        rfl
      exact congrArg (fun t => etaC X t ω) (key _ (hfin n ω))
    have he : T' n = (fun a => Curve.ofRaw (raw a)) ∘ fun ω => stopSt (stopF (fun t => etaC X t ω) (ℓ n ω)) (ℓ n ω) := by
      funext ω
      exact path_stopSt (continuous_etaC X ω) _
    rw [he]
    exact measurable_path'.comp hstage
  let T₀ (ω : Ω) := limUnder atTop fun n => T' n ω
  have hTm : Measurable[⨆ n, (hτ n).measurableSpace] T₀ :=
    measurable_limUnder_curve (mΩ := ⨆ n, (hτ n).measurableSpace) fun n =>
      (hT'm n).mono (le_iSup (fun n => (hτ n).measurableSpace) n) le_rfl
  have key : ∀ᵐ ω ∂P, T₀ ω = (RootData.stopped (X ω) T).path ∧ ∀ᶠ n in atTop, τ n ω = T := by
    filter_upwards [hfa, hli, hRt] with ω hF hl hlim
    have hη := N4_3Start.eta_continuous hF.gen
    have hE : ∀ n, T' n ω = (RootData.stopped (X ω) (ℓ n ω)).path := fun n => by
      rw [← path_stopped]
      show (stopSt (stopF (fun s => etaC X s ω) (ℓ n ω)) (ℓ n ω)).path = _
      congr 2
      funext t
      exact etaC_eq hη _
    have hTl : (T : ℝ≥0∞) < (X ω).life := by rw [hl]; exact ENNReal.coe_lt_top
    have h1 : ∀ᶠ n in atTop, τ n ω = T := by
      filter_upwards [hlim.eventually (Ioi_mem_nhds hTl)] with n h1
      exact min_eq_left (le_of_lt h1)
    have h3 : Tendsto (fun n => T' n ω) atTop (𝓝 (RootData.stopped (X ω) T).path) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [h1] with n hn
      rw [hE, show ℓ n ω = T by show (τ n ω).toNNReal = T; rw [hn]; exact ENNReal.toNNReal_coe T]
    exact ⟨h3.limUnder_eq, h1⟩
  refine ⟨Rm, τ, isStoppingTime_runMax hRst, hτ, fun m n hmn ω => runMax_mono R ω hmn, hmono, fun n ω => min_le_right _ _,
    hRm, hRt, T₀, hTm, key.mono fun _ h => h.1, ?_⟩
  filter_upwards [key, hli] with ω a b
  exact .inl ⟨T, by rw [b]; exact ENNReal.coe_lt_top, a.1, a.2⟩

end CriticalFK.P464
