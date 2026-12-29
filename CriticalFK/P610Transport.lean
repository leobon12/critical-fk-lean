import CriticalFK.P610Meas
import CriticalFK.P610Mean

/-! P610: disintegrating the area mark in the terminal chart. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal Classical
namespace CriticalFK.P610
open P467 S41 S44

theorem duo_good : ∀ᵐ x ∂duoLaw, P47.CriticalGood x.1 := by
  have q : Measure.QuasiMeasurePreserving (Prod.fst : Duo → HField) duoLaw D2 :=
    Measure.quasiMeasurePreserving_fst
  exact q.ae (ae_GA.mono fun h hh => good_GA hh)

theorem atFiber_measurable (s : Side) (σ : List ℕ) (x : Duo) :
    MeasurableSet {u : ℂ | (x, u) ∈ S49.At s σ} := by
  cases hv : cell s x σ with
  | none => simpa [S49.At, hv] using MeasurableSet.empty (α := ℂ)
  | some v => rw [at_fiber hv]; exact (charted_region_open (P468.cell_charted hv)).measurableSet

theorem marked_cell_integral (c1 : S41.C1) (c2 : S41.C2) (s : Side) {σ : List ℕ} (hσ : σ ≠ [])
    {w : Duo → ℝ≥0∞} (mw : Measurable w) {g : S49.MDuo → ℝ≥0∞} (mg : Measurable g) :
    ∫⁻ p in S49.At s σ, w p.1 * g (S49.content s σ p) ∂S49.markedLaw =
      ∫⁻ x, w x * (mc s σ x).elim 0 (fun v => areaMean g (S49.Reader.level s σ.length v.2)) ∂duoLaw := by
  obtain ⟨B, mB, aB, V, mV, f, mf, eV, ef⟩ := cell_borel c1 c2 s hσ
  have mH : Measurable (V.indicator (fun p => w p.1 * g (f p))) :=
    ((mw.comp measurable_fst).mul (mg.comp mf)).indicator mV
  have hAt := (free_measurable c1 c2 s hσ).1
  rw [← lintegral_indicator₀ hAt]
  have ee : ∫⁻ p, (S49.At s σ).indicator (fun p => w p.1 * g (S49.content s σ p)) p ∂S49.markedLaw =
      ∫⁻ p, V.indicator (fun p => w p.1 * g (f p)) p ∂S49.markedLaw := by
    apply lintegral_congr_ae
    filter_upwards [marked_fst_ae aB] with p hp
    by_cases ha : p ∈ S49.At s σ
    · rw [indicator_of_mem ha, indicator_of_mem ((eV p.1 hp p.2).1 ha), ef p.1 hp p.2 ha]
    · rw [indicator_of_notMem ha, indicator_of_notMem (fun hv => ha ((eV p.1 hp p.2).2 hv))]
  rw [ee, marked_integral mH]
  apply lintegral_congr_ae
  filter_upwards [aB, tree_ok c1 c2, duo_good] with x hx ht hg
  have ei : ∫⁻ u, V.indicator (fun p => w p.1 * g (f p)) (x, u) ∂area 2 x.1 =
      ∫⁻ u in {u : ℂ | (x, u) ∈ S49.At s σ}, w x * g (S49.content s σ (x, u)) ∂area 2 x.1 := by
    rw [← lintegral_indicator (atFiber_measurable s σ x)]
    apply lintegral_congr
    intro u
    by_cases ha : (x, u) ∈ S49.At s σ
    · rw [indicator_of_mem ((eV x hx u).1 ha),
        indicator_of_mem (show u ∈ {u : ℂ | (x, u) ∈ S49.At s σ} from ha), ef x hx u ha]
    · rw [indicator_of_notMem (fun hv => ha ((eV x hx u).2 hv)),
        indicator_of_notMem (show u ∉ {u : ℂ | (x, u) ∈ S49.At s σ} from ha)]
  rw [ei]
  cases hv : cell s x σ with
  | none =>
    have em : mc s σ x = none := by rw [← cell_mc ht s hσ, hv]; rfl
    have ha : {u : ℂ | (x, u) ∈ S49.At s σ} = ∅ := by simp [S49.At, hv]
    simp only [ha, Measure.restrict_empty, lintegral_zero_measure, em, Option.elim_none, mul_zero]
  | some v =>
    have em : mc s σ x = some (nd v) := by rw [← cell_mc ht s hσ, hv]; rfl
    have e := cell_mark_integral (g := fun p => w x * g p) hg hv (measurable_const.mul mg)
    rw [em]
    change _ = w x * areaMean g (S49.Reader.level s σ.length v.duo)
    refine e.trans ?_
    exact lintegral_const_mul (w x) (mg.comp (measurable_const.prodMk measurable_id))

end CriticalFK.P610

#print axioms CriticalFK.P610.marked_cell_integral
