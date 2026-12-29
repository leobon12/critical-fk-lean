import CriticalFK.P463State
import CriticalFK.P463Inc
import CriticalFK.P474AEPath

/-! P463: on a set of full measure of samples everything which the exploration reads is measurable at every point and every time. -/
noncomputable section
open Set Filter Topology MeasureTheory MoT
open IGBlueprint hiding H
open scoped ENNReal NNReal Classical
namespace CriticalFK.P463
open CriticalFK.S05

variable {X : Type} [MeasurableSpace X]
namespace Smp
variable (R : Smp X)

/-- the inverse clock, the duration, the trunk and the raw length path -/
def cp (γ : ℝ) (x : X) (t : ℝ≥0) : ℝ≥0 := completeAt γ (R.D x) (R.G x) t
def du (γ : ℝ) (x : X) : ℝ≥0∞ := duration γ (R.D x) (R.G x)
def tk (γ : ℝ) (x : X) (t : ℝ≥0) : ℂ := R.T x (R.cp γ x t)
def zz (γ : ℝ) (x : X) (t : ℝ≥0) : Split := if (t : ℝ≥0∞) < R.du γ x then splitAt γ (R.D x) (R.G x) (R.cp γ x t) else 0

/-- Everything is measurable at every point. -/
structure Full (γ : ℝ) : Prop where
  cmp : Measurable fun p : X × ℝ≥0 => R.cp γ p.1 p.2
  dur : Measurable (R.du γ)
  trk : MeasurableSet {x | Continuous (R.tk γ x)}
  cad : MeasurableSet {x | IsCadlag (R.zz γ x)}
  side : ∀ n, MeasurableSet {x | R.Vd n x ∧ birthSide (R.D x) (R.G x) (rationalPoint n) = true}
  inc : ∀ n, Measurable fun x : {x // R.Vd n x} => R.PN γ n x
  paths : Measurable fun x => pathReadout γ (R.D x) (R.G x)

theorem tk_meas {γ : ℝ} (h : Measurable fun p : X × ℝ≥0 => R.cp γ p.1 p.2) : Measurable fun p : X × ℝ≥0 => R.tk γ p.1 p.2 :=
  (R.comp (measurable_fst (α := X) (β := ℝ≥0))).T_meas h

theorem zz_meas {γ : ℝ} (h : Measurable fun p : X × ℝ≥0 => R.cp γ p.1 p.2) (h1 : Measurable (R.du γ)) :
    Measurable fun p : X × ℝ≥0 => R.zz γ p.1 p.2 := by
  refine Measurable.ite (measurableSet_lt measurable_snd.coe_nnreal_ennreal (h1.comp measurable_fst)) ?_ measurable_const
  exact (R.split_meas γ).comp (f := fun p : X × ℝ≥0 => (p.1, R.cp γ p.1 p.2)) (measurable_fst.prodMk h)

/-- the first stage: the inverse clock and the duration -/
theorem stage_one (γ : ℝ) (μ : Measure X) [SFinite μ] : ∃ S : Set X, MeasurableSet S ∧ μ Sᶜ = 0 ∧
    (Measurable fun p : S × ℝ≥0 => R.cp γ p.1 p.2) ∧ Measurable fun x : S => R.du γ x := by
  have hQ := R.Q_meas γ
  obtain ⟨S, mS, h0, hA, hf⟩ := good_set μ (A := fun i => {x | ∃ s, (rationalTime i : ℝ) < R.Q γ x s})
    (f := fun i x => (sInf {s | (rationalTime i : ℝ) < R.Q γ x s}, ⨆ s, ENNReal.ofReal (R.Q γ x s)))
    (fun i => P106.null_exists μ (E := fun x s => (rationalTime i : ℝ) < R.Q γ x s) (measurableSet_lt measurable_const hQ))
    (fun i => (P106.aemeasurable_sInf μ (E := fun x s => (rationalTime i : ℝ) < R.Q γ x s) (measurableSet_lt measurable_const hQ)).prodMk
      (null_sup μ (q := fun x s => ENNReal.ofReal (R.Q γ x s)) hQ.ennreal_ofReal))
  exact ⟨S, mS, h0, inverse_meas (q := fun x : S => R.Q γ x) (fun n => (hf n).fst) hA, (hf 0).snd⟩

/-- the second stage: the flags, the sides and the incoming accesses -/
theorem stage_two {γ : ℝ} (hc : Measurable fun p : X × ℝ≥0 => R.cp γ p.1 p.2) (hd : Measurable (R.du γ))
    (hF : ∀ x, Continuous (R.G x).force) (hU : ∀ x, P106.Uq (R.G x)) (μ : Measure X) [IsFiniteMeasure μ] :
    ∃ S : Set X, MeasurableSet S ∧ μ Sᶜ = 0 ∧ (R.comp (f := ((↑) : S → X)) measurable_subtype_coe).Full γ := by
  have hs : ∀ n, NullMeasurableSet {x | R.Vd n x ∧ birthSide (R.D x) (R.G x) (rationalPoint n) = true} μ := fun n => by
    by_cases hq : rationalPoint n ∈ IGBlueprint.D
    · have e : {x | R.Vd n x ∧ birthSide (R.D x) (R.G x) (rationalPoint n) = true} = {x | R.Vd n x} ∩ R.SL n := by
        ext x; exact and_congr_right fun hv => R.side_iff (hF x) (hU x) (R.ct_pos hv)
      rw [e]; exact (R.Vd_meas n).nullMeasurableSet.inter (R.SL_null hq μ)
    · have e : {x | R.Vd n x ∧ birthSide (R.D x) (R.G x) (rationalPoint n) = true} = ∅ := eq_empty_of_forall_notMem fun x h => hq h.1.1
      rw [e]; exact MeasurableSet.empty.nullMeasurableSet
  have hp : ∀ n, AEMeasurable ({x | R.Vd n x}.indicator (R.PN γ n)) μ := fun n => by
    have hV := R.Vd_meas n
    rw [aemeasurable_indicator_iff hV, ← map_comap_subtype_coe hV μ]
    have := finite_sub (μ := μ) hV
    exact (MeasurableEmbedding.subtype_coe hV).aemeasurable_map_iff.2 (R.PN_meas γ n _)
  let A : ℕ → Set X := fun i => match i with
    | 0 => {x | Continuous (R.tk γ x)}
    | 1 => {x | IsCadlag (R.zz γ x)}
    | n + 2 => {x | R.Vd n x ∧ birthSide (R.D x) (R.G x) (rationalPoint n) = true}
  have hA : ∀ i, NullMeasurableSet (A i) μ := fun i => match i with
    | 0 => null_continuous μ (R.tk_meas hc)
    | 1 => null_cadlag μ (R.zz_meas hc hd)
    | n + 2 => hs n
  have hpath : AEMeasurable (fun x => pathReadout γ (R.D x) (R.G x)) μ :=
    P474.aemeasurable_aePath μ (R.zz_meas hc hd)
  obtain ⟨S, mS, h0, mA, mf⟩ := good_set μ hA (fun n => (hp n).prodMk hpath)
  refine ⟨S, mS, h0, ?_, hd.comp measurable_subtype_coe, mA 0, mA 1, fun n => mA (n + 2), fun n => ?_, (mf 0).snd⟩
  · exact hc.comp (f := fun p : S × ℝ≥0 => ((p.1 : X), p.2)) ((measurable_subtype_coe.comp measurable_fst).prodMk measurable_snd)
  · have h := (mf n).fst.comp (measurable_subtype_coe (p := fun x : S => R.Vd n x))
    have e : (fun x : {x : S // R.Vd n x} => R.PN γ n x.1) = (fun x : S => {x | R.Vd n x}.indicator (R.PN γ n) x) ∘ Subtype.val :=
      funext fun x => (indicator_of_mem (s := {x | R.Vd n x}) (f := R.PN γ n) (show x.1.1 ∈ {x | R.Vd n x} from x.2)).symm
    rw [← e] at h
    exact h

/-- **A readout which is measurable on full samples is almost measurable.** -/
theorem readout_ae {Z : Type} [MeasurableSpace Z] (γ : ℝ) (F : MarkedD → Geometry → Z)
    (h : ∀ (Y : Type) [MeasurableSpace Y] (R' : Smp Y), R'.Full γ → Measurable fun y => F (R'.D y) (R'.G y))
    (hF : ∀ x, Continuous (R.G x).force) (hU : ∀ x, P106.Uq (R.G x)) (μ : Measure X) [IsFiniteMeasure μ] :
    AEMeasurable (fun x => F (R.D x) (R.G x)) μ := by
  obtain ⟨S, mS, h0, h1, h2⟩ := R.stage_one γ μ
  refine ae_from mS h0 ?_
  have := finite_sub (μ := μ) mS
  obtain ⟨S', mS', h0', h3⟩ := (R.comp (f := ((↑) : S → X)) measurable_subtype_coe).stage_two (γ := γ) h1 h2 (fun x => hF x) (fun x => hU x)
    (μ.comap ((↑) : S → X))
  exact ae_from mS' h0' (h _ _ h3).aemeasurable

end Smp
end CriticalFK.P463
