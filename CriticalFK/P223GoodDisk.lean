import CriticalFK.P223LengthEq
import CriticalFK.P99Critical
import CriticalFK.P91Marking
import CriticalFK.P91NetSpaces
import CriticalFK.P130State

/-! P223: the disks of all callers are good disks, almost surely, whatever the perimeter is. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal Classical
namespace CriticalFK.P223
open S11 S04 MoT MoT.Anc P88 P91

theorem shift_shift (h : HField) (a b : ℝ) : shift (shift h a) b = shift h (a + b) := by
  refine Lib.N25_2.fld_ext fun φ => ?_
  rw [S03F1.shift_eval, S03F1.shift_eval, S03F1.shift_eval]; ring

theorem half_shift (h : HField) (c : ℝ) :
    halfLength 2 (shift h c) = ENNReal.ofReal (Real.exp c) • halfLength 2 h := by
  unfold halfLength boundaryInitial
  rw [ite_eq_left rfl, ite_eq_left rfl, P99.critical_shift, smul_comm]

theorem crit_shift {h : HField} (H : CritGood {0}ᶜ h) (c : ℝ) : CritGood {0}ᶜ (shift h c) :=
  ⟨by obtain ⟨μ, hμ⟩ := H.lim; exact ⟨_, P99.limit_shift c hμ⟩, fun n => S08L.edge_shift S08L.flat_zero (H.edge n) c⟩

theorem circle_smul {ν : Measure ℂ} (H : CircleLength ν 1) (c : ℝ) :
    CircleLength (ENNReal.ofReal (Real.exp c) • ν) (Real.exp c) := by
  obtain ⟨h1, h2, h3, h4⟩ := H
  refine ⟨by rw [Measure.smul_apply, h1, smul_zero], ?_, fun z => by rw [Measure.smul_apply, h3, smul_zero],
    fun O hO hn => ?_⟩
  · rw [Measure.smul_apply, h2, ENNReal.ofReal_one, smul_eq_mul, mul_one]
  · rw [Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_pos (ENNReal.ofReal_pos.2 (Real.exp_pos c)).ne' (h4 O hO hn).ne'

/-- Good fields of length one. -/
def UnitGood (k : HField) : Prop := CritGood {0}ᶜ k ∧ CircleLength ((halfLength 2 k).map bd) 1

theorem unit_good (hu : U4_2_local_chaos) (hl : L4_4_limit) : ∀ᵐ k ∂diskHalfLaw 2 1, UnitGood k := by
  have h1 := crit_ae hu S08L.flat_zero ⟨1, one_ne_zero⟩ (half_prob (Or.inr rfl) 1) (half_edge_law 2 1)
  have h2 := half_good (Or.inr rfl) one_pos ((hl 1 one_pos).2.1.mono fun d h => h.1)
  filter_upwards [h1, h2] with k k1 k2
  exact ⟨k1, circleLength_of k2.2.1 (fun O hO hn _ => k2.2.2 O hO hn) k2.1⟩

/-- A measurable set of good fields of length one. -/
def unitSet : Set HField := (toMeasurable (diskHalfLaw 2 1) {k | ¬ UnitGood k})ᶜ

theorem unitSet_good {k : HField} (h : k ∈ unitSet) : UnitGood k := by
  by_contra h1; exact h (subset_toMeasurable _ _ h1)

theorem unitSet_ae (hu : U4_2_local_chaos) (hl : L4_4_limit) : ∀ᵐ k ∂diskHalfLaw 2 1, k ∈ unitSet := by
  rw [ae_iff]
  unfold unitSet
  simp only [mem_compl_iff, not_not]
  rw [show {a | a ∈ toMeasurable (diskHalfLaw 2 1) {k | ¬ UnitGood k}} = toMeasurable (diskHalfLaw 2 1) {k | ¬ UnitGood k} from rfl,
    measure_toMeasurable]
  exact unit_good hu hl

def lgm (d : DiskState) : ℝ := Real.log ((halfLength 2 (hfield d)) univ).toReal

/-- The measurable good set of disks. -/
def goodSet : Set DiskState := {d | shift (hfield d) (-lgm d) ∈ unitSet ∧ d.2.2 = finiteVersion ((halfLength 2 (hfield d)).map bd)}

theorem measurable_hfield : Measurable hfield := (measurable_chg 2 S06P9.conf_log).comp measurable_fst

theorem measurable_goodSet : MeasurableSet goodSet := by
  have h1 : Measurable fun d : DiskState => halfLength 2 (hfield d) := P99.measurable_halfLength_two.comp measurable_hfield
  have h2 : Measurable lgm := ((Measure.measurable_coe MeasurableSet.univ).comp h1).ennreal_toReal.log
  refine MeasurableSet.inter ((S04C3.meas_shift measurable_hfield h2.neg) (measurableSet_toMeasurable _ _).compl) ?_
  have h3 : Measurable fun d : DiskState => (d.2.2, finiteVersion ((halfLength 2 (hfield d)).map bd)) :=
    (measurable_snd.comp measurable_snd).prodMk
      (measurable_finiteVersion.comp ((Measure.measurable_map bd measurable_bd).comp h1))
  have h4 : OpensMeasurableSpace (FiniteMeasure ℂ × FiniteMeasure ℂ) := Net.opens (Net.prod net_finiteMeasure net_finiteMeasure)
  exact h3 isClosed_diagonal.measurableSet

theorem goodSet_good {d : DiskState} (h : d ∈ goodSet) : GoodDisk d := by
  obtain ⟨h1, h2⟩ := h
  obtain ⟨c1, c2⟩ := unitSet_good h1
  have e : shift (shift (hfield d) (-lgm d)) (lgm d) = hfield d := by
    have := P99.shift_back (hfield d) (-lgm d); rwa [neg_neg] at this
  have c3 := circle_smul c2 (lgm d)
  rw [← Measure.map_smul _ measurable_bd.aemeasurable, ← half_shift, e] at c3
  have := P91.CircleLength.finite c3
  have e2 : (d.2.2 : Measure ℂ) = (halfLength 2 (hfield d)).map bd := by rw [h2, finiteVersion_coe]
  refine ⟨e2, ⟨_, Real.exp_pos (lgm d), by rw [e2]; exact c3⟩, ?_⟩
  have := crit_shift c1 (lgm d); rwa [e] at this

theorem goodSet_ae (hu : U4_2_local_chaos) (hl : L4_4_limit) (s : ℝ) : ∀ᵐ d ∂S04.criticalDisk s, d ∈ goodSet := by
  have e0 : shapeLaw 2 = stripNoiseLaw := ite_eq_left rfl
  have m1 : AEMeasurable (fun ω => diskState 2 (S04.diskField 2 s ω)) (shapeLaw 2) := (P88.measurable_state 2 s).aemeasurable
  show ∀ᵐ d ∂(shapeLaw 2).map (fun ω => diskState 2 (S04.diskField 2 s ω)), d ∈ goodSet
  refine (ae_map_iff m1 measurable_goodSet).2 ?_
  have h1 := ae_of_ae_map (measurable_halfSample 2 1).aemeasurable (unitSet_ae hu hl)
  filter_upwards [h1] with ω hω
  refine ⟨?_, lengthState_eq 2 _⟩
  -- the sample with the length `s` is a shifted copy of the sample with the length one
  set k0 : HField := chg 2 hWin Complex.log (stripShape 2 ω)
  have hs : ∀ t, chg 2 hWin Complex.log (S04.diskField 2 t ω) = shift k0 (shiftConst 2 t ω) := fun t =>
    S08J.chg_shift S06P9.conf_log _ _
  have hω : shift k0 (shiftConst 2 1 ω) ∈ unitSet := by rw [← hs 1]; exact hω
  have hk : hfield (diskState 2 (S04.diskField 2 s ω)) = shift k0 (shiftConst 2 s ω) := hs s
  have hg := (unitSet_good hω).2.2.1
  rw [Measure.map_apply measurable_bd MeasurableSet.univ, preimage_univ, half_shift, Measure.smul_apply, smul_eq_mul,
    ENNReal.ofReal_one] at hg
  have hA : (halfLength 2 k0 univ).toReal = Real.exp (-shiftConst 2 1 ω) := by
    have := congrArg ENNReal.toReal hg
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le, ENNReal.toReal_one] at this
    rw [Real.exp_neg]; exact eq_inv_of_mul_eq_one_right this
  have hl : lgm (diskState 2 (S04.diskField 2 s ω)) = shiftConst 2 s ω - shiftConst 2 1 ω := by
    unfold lgm
    rw [hk, half_shift, Measure.smul_apply, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le, hA,
      ← Real.exp_add, Real.log_exp]; ring
  rw [hk, hl, shift_shift]
  convert hω using 2; ring

/-- The disk together with its perimeter is a measurable kernel. -/
theorem measurable_mixture : Measurable fun m : CallerMetadata => (S04.criticalDisk m.1).map (fun D => (m, D)) := by
  have h1 : Measurable fun p : CallerMetadata × StripNoise => diskState 2 (S04.diskField 2 p.1.1 p.2) := by
    refine (P130.measurable_state 2).comp (S04C3.meas_shift ((P90.measurable_stripShape 2).comp measurable_snd) ?_)
    have h : Measurable (shapePerimeter 2) := (measurable_mass 2).comp (P90.measurable_stripShape 2)
    exact (((measurable_fst.fst.div_const _).div (h.comp measurable_snd).ennreal_toReal).log).const_mul _
  have h2 : Measurable fun p : CallerMetadata × StripNoise => (p.1, diskState 2 (S04.diskField 2 p.1.1 p.2)) :=
    measurable_fst.prodMk h1
  have := shape_prob (γ := 2) (Or.inr rfl)
  have h3 : Measurable fun m : CallerMetadata => ((shapeLaw 2).map (Prod.mk m)).map
      fun p : CallerMetadata × StripNoise => (p.1, diskState 2 (S04.diskField 2 p.1.1 p.2)) :=
    (Measure.measurable_map _ h2).comp Measurable.map_prodMk_left
  convert h3 using 2 with m
  rw [Measure.map_map h2 measurable_prodMk_left]
  show ((shapeLaw 2).map _).map _ = _
  rw [Measure.map_map measurable_prodMk_left (P88.measurable_state 2 m.1)]; rfl

variable {d : DepthReader} {P : Measure ComparisonBase}

theorem measurable_disk (s n : ℕ) : Measurable fun b : ComparisonBase => (b.quantum s n).disk := by
  have h : Measurable fun b : ComparisonBase => (b.scalar, b.liouville, b.roots, b.quantum) := comap_measurable _
  have h' : Measurable fun q : QuantumChart => (q.disk, q.chart) := comap_measurable _
  exact h'.fst.comp ((measurable_pi_apply n).comp ((measurable_pi_apply s).comp h.snd.snd.snd))

/-- Every caller has a good disk. -/
theorem ae_good (hu : U4_2_local_chaos) (hl : L4_4_limit) {s n : ℕ} (h : CallerBirthMarginal d P s n) :
    ∀ᵐ b ∂P.restrict {b | Present d b s n}, GoodDisk (b.quantum s n).disk := by
  obtain ⟨h1, -, h2, -⟩ := h
  have hS : MeasurableSet {x : CallerMetadata × DiskState | x.2 ∈ goodSetᶜ} := measurable_snd measurable_goodSet.compl
  have h3 : ((P.restrict {b | Present d b s n}).map (fun b => callerMetadata d b s n)).bind (fun m =>
      (S04.criticalDisk m.1).map (fun D => (m, D))) {x | x.2 ∈ goodSetᶜ} = 0 := by
    rw [Measure.bind_apply hS measurable_mixture.aemeasurable]
    refine (lintegral_congr fun m => ?_).trans lintegral_zero
    rw [Measure.map_apply measurable_prodMk_left hS]
    exact goodSet_ae hu hl m.1
  have h4 := h2 h3
  rw [Measure.map_apply_of_aemeasurable (h1.prodMk (measurable_disk s n).aemeasurable) hS] at h4
  refine (measure_eq_zero_iff_ae_notMem.1 h4).mono fun b hb => goodSet_good ?_
  by_contra h5; exact hb h5

end CriticalFK.P223
