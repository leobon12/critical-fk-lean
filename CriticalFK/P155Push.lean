import CriticalFK.S07DefsRecursiveLaws
import CriticalFK.P103Law
import CriticalFK.P189Borel
import MoT.S34J1B

/-! P155, part 20: a property of the cut which sees the path and the excursions of the geometry only passes from a standard
Borel sample space to the law of the cut. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open scoped NNReal ENNReal Real
namespace CriticalFK.P155
open CriticalFK.S04 CriticalFK.S05 CriticalFK.S07

section Same
variable {d : MarkedD} {g g' : Geometry}

theorem g_trace (h : g'.full = g.full) : parentTrace d g' = parentTrace d g := by funext s; unfold parentTrace; rw [h]
theorem g_compl (h : g'.full = g.full) : complementAt d g' = complementAt d g := by funext s; unfold complementAt; rw [g_trace h]
theorem g_target (h : g'.full = g.full) : targetComponent d g' = targetComponent d g := by
  classical
  funext s
  have k : ∀ {p q : Set ℂ → Prop}, p = q → (if h : ∃! U, p U then h.exists.choose else ∅) = if h : ∃! U, q U then h.exists.choose else ∅ := by
    rintro p _ rfl; rfl
  exact k (by funext U; unfold IsTargetComponent; rw [g_compl h])
theorem g_birth (h : g'.full = g.full) : birthTime d g' = birthTime d g := by funext q; unfold birthTime; rw [g_target h]
theorem g_region (h : g'.full = g.full) : bornRegion d g' = bornRegion d g := by funext q; unfold bornRegion; rw [g_compl h, g_birth h]
theorem g_positive (h : g'.excursion = g.excursion) : isPositiveBirth g' = isPositiveBirth g := by funext s; unfold isPositiveBirth; rw [h]

/-- What is compared of two cut disks. -/
structure Like (c c' : PinchDisk S05.D) : Prop where
  chart : c'.chart = c.chart
  disk : c'.disk.1 = c.disk.1
  time : c'.time = c.time
  per : c'.perimeter = c.perimeter
  pos : c'.positive = c.positive

theorem g_cut (h : g'.full = g.full) (hx : g'.excursion = g.excursion) (n : ℕ) :
    Option.Rel Like (rawCut 2 d g n) (rawCut 2 d g' n) := by
  classical
  unfold rawCut
  dsimp only
  rw [g_birth h, g_region h, g_target h, g_trace h]
  split_ifs
  all_goals first
    | exact Option.Rel.none
    | exact Option.Rel.some ⟨rfl, rfl, rfl, rfl, by show decide _ = decide _; rw [g_positive hx]⟩

theorem rel_symm_some {α : Type} {R : α → α → Prop} {a b : Option α} (h : Option.Rel R a b) {y : α} (hy : b = some y) : ∃ x, a = some x ∧ R x y := by
  subst hy; cases h with | some h => exact ⟨_, rfl, h⟩

theorem rel_some {α : Type} {R : α → α → Prop} {a b : Option α} (h : Option.Rel R a b) {x : α} (hx : a = some x) : ∃ y, b = some y ∧ R x y := by
  subst hx; cases h with | some h => exact ⟨_, rfl, h⟩

theorem g_clock (h : g'.full = g.full) (hx : g'.excursion = g.excursion) : quantumClock 2 d g' = quantumClock 2 d g := by
  funext s
  have e : ∀ ε, S05.positiveCount (rawCut 2 d g') 0 s ε = S05.positiveCount (rawCut 2 d g) 0 s ε := fun ε => by
    unfold S05.positiveCount
    congr 2
    ext n
    have k := g_cut (d := d) h hx n
    constructor
    · rintro ⟨c, hc, h2, h3⟩
      obtain ⟨b, hb, L⟩ := rel_symm_some k hc
      refine ⟨b, hb, L.pos ▸ h2, ?_⟩
      unfold InWindow at h3 ⊢; rwa [L.time, L.per] at h3
    · rintro ⟨b, hb, h2, h3⟩
      obtain ⟨c, hc, L⟩ := rel_some k hb
      refine ⟨c, hc, L.pos.trans h2, ?_⟩
      unfold InWindow at h3 ⊢; rwa [L.time, L.per]
  unfold quantumClock recoveredClock
  simp only [e]

theorem g_off (h : g'.full = g.full) (hx : g'.excursion = g.excursion) {n : ℕ} {c' : PinchDisk S05.D}
    (hc : (cutReadout 2 (d, g')).exploration.offspring n = some c') :
    ∃ c, (cutReadout 2 (d, g)).exploration.offspring n = some c ∧ Like c c' := by
  obtain ⟨b', hb', rfl⟩ := Option.map_eq_some_iff.1 (show (rawCut 2 d g' n).map (pinchChild 2 d g') = some c' from hc)
  obtain ⟨b, hb, L⟩ := rel_symm_some (g_cut (d := d) h hx n) hb'
  refine ⟨pinchChild 2 d g b, show (rawCut 2 d g n).map (pinchChild 2 d g) = _ by rw [hb]; rfl, L.chart, L.disk, ?_, L.per, L.pos⟩
  show (quantumClock 2 d g' b'.time).toNNReal = (quantumClock 2 d g b.time).toNNReal
  rw [g_clock h hx, L.time]

theorem g_rem (h : g'.full = g.full) (hx : g'.excursion = g.excursion) {t : ℝ≥0} {p' : Component S05.D}
    (hp : (cutReadout 2 (d, g')).exploration.remaining t = some p') :
    ∃ p, (cutReadout 2 (d, g)).exploration.remaining t = some p ∧ p'.chart = p.chart ∧ p'.disk.1 = p.disk.1 := by
  classical
  change (if (t : ℝ≥0∞) < duration 2 d g' then some (stateAt 2 d g' (completeAt 2 d g' t)) else none) = some p' at hp
  have e1 : duration 2 d g' = duration 2 d g := by unfold duration; rw [g_clock h hx]
  have e2 : completeAt 2 d g' t = completeAt 2 d g t := by unfold completeAt; rw [g_clock h hx]
  rw [e1, e2] at hp
  split_ifs at hp with ht
  obtain rfl := Option.some.inj hp
  refine ⟨stateAt 2 d g (completeAt 2 d g t), ?_, ?_, ?_⟩
  · show (if (t : ℝ≥0∞) < duration 2 d g then some (stateAt 2 d g (completeAt 2 d g t)) else none) = _
    rw [ite_eq_left ht]
  · show componentChart (targetComponent d g' _) = componentChart (targetComponent d g _); rw [g_target h]
  · show pulledDisk 2 d.1.1 (componentChart (targetComponent d g' _)) = pulledDisk 2 d.1.1 (componentChart (targetComponent d g _)); rw [g_target h]

theorem branch_same (h : g'.full = g.full) (hx : g'.excursion = g.excursion) (H : BranchProxy (cutReadout 2 (d, g))) :
    BranchProxy (cutReadout 2 (d, g')) := by
  intro n c' hc'
  obtain ⟨c, hc, L⟩ := g_off h hx hc'
  obtain ⟨a, b⟩ := H n c hc
  refine ⟨by rw [L.chart, L.disk]; exact a, fun p' hp' => ?_⟩
  rw [L.time] at hp'
  obtain ⟨p, hp, e1, e2⟩ := g_rem h hx hp'
  rw [e1, e2]; exact b p hp

theorem post_same (h : g'.full = g.full) (hx : g'.excursion = g.excursion) {t : ℝ≥0} (H : PostProxy (cutReadout 2 (d, g)) t) :
    PostProxy (cutReadout 2 (d, g')) t := by
  intro p' hp'
  obtain ⟨p, hp, e1, e2⟩ := g_rem h hx hp'
  rw [e1, e2]; exact H p hp
end Same

theorem marked_standard : StandardBorelSpace MarkedD := by
  have h1 : StandardBorelSpace (FiniteMeasure ℂ) := P189.finite_standard
  have h2 : StandardBorelSpace StripField := LQGMetric.standardBorelSpace_distOn _
  have h3 : StandardBorelSpace DiskState := inferInstanceAs (StandardBorelSpace (StripField × FiniteMeasure ℂ × FiniteMeasure ℂ))
  exact inferInstanceAs (StandardBorelSpace ((DiskState × ℂ) × ℂ))

/-- What is read of a cut sample. -/
def readG (p : CutSample) : MarkedD × (ℕ → ℂ) × (ℕ → Option (ℝ≥0 × ℝ≥0)) :=
  (p.1, fun n => p.2.full (TopologicalSpace.denseSeq ℝ≥0 n), p.2.excursion)

theorem meas_readG : Measurable readG := by
  classical
  have hm : Measurable fun g : Geometry => (g.full, g.trunk, g.driver, g.force, g.clock,
      g.complete, g.excursion, decide (Continuous g.full), decide (Continuous g.trunk),
      decide (Continuous g.driver), decide (Continuous g.force)) := comap_measurable _
  have hf : Measurable fun g : Geometry => g.full := measurable_fst.comp hm
  have he : Measurable fun g : Geometry => g.excursion := measurable_snd.snd.snd.snd.snd.snd.fst.comp hm
  exact measurable_fst.prodMk ((measurable_pi_iff.2 fun n => (measurable_pi_apply _).comp (hf.comp measurable_snd)).prodMk (he.comp measurable_snd))

/-- **From the sample space to the law of the cut.** -/
theorem push {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {Φ : Ω → CutSample}
    (hΦ : AEMeasurable Φ μ) {R : CutSample → Prop} (hR : ∀ᵐ w ∂μ, R (Φ w)) (ht : ∀ᵐ w ∂μ, P103.Tame (Φ w).2)
    (hcong : ∀ d g g', g'.full = g.full → g'.excursion = g.excursion → R (d, g) → R (d, g')) : ∀ᵐ p ∂μ.map Φ, R p := by
  have hs1 := marked_standard
  have hs2 : StandardBorelSpace (Option (ℝ≥0 × ℝ≥0)) := IGBlueprint.Lib.N79_1Std.option_standard
  have mT : MeasurableSet {p : CutSample | P103.Tame p.2} := P103.measurableSet_tame.preimage measurable_snd
  have eΦ := hΦ.ae_eq_mk
  have h1 : ∀ᵐ w ∂μ, ∀ d g, P103.Tame g → readG (d, g) = readG (hΦ.mk Φ w) → R (d, g) := by
    filter_upwards [hR, ht, eΦ] with w a b c d g hg he
    rw [← c] at he
    have e1 : d = (Φ w).1 := congrArg Prod.fst he
    have e2 : g.full = (Φ w).2.full := Continuous.ext_on (TopologicalSpace.denseRange_denseSeq ℝ≥0) hg.1 b.1 (by
      rintro _ ⟨n, rfl⟩; exact congrFun (congrArg (fun q => q.2.1) he) n)
    have e3 : g.excursion = (Φ w).2.excursion := congrArg (fun q => q.2.2) he
    rw [e1]; exact hcong _ _ _ e2 e3 a
  have h2 := S34J1.ae_map' (p := fun y => ∀ d g, P103.Tame g → readG (d, g) = y → R (d, g)) (meas_readG.comp hΦ.measurable_mk) h1
  rw [← Measure.map_map meas_readG hΦ.measurable_mk, ← Measure.map_congr eΦ] at h2
  filter_upwards [ae_of_ae_map meas_readG.aemeasurable h2, (ae_map_iff hΦ mT).2 ht] with p a b
  exact a p.1 p.2 b rfl

end CriticalFK.P155
