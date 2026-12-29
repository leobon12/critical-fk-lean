import CriticalFK.P114Paths
import CriticalFK.P114Zeros
import CriticalFK.S05Statements2
import CriticalFK.P105BesselScale
import MoT.S08FD
import MoT.S08IC

/-! P114: the first zero of the gap at which a given real point is dead, as a stopping time of a branch, and
the restart of the driver there. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
namespace CriticalFK.P114
open CriticalFK.S05
open MoT.S15A22 (Dr gp measurable_gp gp_absorb gp_congr)
open MoT.S15A1 (aft)
open MoT.S08F (hit measurable_hit isClosed_hits)
open P106 (Ok Gen)

theorem cm_meas {α : Type*} [MeasurableSpace α] {f : α → Dr} (h : ∀ t, Measurable fun a => f a t) : Measurable f :=
  measurable_iff_comap_le.2 ((MeasurableSpace.comap_mono P105.comap_eval).trans
    (by rw [MeasurableSpace.comap_comp]; exact (measurable_pi_iff.2 h).comap_le))

/-! ### The clock of the stop -/

/-- It vanishes at the zeros of the gap at which `x` is dead, and at the zeros after `N`. -/
def ff (x : ℝ) (N : ℝ≥0) (p : Dr × Dr) : Dr :=
  ⟨fun s => |p.2 s| + min |gp x p.1 s| (max ((N : ℝ) - s) 0),
    (p.2.continuous.abs).add ((gp x p.1).continuous.abs.min ((continuous_const.sub NNReal.continuous_coe).max continuous_const))⟩

theorem ff_zero {x : ℝ} {N : ℝ≥0} {p : Dr × Dr} {s : ℝ≥0} : ff x N p s = 0 ↔ p.2 s = 0 ∧ (gp x p.1 s = 0 ∨ N ≤ s) := by
  show |p.2 s| + min |gp x p.1 s| (max ((N : ℝ) - s) 0) = 0 ↔ _
  have h2 : 0 ≤ min |gp x p.1 s| (max ((N : ℝ) - s) 0) := le_min (abs_nonneg _) (le_max_right _ _)
  rw [add_eq_zero_iff_of_nonneg (abs_nonneg _) h2, abs_eq_zero]
  refine and_congr_right fun _ => ⟨fun h => ?_, ?_⟩
  · rcases min_choice |gp x p.1 s| (max ((N : ℝ) - s) 0) with k | k
    · left; rwa [k, abs_eq_zero] at h
    · right; rw [k] at h
      have := le_max_left ((N : ℝ) - s) 0
      rw [h] at this
      exact_mod_cast sub_nonpos.1 this
  · rintro (h | h)
    · rw [h, abs_zero]; exact min_eq_left (le_max_right _ _)
    · have : max ((N : ℝ) - s) 0 = 0 := max_eq_right (sub_nonpos.2 (by exact_mod_cast h))
      rw [this]; exact min_eq_right (abs_nonneg _)

theorem ff_measJ (N : ℝ≥0) : Measurable fun p : (Dr × Dr) × ℝ => ff p.2 N p.1 := cm_meas fun t => by
  show Measurable fun p : (Dr × Dr) × ℝ => |p.1.2 t| + min |gp p.2 p.1.1 t| (max ((N : ℝ) - t) 0)
  have h1 : Measurable fun p : (Dr × Dr) × ℝ => p.1.2 t := (MoT.S15A22.measurable_atT measurable_fst.snd measurable_const)
  have h2 : Measurable fun p : (Dr × Dr) × ℝ => gp p.2 p.1.1 t := measurable_gp measurable_snd measurable_fst.fst measurable_const
  exact (measurable_norm.comp h1).add ((measurable_norm.comp h2).min measurable_const)

theorem ff_meas (x : ℝ) (N : ℝ≥0) : Measurable (ff x N) := (ff_measJ N).comp (measurable_id.prodMk measurable_const)

/-- The two pairs agree up to `t`. -/
def Agr (t : ℝ≥0) (p p' : Dr × Dr) : Prop := ∀ s ≤ t, p.1 s = p'.1 s ∧ p.2 s = p'.2 s

theorem gp_agr {t : ℝ≥0} {p p' : Dr × Dr} (h : Agr t p p') {s : ℝ≥0} (hs : s ≤ t) (x : ℝ) : gp x p.1 s = gp x p'.1 s :=
  gp_congr fun u hu => (h u (hu.trans hs)).1

theorem ff_agr {t : ℝ≥0} {p p' : Dr × Dr} (h : Agr t p p') (x : ℝ) (N : ℝ≥0) {s : ℝ≥0} (hs : s ≤ t) : ff x N p s = ff x N p' s := by
  show |p.2 s| + min |gp x p.1 s| _ = |p'.2 s| + min |gp x p'.1 s| _
  rw [gp_agr h hs, (h s hs).2]

/-- The stop. -/
def stp (x : ℝ) (N : ℝ≥0) (p : Dr × Dr) : ℝ≥0 := hit (ff x N p)

theorem stp_meas (x : ℝ) (N : ℝ≥0) : Measurable (stp x N) := measurable_hit.comp (ff_meas x N)

/-- The stop has occurred up to `t`. -/
def Bt (x : ℝ) (N t : ℝ≥0) : Set (Dr × Dr) := {p | ∃ s ≤ t, ff x N p s = 0}

theorem bt_meas (x : ℝ) (N t : ℝ≥0) : MeasurableSet (Bt x N t) := (isClosed_hits t).measurableSet.preimage (ff_meas x N)

theorem stp_le {x : ℝ} {N t : ℝ≥0} {p : Dr × Dr} (h : p ∈ Bt x N t) : stp x N p ≤ t := by
  obtain ⟨s, hs, hs'⟩ := h
  exact (csInf_le (OrderBot.bddBelow _) (show s ∈ {s | ff x N p s = 0} from hs')).trans hs

theorem stp_zero {x : ℝ} {N t : ℝ≥0} {p : Dr × Dr} (h : p ∈ Bt x N t) : ff x N p (stp x N p) = 0 := by
  obtain ⟨s, hs, hs'⟩ := h
  exact MoT.S08I.hit_mem ⟨s, hs'⟩

theorem bt_iff {x : ℝ} {N t : ℝ≥0} {p : Dr × Dr} (h : ∃ s, ff x N p s = 0) : p ∈ Bt x N t ↔ stp x N p ≤ t :=
  ⟨stp_le, fun k => ⟨_, k, MoT.S08I.hit_mem h⟩⟩

theorem bt_agr {x : ℝ} {N t : ℝ≥0} {p p' : Dr × Dr} (h : Agr t p p') : p ∈ Bt x N t ↔ p' ∈ Bt x N t :=
  exists_congr fun s => and_congr_right fun hs => by rw [ff_agr h x N hs]

theorem stp_agr {x : ℝ} {N t : ℝ≥0} {p p' : Dr × Dr} (h : Agr t p p') (hp : p ∈ Bt x N t) : stp x N p' = stp x N p := by
  refine MoT.S08F.hit_eq ?_ fun s hs => ?_
  · rw [← ff_agr h x N (stp_le hp)]; exact stp_zero hp
  · rw [← ff_agr h x N (hs.le.trans (stp_le hp))]; exact MoT.S08I.hit_ne hs

/-- At the stop the point `x` is swallowed alone. -/
def Ae (x : ℝ) (N : ℝ≥0) : Set (Dr × Dr) := {p | ((p, x), stp x N p) ∈ LonQ}

theorem ae_measJ (N : ℝ≥0) : MeasurableSet {q : (Dr × Dr) × ℝ | q.1 ∈ Ae q.2 N} :=
  lonQ_meas.preimage (measurable_id.prodMk (measurable_hit.comp (ff_measJ N)))

theorem ae_meas (x : ℝ) (N : ℝ≥0) : MeasurableSet (Ae x N) :=
  lonQ_meas.preimage ((measurable_id.prodMk measurable_const).prodMk (stp_meas x N))

theorem lonQ_agr {x : ℝ} {t s : ℝ≥0} {p p' : Dr × Dr} (h : Agr t p p') (hs : s ≤ t) : ((p, x), s) ∈ LonQ ↔ ((p', x), s) ∈ LonQ := by
  show (p.2 s = 0 ∧ gp x p.1 s = 0 ∧ (∀ n : ℕ, rationalTime n < s → gp x p.1 (rationalTime n) ≠ 0) ∧ ∀ q : ℚ, x < q → gp q p.1 s ≠ 0) ↔
    (p'.2 s = 0 ∧ gp x p'.1 s = 0 ∧ (∀ n : ℕ, rationalTime n < s → gp x p'.1 (rationalTime n) ≠ 0) ∧ ∀ q : ℚ, x < q → gp q p'.1 s ≠ 0)
  rw [(h s hs).2, gp_agr h hs]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr (forall_congr' fun n => imp_congr_right fun hn => ?_)
    (forall_congr' fun q => imp_congr_right fun _ => by rw [gp_agr h hs])
  rw [gp_agr h (hn.le.trans hs)]

theorem ae_agr {x : ℝ} {N t : ℝ≥0} {p p' : Dr × Dr} (h : Agr t p p') : p ∈ Ae x N ∩ Bt x N t ↔ p' ∈ Ae x N ∩ Bt x N t := by
  have key : ∀ {p p' : Dr × Dr}, Agr t p p' → p ∈ Ae x N ∩ Bt x N t → p' ∈ Ae x N ∩ Bt x N t := fun {p p'} h k => by
    refine ⟨?_, (bt_agr h).1 k.2⟩
    show ((p', x), stp x N p') ∈ LonQ
    rw [stp_agr h k.2]
    exact (lonQ_agr h (stp_le k.2)).1 k.1
  exact ⟨key h, key fun s hs => ⟨(h s hs).1.symm, (h s hs).2.symm⟩⟩

/-! ### The pair of a branch -/

open scoped Classical in
/-- The driver, seen from the side `i`, and the gap. -/
def pr (i : Bool) (g : Geometry) : Dr × Dr :=
  if h : Ok g ∧ Continuous g.force then (⟨fun t => sg i * g.driver t, continuous_const.mul h.1.2.2.1⟩, ⟨fun t => g.driver t - g.force t, h.1.2.2.1.sub h.2⟩) else 0

theorem pr_eq (i : Bool) {g : Geometry} (h : Ok g) (h' : Continuous g.force) (t : ℝ≥0) :
    (pr i g).1 t = sg i * g.driver t ∧ (pr i g).2 t = g.driver t - g.force t := by
  unfold pr; rw [dif_pos ⟨h, h'⟩]; exact ⟨rfl, rfl⟩

theorem pr_meas (i : Bool) : Measurable (pr i) := by
  classical
  suffices h : (∀ t, Measurable fun g => (pr i g).1 t) ∧ ∀ t, Measurable fun g => (pr i g).2 t from
    (cm_meas (f := fun g => (pr i g).1) h.1).prodMk (cm_meas (f := fun g => (pr i g).2) h.2)
  have hs : MeasurableSet {g : Geometry | Ok g ∧ Continuous g.force} := P106.measurableSet_ok.inter P106.measurableSet_force
  refine ⟨fun t => ?_, fun t => ?_⟩
  · have : (fun g => (pr i g).1 t) = fun g => if Ok g ∧ Continuous g.force then sg i * g.driver t else 0 := by
      ext g; unfold pr; split_ifs <;> rfl
    rw [this]; exact Measurable.ite hs ((P106.measurable_driver t).const_mul _) measurable_const
  · have : (fun g => (pr i g).2 t) = fun g => if Ok g ∧ Continuous g.force then g.driver t - g.force t else 0 := by
      ext g; unfold pr; split_ifs <;> rfl
    rw [this]; exact Measurable.ite hs ((P106.measurable_driver t).sub (P106.measurable_force t)) measurable_const

theorem Nice.ok {g : Geometry} (h : Nice g) : Ok g := ⟨h.gen.tame, h.gen.full0, h.gen.cont, h.gen.zero⟩
theorem Nice.pr {g : Geometry} (h : Nice g) (i : Bool) (t : ℝ≥0) :
    (pr i g).1 t = sg i * g.driver t ∧ (pr i g).2 t = g.driver t - g.force t := pr_eq i h.ok h.fc t
theorem Nice.pr0 {g : Geometry} (h : Nice g) (i : Bool) : (P114.pr i g).1 0 = 0 := by rw [(h.pr i 0).1, h.gen.zero, mul_zero]
theorem Nice.prZ {g : Geometry} (h : Nice g) (i : Bool) (t : ℝ≥0) : (P114.pr i g).2 t = 0 ↔ t ∈ Zg g := by
  rw [(h.pr i t).2]; exact sub_eq_zero
theorem Nice.stop {g : Geometry} (h : Nice g) (i : Bool) (x : ℝ) (N : ℝ≥0) : ∃ s, ff x N (P114.pr i g) s = 0 := by
  obtain ⟨u, hu, hu'⟩ := h.late N
  exact ⟨u, ff_zero.2 ⟨(h.prZ i u).2 hu', Or.inr hu⟩⟩

/-! ### Events of the past -/

/-- Borel sets of pairs are traces of product measurable sets. -/
theorem trace_set {B : Set (Dr × Dr)} (hB : MeasurableSet B) : ∃ B' : Set ((ℝ≥0 → ℝ) × (ℝ≥0 → ℝ)), MeasurableSet B' ∧
    ∀ p : Dr × Dr, p ∈ B ↔ ((p.1 : ℝ≥0 → ℝ), (p.2 : ℝ≥0 → ℝ)) ∈ B' := by
  have h : (inferInstance : MeasurableSpace (Dr × Dr)) ≤
      MeasurableSpace.comap (fun p : Dr × Dr => ((p.1 : ℝ≥0 → ℝ), (p.2 : ℝ≥0 → ℝ))) inferInstance := by
    show MeasurableSpace.prod _ _ ≤ _
    refine sup_le ?_ ?_
    · refine (MeasurableSpace.comap_mono P105.comap_eval).trans ?_
      rw [MeasurableSpace.comap_comp]
      exact measurable_iff_comap_le.1 (measurable_fst.comp (comap_measurable _))
    · refine (MeasurableSpace.comap_mono P105.comap_eval).trans ?_
      rw [MeasurableSpace.comap_comp]
      exact measurable_iff_comap_le.1 (measurable_snd.comp (comap_measurable _))
  obtain ⟨B', h1, h2⟩ := h B hB
  exact ⟨B', h1, fun p => by rw [← h2]; rfl⟩

/-- The path stopped at `t`. -/
def stopC (t : ℝ≥0) (w : Dr) : Dr := ⟨fun s => w (min s t), w.continuous.comp (continuous_id.min continuous_const)⟩

theorem past_of {F : Type} [MeasurableSpace F] (P : Measure F) [IsProbabilityMeasure P] {κ : ℝ} [IsProbabilityMeasure (branchLaw κ)]
    (hN : ∀ᵐ g ∂branchLaw κ, Nice g) (i : Bool) {t : ℝ≥0}
    {B : Set (Dr × Dr)} (hB : MeasurableSet B) (hinv : ∀ p p', Agr t p p' → (p ∈ B ↔ p' ∈ B)) {S : Set (F × Geometry)}
    (hS : ∀ p : F × Geometry, Nice p.2 → (p ∈ S ↔ pr i p.2 ∈ B)) : MeasurableSet[enlargedGeometricPast P κ t] S := by
  obtain ⟨B', hB', hBB⟩ := trace_set hB
  refine (MeasurableSpace.measurableSet_iInf (m := fun u : {u : ℝ≥0 // t < u} => _)).2 fun u => ?_
  obtain ⟨u, hu⟩ := u
  let T : Set (F × Geometry) := {p | ((fun s => sg i * p.2.driver (min s u)), fun s => p.2.driver (min s u) - p.2.force (min s u)) ∈ B'}
  have hT : MeasurableSet[MeasurableSpace.prod inferInstance (geometricPast u)] T := by
    have h1 : Measurable[geometricPast u] fun g : Geometry => (fun s : ℝ≥0 => (g.full (min s u), g.driver (min s u), g.force (min s u))) :=
      comap_measurable _
    have h2 : Measurable fun h : ℝ≥0 → ℂ × ℝ × ℝ => ((fun s => sg i * (h s).2.1), fun s => (h s).2.1 - (h s).2.2) :=
      (measurable_pi_iff.2 fun s => ((measurable_pi_apply s).snd.fst).const_mul _).prodMk
        (measurable_pi_iff.2 fun s => ((measurable_pi_apply s).snd.fst).sub (measurable_pi_apply s).snd.snd)
    exact (@measurable_snd F Geometry _ (geometricPast u)) ((h2.comp h1) hB')
  have hae : ∀ p : F × Geometry, Nice p.2 → (p ∈ S ↔ p ∈ T) := fun p hp => by
    rw [hS p hp, hinv _ (stopC u (pr i p.2).1, stopC u (pr i p.2).2) fun s hs => ?_, hBB]
    · have e1 : ((stopC u (pr i p.2).1 : Dr) : ℝ≥0 → ℝ) = fun s => sg i * p.2.driver (min s u) := funext fun s => (hp.pr i _).1
      have e2 : ((stopC u (pr i p.2).2 : Dr) : ℝ≥0 → ℝ) = fun s => p.2.driver (min s u) - p.2.force (min s u) := funext fun s => (hp.pr i _).2
      show ((stopC u (pr i p.2).1 : ℝ≥0 → ℝ), (stopC u (pr i p.2).2 : ℝ≥0 → ℝ)) ∈ B' ↔ _
      rw [e1, e2]; rfl
    · have : min s u = s := min_eq_left (hs.trans hu.le)
      exact ⟨by show _ = (pr i p.2).1 (min s u); rw [this], by show _ = (pr i p.2).2 (min s u); rw [this]⟩
  have hbad : (P.prod (branchLaw κ)) {p | ¬ Nice p.2} = 0 := ae_iff.1 (Measure.quasiMeasurePreserving_snd.ae hN)
  have hnull : ∀ A : Set (F × Geometry), A ⊆ {p | ¬ Nice p.2} →
      MeasurableSet[nullCompletion (P.prod (branchLaw κ)) (MeasurableSpace.prod inferInstance (geometricPast u))] A := fun A hA =>
    (le_sup_right : _ ≤ nullCompletion _ _) A (MeasurableSpace.measurableSet_generateFrom (measure_mono_null hA hbad))
  have e : S = (T \ (T \ S)) ∪ (S \ T) := by
    ext p; by_cases h1 : p ∈ S <;> by_cases h2 : p ∈ T <;> simp [h1, h2]
  rw [e]
  refine @MeasurableSet.union _ (nullCompletion _ _) _ _ (@MeasurableSet.diff _ (nullCompletion _ _) _ _
    ((le_sup_left : _ ≤ nullCompletion _ _) T hT) (hnull _ fun p hp hn => hp.2 ((hae p hn).2 hp.1))) (hnull _ fun p hp hn => hp.2 ((hae p hn).1 hp.1))

theorem ind_eq {α β : Type*} {Q : Set α} {T : Set β} {a : α} {b : β} (h : a ∈ Q ↔ b ∈ T) :
    Q.indicator (1 : α → ℝ≥0∞) a = T.indicator (1 : β → ℝ≥0∞) b := by
  by_cases k : a ∈ Q
  · rw [indicator_of_mem k, indicator_of_mem (h.1 k)]; rfl
  · rw [indicator_of_notMem k, indicator_of_notMem fun k' => k (h.2 k')]

/-- **The restart of the driver** at the first zero of a clock `f`, on an event `A0` of its past. -/
theorem restart_gen (hR : IndependentFieldRestart) {κ : ℝ} (h1 : 8 / 3 < κ) (h2 : κ < 4) [IsProbabilityMeasure (branchLaw κ)]
    (hN : ∀ᵐ g ∂branchLaw κ, Nice g) (i : Bool) {f : Dr × Dr → Dr} (hf : Measurable f)
    (hfa : ∀ t p p', Agr t p p' → ∀ s ≤ t, f p s = f p' s) (hfz : ∀ g, Nice g → ∃ s, f (pr i g) s = 0)
    (hf0 : ∀ p s, f p s = 0 → p.2 s = 0) {A0 : Set (Dr × Dr)} (hA : MeasurableSet A0)
    (hAa : ∀ t p p', Agr t p p' → (∃ s ≤ t, f p s = 0) → (p ∈ A0 ↔ p' ∈ A0)) {E : Set Dr} (hE : MeasurableSet E) :
    branchLaw κ {g | pr i g ∈ A0 ∧ aft (hit (f (pr i g))) (pr i g).1 ∈ E} =
      branchLaw κ {g | pr i g ∈ A0} * branchLaw κ {g | (pr i g).1 ∈ E} := by
  let P : Measure Unit := Measure.dirac ()
  obtain ⟨E', hE', hEE⟩ := trace_set (hE.preimage measurable_fst)
  let σ : Unit × Geometry → ℝ≥0 := fun p => hit (f (pr i p.2))
  let A : Set (Unit × Geometry) := {p | pr i p.2 ∈ A0}
  let Q : Set BranchView := {v | ((fun t => sg i * v.2.1 t), (0 : ℝ≥0 → ℝ)) ∈ E'}
  have hQ : MeasurableSet Q := by
    have : Measurable fun v : BranchView => ((fun t => sg i * v.2.1 t), (0 : ℝ≥0 → ℝ)) :=
      (measurable_pi_iff.2 fun s => ((measurable_pi_apply s).comp measurable_snd.fst).const_mul _).prodMk measurable_const
    exact this hE'
  have hEQ : ∀ w : Dr, w ∈ E ↔ ((w : ℝ≥0 → ℝ), (0 : ℝ≥0 → ℝ)) ∈ E' := fun w => hEE (w, 0)
  have hm : ∀ S : Set Geometry, MeasurableSet S → (P.prod (branchLaw κ)) {p | p.2 ∈ S} = branchLaw κ S := fun S hS =>
    (measurePreserving_snd (μ := P) (ν := branchLaw κ)).measure_preimage hS.nullMeasurableSet
  have hNN : ∀ᵐ p ∂P.prod (branchLaw κ), Nice p.2 := Measure.quasiMeasurePreserving_snd.ae hN
  have hBm : ∀ t : ℝ≥0, MeasurableSet {p : Dr × Dr | ∃ s ≤ t, f p s = 0} := fun t => (isClosed_hits t).measurableSet.preimage hf
  have hBa : ∀ t p p', Agr t p p' → ((∃ s ≤ t, f p s = 0) ↔ ∃ s ≤ t, f p' s = 0) := fun t p p' h =>
    exists_congr fun s => and_congr_right fun hs => by rw [hfa t p p' h s hs]
  have hBi : ∀ (t : ℝ≥0) (p : Unit × Geometry), Nice p.2 → (σ p ≤ t ↔ ∃ s ≤ t, f (pr i p.2) s = 0) := fun t p hp =>
    ⟨fun k => ⟨_, k, MoT.S08I.hit_mem (hfz _ hp)⟩, fun ⟨s, hs, hs'⟩ =>
      (csInf_le (OrderBot.bddBelow _) (show s ∈ {s | f (pr i p.2) s = 0} from hs')).trans hs⟩
  have key := hR κ h1 h2 Unit P inferInstance σ
    (fun t => past_of P hN i (hBm t) (hBa t) fun p hp => hBi t p hp)
    (hNN.mono fun p hp => (hp.prZ i _).1 (hf0 _ _ (MoT.S08I.hit_mem (hfz _ hp))))
    A
    (fun t => past_of P hN i (hA.inter (hBm t)) (fun p p' h =>
        ⟨fun k => ⟨(hAa t p p' h k.2).1 k.1, (hBa t p p' h).1 k.2⟩, fun k => ⟨(hAa t p p' h ((hBa t p p' h).2 k.2)).2 k.1, (hBa t p p' h).2 k.2⟩⟩)
      fun p hp => and_congr_right fun _ => hBi t p hp)
    (Q.indicator 1) (measurable_one.indicator hQ)
  have m1 : Measurable fun g => hit (f (pr i g)) := measurable_hit.comp (hf.comp (pr_meas i))
  have hTm : MeasurableSet {g | aft (hit (f (pr i g))) (pr i g).1 ∈ E} := by
    refine hE.preimage (cm_meas fun t => ?_)
    show Measurable fun g => (pr i g).1 (hit (f (pr i g)) + t) - (pr i g).1 (hit (f (pr i g)))
    exact (MoT.S15A22.measurable_atT (pr_meas i).fst (m1.add_const t)).sub (MoT.S15A22.measurable_atT (pr_meas i).fst m1)
  have hl : (∫⁻ p in A, Q.indicator 1 (restartedView p.2 (σ p)) ∂P.prod (branchLaw κ)) =
      branchLaw κ {g | pr i g ∈ A0 ∧ aft (hit (f (pr i g))) (pr i g).1 ∈ E} := by
    have e1 : (∫⁻ p in A, Q.indicator (1 : BranchView → ℝ≥0∞) (restartedView p.2 (σ p)) ∂P.prod (branchLaw κ)) =
        ∫⁻ p in A, ({p : Unit × Geometry | aft (hit (f (pr i p.2))) (pr i p.2).1 ∈ E}.indicator 1) p ∂P.prod (branchLaw κ) := by
      refine lintegral_congr_ae ((ae_restrict_of_ae hNN).mono fun p hp => ind_eq ?_)
      refine Iff.trans ?_ (hEQ _).symm
      have : ((aft (hit (f (pr i p.2))) (pr i p.2).1 : Dr) : ℝ≥0 → ℝ) = fun t => sg i * (p.2.driver (σ p + t) - p.2.driver (σ p)) := by
        ext t; rw [MoT.S15A1.aft_apply, (hp.pr i _).1, (hp.pr i _).1, mul_sub]
      rw [this]; rfl
    have e2 := lintegral_indicator_one (μ := (P.prod (branchLaw κ)).restrict A) (hTm.preimage (measurable_snd (α := Unit)))
    rw [e1]
    refine e2.trans ?_
    rw [Measure.restrict_apply (hTm.preimage measurable_snd), inter_comm]
    exact hm _ ((hA.preimage (pr_meas i)).inter hTm)
  have hr : (∫⁻ g, Q.indicator 1 (branchView g) ∂branchLaw κ) = branchLaw κ {g | (pr i g).1 ∈ E} := by
    refine Eq.trans ?_ (lintegral_indicator_one (μ := branchLaw κ) (hE.preimage (pr_meas i).fst))
    refine lintegral_congr_ae (hN.mono fun g hg => ind_eq ?_)
    refine Iff.trans ?_ (hEQ _).symm
    have : ((pr i g).1 : ℝ≥0 → ℝ) = fun t => sg i * g.driver t := funext fun t => (hg.pr i t).1
    rw [this]; rfl
  rw [← hl, key, hr]
  exact congrArg (· * _) (hm _ (hA.preimage (pr_meas i)))

/-- The restart at the time at which `x` is swallowed alone. -/
theorem restart_ev (hR : IndependentFieldRestart) {κ : ℝ} (h1 : 8 / 3 < κ) (h2 : κ < 4) [IsProbabilityMeasure (branchLaw κ)]
    (hN : ∀ᵐ g ∂branchLaw κ, Nice g) (i : Bool) (x : ℝ) (N : ℝ≥0) {E : Set Dr} (hE : MeasurableSet E) :
    branchLaw κ {g | pr i g ∈ Ae x N ∧ aft (stp x N (pr i g)) (pr i g).1 ∈ E} =
      branchLaw κ {g | pr i g ∈ Ae x N} * branchLaw κ {g | (pr i g).1 ∈ E} :=
  restart_gen hR h1 h2 hN i (ff_meas x N) (fun _ _ _ h _ hs => ff_agr h x N hs) (fun _ hg => hg.stop i x N)
    (fun _ _ h => (ff_zero.1 h).1) (ae_meas x N) (fun _ _ _ h hp => ⟨fun k => ((ae_agr h).1 ⟨k, hp⟩).1,
      fun k => ((ae_agr h).2 ⟨k, (bt_agr h).1 hp⟩).1⟩) hE

/-- The clock of the first zero at or after `r`. -/
def fz (r : ℝ≥0) (p : Dr × Dr) : Dr := ⟨fun s => |p.2 s| + max ((r : ℝ) - s) 0,
  (p.2.continuous.abs).add ((continuous_const.sub NNReal.continuous_coe).max continuous_const)⟩

theorem fz_zero {r : ℝ≥0} {p : Dr × Dr} {s : ℝ≥0} : fz r p s = 0 ↔ p.2 s = 0 ∧ r ≤ s := by
  show |p.2 s| + max ((r : ℝ) - s) 0 = 0 ↔ _
  rw [add_eq_zero_iff_of_nonneg (abs_nonneg _) (le_max_right _ _), abs_eq_zero, max_eq_right_iff, sub_nonpos, NNReal.coe_le_coe]

theorem fz_meas (r : ℝ≥0) : Measurable (fz r) := cm_meas fun t => by
  show Measurable fun p : Dr × Dr => |p.2 t| + max ((r : ℝ) - t) 0
  exact (measurable_norm.comp (MoT.S15A22.measurable_atT measurable_snd measurable_const)).add measurable_const

/-- The first zero of the gap at or after `r`. -/
def zt (i : Bool) (g : Geometry) (r : ℝ≥0) : ℝ≥0 := hit (fz r (pr i g))

theorem Nice.zt {g : Geometry} (h : Nice g) (i : Bool) (r : ℝ≥0) :
    P114.zt i g r ∈ Zg g ∧ r ≤ P114.zt i g r ∧ ∀ s ∈ Zg g, r ≤ s → P114.zt i g r ≤ s := by
  obtain ⟨u, hu, hu'⟩ := h.late r
  have := fz_zero.1 (MoT.S08I.hit_mem (f := fz r (P114.pr i g)) ⟨u, fz_zero.2 ⟨(h.prZ i u).2 hu', hu⟩⟩)
  exact ⟨(h.prZ i _).1 this.1, this.2, fun s hs hs' => csInf_le (OrderBot.bddBelow _)
    (show s ∈ {s | fz r (P114.pr i g) s = 0} from fz_zero.2 ⟨(h.prZ i s).2 hs, hs'⟩)⟩

/-- The driver after the first zero at or after `r` has the law of the driver. -/
theorem restart_zt (hR : IndependentFieldRestart) {κ : ℝ} (h1 : 8 / 3 < κ) (h2 : κ < 4) [IsProbabilityMeasure (branchLaw κ)]
    (hN : ∀ᵐ g ∂branchLaw κ, Nice g) (i : Bool) (r : ℝ≥0) {E : Set Dr} (hE : MeasurableSet E)
    (h : ∀ᵐ g ∂branchLaw κ, (pr i g).1 ∈ E) : ∀ᵐ g ∂branchLaw κ, aft (zt i g r) (pr i g).1 ∈ E := by
  have key := restart_gen hR h1 h2 hN i (A0 := univ) (fz_meas r) (fun t p p' h s hs => by
      show |p.2 s| + _ = |p'.2 s| + _
      rw [(h s hs).2]) (fun g hg => by
        obtain ⟨u, hu, hu'⟩ := hg.late r
        exact ⟨u, fz_zero.2 ⟨(hg.prZ i u).2 hu', hu⟩⟩) (fun _ _ h => (fz_zero.1 h).1) MeasurableSet.univ
      (fun _ _ _ _ _ => Iff.rfl) hE.compl
  have h0 : branchLaw κ {g | (pr i g).1 ∈ Eᶜ} = 0 := ae_iff.1 h
  rw [h0, mul_zero] at key
  exact ae_iff.2 (measure_mono_null (fun g hg => show pr i g ∈ (univ : Set (Dr × Dr)) ∧ _ from ⟨trivial, hg⟩) key)

end CriticalFK.P114
