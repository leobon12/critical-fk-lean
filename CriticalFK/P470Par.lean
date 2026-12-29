import CriticalFK.P100Match
import CriticalFK.P114Coord
import CriticalFK.S44Defs

/-! P470, part 5: one exploration is, from the raw time `x₀` on, the image of another one under a chart `f` of its remaining domain.
Births, regions and cuts correspond. Used twice: two targets before their separation (`f = id`, `x₀ = 0`), and the exploration after a restart. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory MoT
open IGBlueprint
open scoped ENNReal NNReal
namespace CriticalFK.P470
open S05 S44
open P112 (Cht Marks)
open P100 (Fine2 Cuts)

/-- `g` on `[x₀, X)` is the image of `g'` on `[0, X')` under `f`, with the time change `φ`. -/
structure Par (f : ℂ → ℂ) (φ : ℝ≥0 → ℝ≥0) (d d' : MarkedD) (g g' : Geometry) (x₀ : ℝ≥0) (X X' : ℝ≥0∞) : Prop where
  marks : Marks d
  marks' : Marks d'
  fin : Fine2 g
  fin' : Fine2 g'
  cht : Cht (targetComponent d g x₀) f
  start : (x₀ : ℝ≥0∞) < X
  zero : φ x₀ = 0
  mono : ∀ s t, x₀ ≤ s → s < t → (t : ℝ≥0∞) < X → φ s < φ t
  maps : ∀ s, x₀ ≤ s → (s : ℝ≥0∞) < X → (φ s : ℝ≥0∞) < X'
  onto : ∀ s' : ℝ≥0, (s' : ℝ≥0∞) < X' → ∃ s, x₀ ≤ s ∧ (s : ℝ≥0∞) < X ∧ φ s = s'
  trace : ∀ s, x₀ ≤ s → (s : ℝ≥0∞) < X → parentTrace d g s = f (parentTrace d' g' (φ s))
  dom : ∀ s, x₀ ≤ s → (s : ℝ≥0∞) < X → targetComponent d g s = f '' targetComponent d' g' (φ s)
  tour : ∀ s, x₀ ≤ s → (s : ℝ≥0∞) < X → (InTour g s ↔ InTour g' (φ s))
  field : unitField 2 d'.1.1 = chg 2 dWin f (unitField 2 d.1.1)

variable {f : ℂ → ℂ} {φ : ℝ≥0 → ℝ≥0} {d d' : MarkedD} {g g' : Geometry} {x₀ : ℝ≥0} {X X' : ℝ≥0∞}

theorem target_anti (d : MarkedD) (g : Geometry) {s t : ℝ≥0} (h : s ≤ t) : targetComponent d g t ⊆ targetComponent d g s :=
  P103.target_antitone d g h

theorem birth_char (d : MarkedD) (g : Geometry) (q : ℂ) (T : ℝ≥0) : birthTime d g q = T ↔
    (∀ s < T, q ∈ targetComponent d g s) ∧ ∀ s, T < s → q ∉ targetComponent d g s := by
  constructor
  · intro h
    refine ⟨fun s hs => ?_, fun s hs hq => ?_⟩
    · by_contra hn
      have h1 : birthTime d g q ≤ s := iInf_le (fun s : {s : ℝ≥0 // q ∉ targetComponent d g s} => (s.val : ℝ≥0∞)) ⟨s, hn⟩
      rw [h, ENNReal.coe_le_coe] at h1
      exact absurd h1 (not_le.2 hs)
    · have h1 : (s : ℝ≥0∞) ≤ birthTime d g q := le_iInf fun u => by
        rw [ENNReal.coe_le_coe]
        by_contra hn
        exact u.2 (target_anti d g (not_le.1 hn).le hq)
      rw [h, ENNReal.coe_le_coe] at h1
      exact absurd h1 (not_le.2 hs)
  · rintro ⟨h1, h2⟩
    refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_) (le_iInf fun u => ?_)
    · refine iInf_le_of_le ⟨T + ε, h2 _ (lt_add_of_pos_right _ hε)⟩ ?_
      simp
    · rw [ENNReal.coe_le_coe]
      by_contra hn
      exact u.2 (h1 _ (not_le.1 hn))

namespace Par
variable (P : Par f φ d d' g g' x₀ X X')
include P

theorem lt_iff {s t : ℝ≥0} (hs : x₀ ≤ s) (hs' : (s : ℝ≥0∞) < X) (ht : x₀ ≤ t) (ht' : (t : ℝ≥0∞) < X) : φ s < φ t ↔ s < t := by
  refine ⟨fun h => ?_, fun h => P.mono s t hs h ht'⟩
  by_contra hn
  rcases (not_lt.1 hn).lt_or_eq with h1 | h1
  · exact lt_asymm h (P.mono t s ht h1 hs')
  · rw [h1] at h; exact lt_irrefl _ h

theorem inj {s t : ℝ≥0} (hs : x₀ ≤ s) (hs' : (s : ℝ≥0∞) < X) (ht : x₀ ≤ t) (ht' : (t : ℝ≥0∞) < X) (h : φ s = φ t) : s = t := by
  rcases lt_trichotomy s t with h1 | h1 | h1
  · exact absurd h (P.mono s t hs h1 ht').ne
  · exact h1
  · exact absurd h.symm (P.mono t s ht h1 hs').ne

theorem comp0 : IsComp (complementAt d g x₀) (targetComponent d g x₀) := (P112.target_spec P.marks P.fin.gen.tame x₀).1

theorem sub' (s : ℝ≥0) : targetComponent d' g' s ⊆ IGBlueprint.D := P100.target_sub d' g' P.marks' P.fin'.fair s

theorem maps_in {z : ℂ} (hz : z ∈ IGBlueprint.D) : f z ∈ targetComponent d g x₀ := P.cht.bij.mapsTo hz

theorem injD {z w : ℂ} (hz : z ∈ IGBlueprint.D) (hw : ‖w‖ ≤ 1) (h : f z = f w) : z = w := by
  rcases hw.lt_or_eq with h1 | h1
  · exact P.cht.bij.injOn hz (P100.mem_D.2 h1) h
  · exact absurd (h ▸ P.maps_in hz) (P.cht.off h1)

theorem mem_iff {z : ℂ} (hz : z ∈ IGBlueprint.D) {s : ℝ≥0} (hs : x₀ ≤ s) (hs' : (s : ℝ≥0∞) < X) :
    f z ∈ targetComponent d g s ↔ z ∈ targetComponent d' g' (φ s) := by
  rw [P.dom s hs hs']
  refine ⟨?_, mem_image_of_mem _⟩
  rintro ⟨w, hw, e⟩
  rwa [P.injD hz (P100.mem_D.1 (P.sub' _ hw)).le e.symm]

/-- **Births correspond.** -/
theorem birth {z : ℂ} (hz : z ∈ IGBlueprint.D) {T : ℝ≥0} (hT : x₀ ≤ T) (hT' : (T : ℝ≥0∞) < X) :
    birthTime d g (f z) = T ↔ birthTime d' g' z = (φ T : ℝ≥0) := by
  rw [birth_char, birth_char]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun s' hs' => ?_, fun s' hs' hz' => ?_⟩
    · obtain ⟨s, a, b, rfl⟩ := P.onto s' ((ENNReal.coe_lt_coe.2 hs').trans (P.maps T hT hT'))
      exact (P.mem_iff hz a b).1 (h1 s ((P.lt_iff a b hT hT').1 hs'))
    · obtain ⟨r, hr, hr'⟩ : ∃ r : ℝ≥0, φ T < r ∧ (r : ℝ≥0∞) < X' ∧ r ≤ s' := by
        obtain ⟨r, h3, h4⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 (lt_min (P.maps T hT hT') (ENNReal.coe_lt_coe.2 hs'))
        exact ⟨r, ENNReal.coe_lt_coe.1 h3, h4.trans_le (min_le_left _ _), (ENNReal.coe_lt_coe.1 (h4.trans_le (min_le_right _ _))).le⟩
      obtain ⟨s, a, b, rfl⟩ := P.onto r hr'.1
      exact h2 s ((P.lt_iff hT hT' a b).1 hr) ((P.mem_iff hz a b).2 (target_anti d' g' hr'.2 hz'))
  · rintro ⟨h1, h2⟩
    refine ⟨fun s hs => ?_, fun s hs hz' => ?_⟩
    · rcases le_total x₀ s with h | h
      · have b := (ENNReal.coe_lt_coe.2 hs).trans hT'
        exact (P.mem_iff hz h b).2 (h1 _ (P.mono s T h hs hT'))
      · exact target_anti d g h (P.maps_in hz)
    · obtain ⟨r, h3, h4⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 (lt_min hT' (ENNReal.coe_lt_coe.2 hs))
      have h3 := ENNReal.coe_lt_coe.1 h3
      have a := hT.trans h3.le
      have b := h4.trans_le (min_le_left _ _)
      exact h2 _ (P.mono T r hT h3 b) ((P.mem_iff hz a b).1 (target_anti d g (ENNReal.coe_lt_coe.1 (h4.trans_le (min_le_right _ _))).le hz'))

/-- The unexplored part of the domain. -/
theorem compl {T : ℝ≥0} (hT : x₀ ≤ T) (hT' : (T : ℝ≥0∞) < X) :
    targetComponent d g x₀ ∩ complementAt d g T = f '' complementAt d' g' (φ T) := by
  ext w
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨z, hz, rfl⟩ := P.cht.bij.surjOn h1
    refine ⟨z, ⟨hz, ?_⟩, rfl⟩
    rintro ⟨s', hs', rfl⟩
    obtain ⟨s, a, b, rfl⟩ := P.onto s' ((ENNReal.coe_le_coe.2 hs'.2).trans_lt (P.maps T hT hT'))
    refine h2.2 ⟨s, ⟨zero_le, not_lt.1 fun h => ?_⟩, P.trace s a b⟩
    exact absurd (P.mono T s hT h b) (not_lt.2 hs'.2)
  · rintro ⟨z, hz, rfl⟩
    have hU := P.maps_in hz.1
    refine ⟨hU, P100.target_sub d g P.marks P.fin.fair x₀ hU, ?_⟩
    rintro ⟨s, hs, e⟩
    rcases le_total s x₀ with h | h
    · exact (P112.comp_sub P.comp0 hU).2 ⟨s, ⟨zero_le, h⟩, e⟩
    · have b := (ENNReal.coe_le_coe.2 hs.2).trans_lt hT'
      rw [P.trace s h b] at e
      refine hz.2 ⟨φ s, ⟨zero_le, ?_⟩, (P.injD hz.1 (P100.trace_le P.fin'.fair P.marks' _) e.symm).symm⟩
      rcases hs.2.lt_or_eq with k | k
      · exact (P.mono s T h k hT').le
      · rw [k]

theorem inv_cont : ContinuousOn (inverseChart f) (targetComponent d g x₀) := P112.inv_cont ⟨P.cht.diff, P.cht.bij⟩

/-- **Components correspond.** -/
theorem region {T : ℝ≥0} (hT : x₀ ≤ T) (hT' : (T : ℝ≥0∞) < X) {z : ℂ} (hz : z ∈ IGBlueprint.D) :
    connectedComponentIn (complementAt d g T) (f z) = f '' connectedComponentIn (complementAt d' g' (φ T)) z := by
  have hc := P.compl hT hT'
  by_cases hzc : z ∈ complementAt d' g' (φ T)
  swap
  · rw [connectedComponentIn_eq_empty hzc, image_empty]
    refine connectedComponentIn_eq_empty fun h => hzc ?_
    obtain ⟨w, hw, e⟩ := hc.subset ⟨P.maps_in hz, h⟩
    rwa [P.injD hz (P100.mem_D.1 hw.1).le e.symm]
  have hq : f z ∈ targetComponent d g x₀ ∩ complementAt d g T := hc ▸ mem_image_of_mem _ hzc
  have hF : IsComponentChart (targetComponent d g x₀) f := ⟨P.cht.diff, P.cht.bij⟩
  refine Subset.antisymm ?_ ?_
  · have h1 : connectedComponentIn (complementAt d g T) (f z) ⊆ targetComponent d g x₀ :=
      P104.comp_sub P.comp0 isPreconnected_connectedComponentIn
        ((connectedComponentIn_subset _ _).trans (sdiff_subset_sdiff_right (image_mono (Icc_subset_Icc_right hT))))
        ⟨f z, mem_connectedComponentIn hq.2, hq.1⟩
    have h2 : inverseChart f '' connectedComponentIn (complementAt d g T) (f z) ⊆ connectedComponentIn (complementAt d' g' (φ T)) z := by
      refine (isPreconnected_connectedComponentIn.image _ (P.inv_cont.mono h1)).subset_connectedComponentIn ?_ ?_
      · refine ⟨f z, mem_connectedComponentIn hq.2, ?_⟩
        obtain ⟨a, b⟩ := P112.inv_spec hF hq.1
        exact P.cht.bij.injOn a hz b
      · rintro _ ⟨w, hw, rfl⟩
        obtain ⟨a, b⟩ := P112.inv_spec hF (h1 hw)
        obtain ⟨v, hv, e⟩ := hc.subset ⟨h1 hw, connectedComponentIn_subset _ _ hw⟩
        rwa [P.cht.bij.injOn a hv.1 (b.trans e.symm)]
    intro w hw
    exact ⟨_, h2 (mem_image_of_mem _ hw), (P112.inv_spec hF (h1 hw)).2⟩
  · have hD : connectedComponentIn (complementAt d' g' (φ T)) z ⊆ Metric.closedBall 0 1 := fun w hw =>
      Metric.ball_subset_closedBall (connectedComponentIn_subset _ _ hw).1
    refine (isPreconnected_connectedComponentIn.image _ (P.cht.cont.mono hD)).subset_connectedComponentIn
      (mem_image_of_mem _ (mem_connectedComponentIn hzc)) ?_
    exact (image_mono (connectedComponentIn_subset _ _)).trans (hc ▸ inter_subset_right)

omit P in
/-- The time of a cut in the interval. -/
theorem cut_time {q : ℂ} (h : Cuts d g q) : birthTime d g q = ((birthTime d g q).toNNReal : ℝ≥0∞) := (ENNReal.coe_toNNReal h.2.1.ne).symm

/-- **A cut of `g` in the interval comes from a cut of `g'`.** -/
theorem cut_back {q : ℂ} (h : Cuts d g q) (h0 : x₀ < (birthTime d g q).toNNReal) (h1 : birthTime d g q < X) :
    ∃ z ∈ IGBlueprint.D, f z = q ∧ birthTime d' g' z = (φ (birthTime d g q).toNNReal : ℝ≥0) ∧
      bornRegion d g q = f '' bornRegion d' g' z ∧ Cuts d' g' z := by
  set T := (birthTime d g q).toNNReal with hT
  have e : birthTime d g q = T := cut_time h
  have hT' : (T : ℝ≥0∞) < X := e ▸ h1
  have hq : q ∈ targetComponent d g x₀ := ((birth_char d g q T).1 e).1 x₀ h0
  obtain ⟨z, hz, rfl⟩ := P.cht.bij.surjOn hq
  have hb := (P.birth hz h0.le hT').1 e
  have hr : bornRegion d g (f z) = f '' bornRegion d' g' z := by
    unfold bornRegion
    rw [hb, ENNReal.toNNReal_coe, ← hT]
    exact P.region h0.le hT' hz
  refine ⟨z, hz, rfl, hb, hr, hz, by rw [hb]; exact ENNReal.coe_lt_top, ?_, fun k => h.2.2.2 ?_⟩
  · obtain ⟨w, hw, ew⟩ := hr ▸ h.2.2.1
    rw [← P.injD hz (P100.mem_D.1 (P100.region_sub d' g' z hw)).le ew.symm] at hw
    exact hw
  · rw [hr, k, hb, ENNReal.toNNReal_coe, ← hT, P.dom T h0.le hT']

/-- **A cut of `g'` gives a cut of `g`.** -/
theorem cut_fwd {z : ℂ} (h : Cuts d' g' z) (h1 : birthTime d' g' z < X') :
    ∃ T, x₀ < T ∧ (T : ℝ≥0∞) < X ∧ birthTime d g (f z) = T ∧ φ T = (birthTime d' g' z).toNNReal ∧
      bornRegion d g (f z) = f '' bornRegion d' g' z ∧ Cuts d g (f z) := by
  have hz := h.1
  have e : birthTime d' g' z = ((birthTime d' g' z).toNNReal : ℝ≥0∞) := (ENNReal.coe_toNNReal h.2.1.ne).symm
  obtain ⟨T, hT, hT', eT⟩ := P.onto (birthTime d' g' z).toNNReal (e ▸ h1)
  have hb : birthTime d g (f z) = T := (P.birth hz hT hT').2 (by rw [eT]; exact e)
  have hr : bornRegion d g (f z) = f '' bornRegion d' g' z := by
    unfold bornRegion
    rw [hb, ENNReal.toNNReal_coe, ← eT]
    exact P.region hT hT' hz
  have hne : bornRegion d g (f z) ≠ targetComponent d g T := fun k => h.2.2.2 (by
    rw [hr, P.dom T hT hT'] at k
    rw [← eT]
    have hs : ∀ S ⊆ IGBlueprint.D, inverseChart f '' (f '' S) = S := fun S hS => by
      rw [image_image]
      refine (image_congr fun w hw => ?_).trans (image_id' S)
      obtain ⟨a, b⟩ := P112.inv_spec (U := targetComponent d g x₀) ⟨P.cht.diff, P.cht.bij⟩ (P.maps_in (hS hw))
      exact P.cht.bij.injOn a (hS hw) b
    rw [← hs _ (P100.region_sub d' g' z), k, hs _ (P.sub' _)])
  have hpos : 0 < (birthTime d' g' z).toNNReal := (h.cut P.marks' P.fin'.fair).pos
  refine ⟨T, lt_of_le_of_ne hT fun k => ?_, hT', hb, eT, hr, P100.target_sub d g P.marks P.fin.fair x₀ (P.maps_in hz), by rw [hb]; exact ENNReal.coe_lt_top, ?_, by rw [hb]; exact hne⟩
  · rw [← eT, ← k, P.zero] at hpos; exact lt_irrefl _ hpos
  · rw [hr]; exact mem_image_of_mem _ h.2.2.1

end Par
end CriticalFK.P470
