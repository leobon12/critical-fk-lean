import CriticalFK.P149ChildSeparation
import CriticalFK.P112Parent

/-! The inverse quantum clock skips the interior of every component which
has already been cut off. The proof uses actual birth times: no new birth
root lies in a cut interior, so the clock is locally constant whenever the
full trace enters one. Its surviving generalized inverse cannot land there. -/

noncomputable section
open Set Filter Topology Metric IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P149
open S05 S07

theorem rawCut_capacity_time {γ : ℝ} {d : MarkedD} {g : Geometry}
    {n : ℕ} {c : PinchDisk S05.D} (hc : rawCut γ d g n = some c) :
    c.time = (birthTime d g (rationalPoint n)).toNNReal := by
  unfold rawCut at hc
  dsimp only at hc
  split_ifs at hc
  all_goals rw [← Option.some.inj hc]

theorem rawCut_birth_root_off {γ : ℝ} {d : MarkedD} {g : Geometry}
    (hd : P112.Marks d) (hg : P103.Tame g) (h0 : g.full 0 = 0)
    {n m : ℕ} {c e : PinchDisk S05.D}
    (hc : rawCut γ d g n = some c) (he : rawCut γ d g m = some e) :
    parentTrace d g e.time ∉ bornRegion d g (rationalPoint n) := by
  obtain ⟨_, hn, _, hnT, _⟩ := rawCut_component_data hc
  obtain ⟨_, hm, _, hmT, _⟩ := rawCut_component_data he
  have hU := bornRegion_component hn
  have hcont := P103.parentTrace_continuous d hg
  have hopen := P112.comp_open (isCompact_Icc.image hcont).isClosed hU
  by_cases hle : e.time ≤ (birthTime d g (rationalPoint n)).toNNReal
  · intro hz
    exact (P112.comp_sub hU hz).2 ⟨e.time, ⟨zero_le, hle⟩, rfl⟩
  · have hcut := P112.birth_cut hd hg h0
      (P112.comp_sub (bornRegion_component hm) hm).1 hm hmT
    have hroot : parentTrace d g e.time ∈ closure (targetComponent d g e.time) := by
      rw [rawCut_capacity_time he]
      exact hcut.end_mem
    have hdis : Disjoint (bornRegion d g (rationalPoint n))
        (closure (targetComponent d g e.time)) :=
      ((bornRegion_off_target hn hnT).mono_right
        (P103.target_antitone d g (le_of_not_ge hle))).closure_right hopen
    exact fun hz => disjoint_left.mp hdis hz hroot

theorem quantumClock_eq_of_cutoffs {γ : ℝ} {d : MarkedD} {g : Geometry} {s t : ℝ≥0}
    (h : ∀ n c, rawCut γ d g n = some c → (c.time ≤ s ↔ c.time ≤ t)) :
    quantumClock γ d g s = quantumClock γ d g t := by
  have he (ε : ℝ) : S05.positiveCount (rawCut γ d g) 0 s ε =
      S05.positiveCount (rawCut γ d g) 0 t ε := by
    unfold S05.positiveCount
    congr 2
    ext n
    constructor
    · rintro ⟨c, hc, hp, ⟨hlo, hs⟩, hper⟩
      exact ⟨c, hc, hp, ⟨hlo, (h n c hc).mp hs⟩, hper⟩
    · rintro ⟨c, hc, hp, ⟨hlo, ht⟩, hper⟩
      exact ⟨c, hc, hp, ⟨hlo, (h n c hc).mpr ht⟩, hper⟩
  unfold quantumClock recoveredClock
  congr 1
  funext k
  rw [he]

/-- A nonempty strict-superlevel inverse cannot lie at a positive point
where its clock is locally constant. No monotonicity assumption is needed. -/
theorem inverse_not_locallyConstant {f : ℝ≥0 → ℝ} {t : ℝ}
    (hne : {s | t < f s}.Nonempty) (hs : 0 < sInf {s | t < f s}) :
    ¬ (∀ᶠ u in 𝓝 (sInf {s | t < f s}), f u = f (sInf {s | t < f s})) := by
  intro hloc
  set s := sInf {s | t < f s}
  obtain ⟨a, b, ⟨has, hsb⟩, hab⟩ :=
    (mem_nhds_iff_exists_Ioo_subset' ⟨0, hs⟩ (exists_gt s)).mp hloc
  have hmem : s ∈ closure {u | t < f u} := csInf_mem_closure hne (OrderBot.bddBelow _)
  obtain ⟨u, hu, hfu⟩ := mem_closure_iff_nhds.mp hmem
    (Ioo a b) (Ioo_mem_nhds has hsb)
  have hfs : t < f s := (hab hu) ▸ hfu
  obtain ⟨v, hav, hvs⟩ := exists_between has
  have hv : t < f v := by rw [hab ⟨hav, hvs.trans hsb⟩]; exact hfs
  exact hvs.not_ge (csInf_le (OrderBot.bddBelow _) hv)

theorem clock_locallyConstant_in_child {γ : ℝ} {d : MarkedD} {g : Geometry}
    (hd : P112.Marks d) (hg : P103.Tame g) (h0 : g.full 0 = 0)
    {n : ℕ} {c : PinchDisk S05.D} (hc : rawCut γ d g n = some c)
    {s : ℝ≥0} (hs : parentTrace d g s ∈ bornRegion d g (rationalPoint n)) :
    ∀ᶠ u in 𝓝 s, quantumClock γ d g u = quantumClock γ d g s := by
  obtain ⟨_, hn, _, _, _⟩ := rawCut_component_data hc
  have hU := bornRegion_component hn
  have hcont := P103.parentTrace_continuous d hg
  have hopen := P112.comp_open (isCompact_Icc.image hcont).isClosed hU
  have hspos : 0 < s := by
    by_contra hnpos
    have he : s = 0 := le_antisymm (not_lt.mp hnpos) zero_le
    subst s
    exact (P112.comp_sub hU hs).2 ⟨0, ⟨le_rfl, zero_le⟩, rfl⟩
  obtain ⟨a, b, ⟨has, hsb⟩, hab⟩ :=
    (mem_nhds_iff_exists_Ioo_subset' ⟨0, hspos⟩ (exists_gt s)).mp
      (hcont.continuousAt.preimage_mem_nhds (hopen.mem_nhds hs))
  filter_upwards [Ioo_mem_nhds has hsb] with u hu
  apply quantumClock_eq_of_cutoffs
  intro m e he
  have hoff := rawCut_birth_root_off hd hg h0 hc he
  constructor
  · intro hle
    by_contra hnle
    exact hoff (hab ⟨has.trans (lt_of_not_ge hnle), hle.trans_lt hu.2⟩)
  · intro hle
    by_contra hnle
    exact hoff (hab ⟨hu.1.trans (lt_of_not_ge hnle), hle.trans_lt hsb⟩)

theorem completeAt_avoids_child {γ : ℝ} {d : MarkedD} {g : Geometry}
    (hd : P112.Marks d) (hg : P103.Tame g) (h0 : g.full 0 = 0)
    {n : ℕ} {c : PinchDisk S05.D} (hc : rawCut γ d g n = some c)
    {t : ℝ≥0} (ht : (t : ℝ≥0∞) < duration γ d g) :
    parentTrace d g (completeAt γ d g t) ∉ bornRegion d g (rationalPoint n) := by
  intro hin
  obtain ⟨s, hs⟩ := lt_iSup_iff.mp ht
  have hs' : (t : ℝ) < quantumClock γ d g s := by
    rw [ENNReal.ofReal, ENNReal.coe_lt_coe] at hs
    exact Real.lt_toNNReal_iff_coe_lt.mp hs
  have hpos : 0 < completeAt γ d g t := by
    by_contra h
    have he : completeAt γ d g t = 0 := le_antisymm (not_lt.mp h) zero_le
    rw [he] at hin
    obtain ⟨_, hn, _, _, _⟩ := rawCut_component_data hc
    exact (P112.comp_sub (bornRegion_component hn) hin).2 ⟨0, ⟨le_rfl, zero_le⟩, rfl⟩
  exact inverse_not_locallyConstant ⟨s, hs'⟩ hpos
    (clock_locallyConstant_in_child hd hg h0 hc hin)

/-- Every surviving raw trunk point avoids every child interior. -/
theorem trunk_avoids_child {γ : ℝ} {p : CutSample}
    (hd : P112.Marks p.1) (hg : P103.Tame p.2) (h0 : p.2.full 0 = 0)
    {n : ℕ} {c : PinchDisk S05.D}
    (hc : (cutReadout γ p).exploration.offspring n = some c)
    (hC : Noncollapsed c.chart) {t : ℝ≥0}
    (ht : (t : ℝ≥0∞) < (cutReadout γ p).exploration.lifetime) :
    (cutReadout γ p).exploration.geometry.trunk t ∉ c.chart '' IGBlueprint.D := by
  change (rawCut γ p.1 p.2 n).map (pinchChild γ p.1 p.2) = some c at hc
  obtain ⟨c', hc', rfl⟩ := Option.map_eq_some_iff.mp hc
  change Noncollapsed c'.chart at hC
  change parentTrace p.1 p.2 (completeAt γ p.1 p.2 t) ∉ c'.chart '' IGBlueprint.D
  have he := (rawCut_component_data hc').2.2.2.2
  rw [he] at hC ⊢
  rw [(componentChart_genuine hC).2.image_eq]
  exact completeAt_avoids_child hd hg h0 hc' ht

end CriticalFK.P149
