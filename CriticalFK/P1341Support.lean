import CriticalFK.P1341Paths
import CriticalFK.P1291Assembly
import CriticalFK.P1291Entry
import CriticalFK.P1291Local
import CriticalFK.P1295Defs
import CriticalFK.P1311Estimate
import CriticalFK.P1289Plan
import CriticalFK.P264
import CriticalFK.P1342Joined

/-! P1341: limits of finite chart records. If a limit record passes the strict test of a compatible
query and its actual continuation stays away from the target, the finite Boolean test was
eventually true. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1341
open I01 S03 S08 S48 P656 P659 P559 P1289 P1291

/-- An actual continuation which is not fresh stays away from its target before its lifetime. -/
def Away (c : FiniteChartCode) (b : Fin c.blocks) (i : ℕ) (x : BlockJoint c) : Prop :=
  (x.2.2.2.1 (some b) i).1 = false → ∀ t : ℝ≥0, (t : ℝ≥0∞) < rootDuration (actualTree c b i x) →
    ∃ δ > 0, Held (rootPath (actualTree c b i x)) t δ

theorem away_iff (c : FiniteChartCode) (b : Fin c.blocks) (i : ℕ) (x : BlockJoint c) :
    Away c b i x ↔ ((x.2.2.2.1 (some b) i).1 = false → ∀ q : ℚ,
      ((Real.toNNReal q : ℝ≥0) : ℝ≥0∞) < rootDuration (actualTree c b i x) → ∃ m : ℕ,
        rootPath (actualTree c b i x) ∈
          interior {v : S12.SidePath | Held v (Real.toNNReal q) (1 / (m + 1 : ℝ))}) := by
  refine forall_congr' fun _ => ⟨fun h q hq => ?_, fun h t ht => ?_⟩
  · obtain ⟨t, h1, h2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hq
    obtain ⟨δ, hδ, hh⟩ := h t h2
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hδ
    exact ⟨m, held_interior (ENNReal.coe_lt_coe.1 h1) hm hh⟩
  · obtain ⟨s, h1, h2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 ht
    have h1 : (t : ℝ) < s := NNReal.coe_lt_coe.2 (ENNReal.coe_lt_coe.1 h1)
    obtain ⟨q, h3, h4⟩ := exists_rat_btwn h1
    have hq : (0 : ℝ) ≤ q := t.2.trans h3.le
    have h5 : Real.toNNReal q < s := by rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ hq]; exact h4
    have h6 : t ≤ Real.toNNReal q := by rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hq]; exact h3.le
    obtain ⟨m, hm⟩ := h q ((ENNReal.coe_lt_coe.2 h5).trans h2)
    exact ⟨_, by positivity, fun r hr => interior_subset hm r (hr.trans h6)⟩

theorem measurableSet_away (c : FiniteChartCode) (b : Fin c.blocks) (i : ℕ) :
    MeasurableSet {x | Away c b i x} := by
  have := (P1290.nice_joint c).bo
  simp only [away_iff]
  have h1 : Continuous fun x : BlockJoint c => (x.2.2.2.1 (some b) i).1 := by fun_prop
  refine (h1.measurable (measurableSet_singleton false)).imp ?_
  simp only [ofPred_forall]
  refine MeasurableSet.iInter fun q => ?_
  have k1 : MeasurableSet {x : BlockJoint c |
      ((Real.toNNReal q : ℝ≥0) : ℝ≥0∞) < rootDuration (actualTree c b i x)} :=
    (isOpen_lt continuous_const
      (continuous_rootDuration.comp (continuous_actualTree c b i))).measurableSet
  have k2 : MeasurableSet {x : BlockJoint c | ∃ m : ℕ, rootPath (actualTree c b i x) ∈
      interior {v : S12.SidePath | Held v (Real.toNNReal q) (1 / (m + 1 : ℝ))}} := by
    rw [ofPred_exists]
    exact MeasurableSet.iUnion fun m => (isOpen_interior.preimage
      (continuous_rootPath.comp (continuous_actualTree c b i))).measurableSet
  exact k1.imp k2

variable {Ω : Type} [MeasurableSpace Ω]

/-- Two finite roots with a macroscopic lifetime agree up to t, or are separated before t. -/
theorem finite_alternative (p : PrimaryData Ω) (F : LocalReaders) (c : FiniteChartCode)
    (b : Fin c.blocks) (j i q : ℕ) (z : Ω × MosaicMarks) (hP : 1 < p.scale j)
    (hbit : (p.finite j z.1).2.2.2 = false)
    (hreal : c.Realized (p.finite j z.1) (p.scale j) z.2) (hq : ZeroSlot (diskEntryQuery q).1)
    {t : ℝ≥0} (hmode : ((finiteJointAt p F c j z).2.2.2.1 (some b) i).1 = false)
    (hU : (t : ℝ≥0∞) < rootDuration (actualTree c b i (finiteJointAt p F c j z)))
    (hT : (t : ℝ≥0∞) < rootDuration (payloadTree ((finiteJointAt p F c j z).2.1 b).2 i (q + 1))) :
    PrefixAgree (payloadTree ((finiteJointAt p F c j z).2.1 b).2 i (q + 1))
      (actualTree c b i (finiteJointAt p F c j z)) t ∨
    ∃ (s : F14.Side) (h n : ℕ) (A B : ℕ → SideLengths),
      rootPath (actualTree c b i (finiteJointAt p F c j z)) = P661.sidesPath (p.scale j) A ∧
      rootPath (payloadTree ((finiteJointAt p F c j z).2.1 b).2 i (q + 1)) =
        P661.sidesPath (p.scale j) B ∧
      n + 1 ≤ ⌊(t : ℝ) * F05.peelingTime (p.scale j)⌋₊ ∧ Separated s h n A B := by
  have hτ := P163.clock_pos hP
  obtain ⟨d, hd, hf⟩ := P1295.mode_entry p F c b j i z hmode
  have hI := entry_inherited hbit hreal hd hf
  have hT0 : actualTree c b i (finiteJointAt p F c j z) =
      callerTree (p.finite j z.1).2.1 d (p.scale j) (pairAreaUnit (p.scale j)) := by
    have := P1295.finite_continuation p F c b j i z
    rw [hd] at this
    exact this
  have hpath : rootPath (actualTree c b i (finiteJointAt p F c j z)) =
      P661.sidesPath (p.scale j) (P661.callerSides (p.finite j z.1).2.1 d) := by rw [hT0]; rfl
  have hlen : rootDuration (actualTree c b i (finiteJointAt p F c j z)) =
      ENNReal.ofReal ((callerTrace (p.finite j z.1).2.1 d).length / F05.peelingTime (p.scale j)) := by
    rw [hT0]; rfl
  -- a lifetime after t gives a target and enough steps
  have steps {n : ℕ} (h : (t : ℝ≥0∞) < ENNReal.ofReal (n / F05.peelingTime (p.scale j))) :
      ⌊(t : ℝ) * F05.peelingTime (p.scale j)⌋₊ ≤ n ∧ 0 < n := by
    have h0 : (0 : ℝ) ≤ n / F05.peelingTime (p.scale j) := by positivity
    rw [← ENNReal.ofReal_coe_nnreal] at h
    have h := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg t.2).1 h
    have h' := (lt_div_iff₀ hτ).1 h
    refine ⟨Nat.floor_le_of_le h'.le, ?_⟩
    have : (0 : ℝ) < n := lt_of_le_of_lt (mul_nonneg t.2 hτ.le) h'
    exact_mod_cast this
  have target {k : ℕ} {y : FiniteSample k} {e : FanCaller (ST1.representative y.1.1)}
      (h : 0 < (callerTrace y e).length) : ∃ t, e.target y = some t := by
    cases he : e.target y with
    | none => simp [callerTrace, he] at h
    | some t => exact ⟨t, rfl⟩
  rw [hlen] at hU
  obtain ⟨hN, hN0⟩ := steps hU
  obtain ⟨a, ha⟩ := target hN0
  have hc : Ready (p.finite j z.1).2.1 d a := ⟨hI.good.1, hI.good.2, hI.source, ha⟩
  obtain ⟨J, hJ, -⟩ := P1342.joined_exists _
    (show 0 < d.disk.filling.1 from lt_of_le_of_lt (Nat.zero_le _) hc.index_lt) d.disk.filling.2
  have hQ := inherited_payload hI (F j c b) hJ q
  have hQ' : payloadTree ((finiteJointAt p F c j z).2.1 b).2 i (q + 1) [] = _ := hQ
  set u := localizedDiskSeeds (p.finite j z.1).2.1 d.disk J with hu
  set e := diskQueryCaller J u (diskEntryQuery q) with he
  have hpath' : rootPath (payloadTree ((finiteJointAt p F c j z).2.1 b).2 i (q + 1)) =
      P661.sidesPath (p.scale j) (P661.callerSides (J.sample, u) e) := by
    unfold rootPath; rw [hQ']; rfl
  have hlen' : rootDuration (payloadTree ((finiteJointAt p F c j z).2.1 b).2 i (q + 1)) =
      ENNReal.ofReal ((callerTrace (J.sample, u) e).length / F05.peelingTime (p.scale j)) := by
    unfold rootDuration; rw [hQ']; rfl
  rw [hlen'] at hT
  obtain ⟨hM, hM0⟩ := steps hT
  obtain ⟨a', ha'⟩ := target hM0
  have hs : e.sourceIndex = 0 := hq _
  have hpos : 0 < d.disk.filling.1 := lt_of_le_of_lt (Nat.zero_le _) hc.index_lt
  have hv : CallerValid (x := (J.sample, u)) e :=
    ⟨P1118.joined_injective J, fun t ht => (List.mem_filter.1 ht).1, .inl (by rw [hs]; exact hpos)⟩
  have hd' : Ready (J.sample, u) e a' :=
    ⟨hv, cap_located (D := ⟨_, _⟩) (P1118.joined_exact hJ), hs, ha'⟩
  obtain ⟨S, hS⟩ := capped_across (p.finite j z.1).2.1 hI.good.2 hI.good.1.1 hJ
  rcases callers_alternative S hc hd' hS hN hM with h | ⟨s, h, n, h1, h2⟩
  · left
    intro r hr
    rw [hpath, hpath']
    exact together_increment hP h (Nat.floor_le_floor
      (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.2 hr) hτ.le))
  · exact .inr ⟨s, h, n, _, _, hpath, hpath', h1, h2⟩

/-- The records of a stage which are used: of a realized chart with the right bit, or empty. -/
def Used (p : PrimaryData Ω) (F : LocalReaders) (c : FiniteChartCode) (j : ℕ)
    (y : BlockJoint c) : Prop :=
  y = emptyJoint c ∨ ∃ z : Ω × MosaicMarks, y = finiteJointAt p F c j z ∧
    (p.finite j z.1).2.2.2 = false ∧ c.Realized (p.finite j z.1) (p.scale j) z.2

theorem clock_tendsto {P : ℕ → ℝ} (h : Tendsto P atTop atTop) :
    Tendsto (fun n => F05.peelingTime (P n)) atTop atTop := P33.tendsto_peelingTime.comp h

/-- **The deterministic statement.** -/
theorem limit_agrees {p : PrimaryData Ω} (F : LocalReaders) (hp : Tendsto p.scale atTop atTop)
    {c : FiniteChartCode} {b : Fin c.blocks} {n : ℕ} {J : ℕ → ℕ} (hJ : Tendsto J atTop atTop)
    {y : ℕ → BlockJoint c} {x : BlockJoint c} (hy : ∀ k, Used p F c (J k) (y k))
    (hlim : Tendsto y atTop (𝓝 x)) (hs : jointStrict c b n x) (hc : activeCompatible c b n x)
    (haway : Away c b (prefixTest n).1 x) (hbad : ∀ᶠ k in atTop, jointPrefix c b n (y k) = false) :
    False := by
  obtain ⟨q, hq, hzero, hmode⟩ := hc
  obtain ⟨s, hts, hagree, hdT, hdU⟩ := hs
  unfold jointPrefix at hbad
  simp only [hq] at hagree hdT hbad
  set i := (prefixTest n).1
  set t := (prefixTest n).time
  have hcT : Continuous fun x : BlockJoint c => payloadTree (x.2.1 b).2 i (q + 1) := by
    unfold payloadTree; fun_prop
  have hcm : Continuous fun x : BlockJoint c => (x.2.2.2.1 (some b) i).1 := by fun_prop
  have e1 : ∀ᶠ k in atTop, ((y k).2.2.2.1 (some b) i).1 = false :=
    ((hcm.tendsto x).comp hlim).eventually ((isOpen_discrete {v : Bool | v = false}).mem_nhds hmode)
  have hts' : (t : ℝ≥0∞) < s := ENNReal.coe_lt_coe.2 hts
  have e2 : ∀ᶠ k in atTop, (t : ℝ≥0∞) < rootDuration (actualTree c b i (y k)) :=
    (((continuous_rootDuration.comp (continuous_actualTree c b i)).tendsto x).comp hlim).eventually
      (lt_mem_nhds (hts'.trans hdU))
  have e3 : ∀ᶠ k in atTop, (t : ℝ≥0∞) < rootDuration (payloadTree ((y k).2.1 b).2 i (q + 1)) :=
    (((continuous_rootDuration.comp hcT).tendsto x).comp hlim).eventually
      (lt_mem_nhds (hts'.trans hdT))
  have e4 : ∀ᶠ k in atTop, 1 < p.scale (J k) := (hp.comp hJ).eventually_gt_atTop 1
  let Bad : F14.Side → ℕ → Prop := fun s k => 1 < p.scale (J k) ∧
    ∃ (h n : ℕ) (A B : ℕ → SideLengths),
      rootPath (actualTree c b i (y k)) = P661.sidesPath (p.scale (J k)) A ∧
      rootPath (payloadTree ((y k).2.1 b).2 i (q + 1)) = P661.sidesPath (p.scale (J k)) B ∧
      n + 1 ≤ ⌊(t : ℝ) * F05.peelingTime (p.scale (J k))⌋₊ ∧ Separated s h n A B
  have hall : ∀ᶠ k in atTop, ∃ s, Bad s k := by
    filter_upwards [e1, e2, e3, e4, hbad] with k h1 h2 h3 h4 h5
    rcases hy k with h | ⟨z, hz, hb, hr⟩
    · rw [h] at h1; exact absurd h1 (by simp [emptyJoint, freshMode])
    · dsimp only [Bad]
      rw [hz] at h1 h2 h3 h5 ⊢
      rcases finite_alternative p F c b (J k) i q z h4 hb hr hzero h1 h2 h3 with h | ⟨s, h, m, A, B, h6⟩
      · exact absurd h (of_decide_eq_false h5)
      · exact ⟨s, h4, h, m, A, B, h6⟩
  obtain ⟨s', hfr⟩ : ∃ s', ∃ᶠ k in atTop, Bad s' k := by
    by_contra h
    simp only [not_exists, not_frequently] at h
    obtain ⟨k, ⟨s, hk⟩, h1, h2⟩ := (hall.and ((h .left).and (h .right))).exists
    cases s
    · exact h1 hk
    · exact h2 hk
  obtain ⟨φ, hφ, hφB⟩ := extraction_of_frequently_atTop hfr
  choose hP h m A B hA hB hm hsep using hφB
  have hlim' := hlim.comp hφ.tendsto_atTop
  have hscale : Tendsto (fun k => p.scale (J (φ k))) atTop atTop :=
    hp.comp (hJ.comp hφ.tendsto_atTop)
  have hw : Tendsto (fun k => P661.sidesPath (p.scale (J (φ k))) (A k)) atTop
      (𝓝 (rootPath (actualTree c b i x))) :=
    (((continuous_rootPath.comp (continuous_actualTree c b i)).tendsto x).comp hlim').congr hA
  have hv : Tendsto (fun k => P661.sidesPath (p.scale (J (φ k))) (B k)) atTop
      (𝓝 (rootPath (payloadTree (x.2.1 b).2 i (q + 1)))) :=
    (((continuous_rootPath.comp hcT).tendsto x).comp hlim').congr hB
  obtain ⟨δ, hδ, hheld⟩ := haway hmode s hdU
  exact no_separation hP (clock_tendsto hscale) hw hv hts hδ hheld
    (fun r hr => hagree r (hr.trans hts.le)) hm hsep

end CriticalFK.P1341
