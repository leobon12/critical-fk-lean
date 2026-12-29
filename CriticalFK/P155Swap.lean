import CriticalFK.P155Local
import CriticalFK.P155Same

/-! P155, part 11: the field of the parent disk is changed inside a compact set `K`. If every cut region contains `K` or is
disjoint from `K`, then the cuts, their charts, boundary lengths and the clock do not change. Everything here is deterministic. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open scoped NNReal ENNReal Real
namespace CriticalFK.P155
open CriticalFK.S04 CriticalFK.S05 CriticalFK.P100

/-- Same boundary measure, same field off `K`. -/
structure SwapS (K : Set ℂ) (ds ds' : DiskState) : Prop where
  bdy : ds'.2.2 = ds.2.2
  off : Off K (unitField 2 ds) (unitField 2 ds')

/-- The disk of a cut, read from the other field. -/
def re (ds' : DiskState) (c : PinchDisk S05.D) : PinchDisk S05.D := { c with disk := (pulledDisk 2 ds' c.chart, c.disk.2) }

variable {K : Set ℂ} {ds ds' : DiskState} {x y : ℂ} {g : Geometry} {q p : ℂ} {n : ℕ}

theorem chart_cases (U : Set ℂ) : IsComponentChart U (componentChart U) ∨ componentChart U = fun _ => 0 := by
  unfold componentChart
  split_ifs with h
  · obtain ⟨h1, -⟩ := h.choose_spec
    have e : EqOn (radialExtension h.choose) h.choose IGBlueprint.D := fun z hz => P103.radial_inside hz
    exact Or.inl ⟨h1.1.congr e, h1.2.congr e.symm⟩
  · exact Or.inr rfl

theorem img_strip {U : Set ℂ} {f : ℂ → ℂ} (h : IsComponentChart U f) : (f ∘ compactify) '' points quantumStrip = U := by
  have h1 : compactify '' points quantumStrip = IGBlueprint.D := by
    rw [P104.ball_eq, ← P104.ptsD]
    exact Subset.antisymm (image_subset_iff.2 P104.conf_comp.maps) fun z hz => ⟨_, P104.conf_strip.maps hz, P104.comp_log hz⟩
  rw [image_comp, h1, h.2.image_eq]

/-- The boundary measure of a component does not change. -/
theorem pulled_bdy (hK : IsCompact K) (S : SwapS K ds ds') {U : Set ℂ} (hU : U ⊆ IGBlueprint.D) (h : Disjoint K U ∨ K ⊆ U) :
    (pulledDisk 2 ds' (componentChart U)).2.2 = (pulledDisk 2 ds (componentChart U)).2.2 := by
  have key : stripLength 2 (chg 2 quantumStrip (componentChart U ∘ compactify) (unitField 2 ds')) =
      stripLength 2 (chg 2 quantumStrip (componentChart U ∘ compactify) (unitField 2 ds)) := by
    rcases chart_cases U with hf | hf
    · have hc : Conf (componentChart U ∘ compactify) quantumStrip dWin := (P104.comp_conf hf hU).comp P104.conf_comp
      have h1 := (Off.chg 2 hc S.off.symm)
      rcases h with h | h
      · congr 1
        refine off_empty (h1.mono fun z hz hz' => ?_)
        exact Set.disjoint_left.1 h hz' ((img_strip hf).subset (mem_image_of_mem _ hz))
      · exact length_eq' (compact_pre hc hK (by rw [img_strip hf]; exact h)) inter_subset_right (h1.mono fun z hz hz' => ⟨hz', hz⟩)
    · congr 1
      exact pull_const ⟨_, P104.conf_strip.maps (show (0 : ℂ) ∈ points dWin by rw [P104.ptsD]; exact Metric.mem_ball_self one_pos)⟩ (c := 0) (fun z _ => by simp [hf]) _ _ _
  show finiteVersion ((stripLength 2 _).map compactify) = finiteVersion ((stripLength 2 _).map compactify)
  rw [key]

/-- The swap of the disk of a component which contains `K`. -/
theorem SwapS.child (hK : IsCompact K) (S : SwapS K ds ds') {U : Set ℂ} (hU : U ⊆ IGBlueprint.D) (hKU : K ⊆ U)
    (hf : IsComponentChart U (componentChart U)) :
    SwapS (componentChart U ⁻¹' K ∩ IGBlueprint.D) (pulledDisk 2 ds (componentChart U)) (pulledDisk 2 ds' (componentChart U)) ∧
      IsCompact (componentChart U ⁻¹' K ∩ IGBlueprint.D) := by
  have hc := P104.comp_conf hf hU
  refine ⟨⟨pulled_bdy hK S hU (Or.inr hKU), ?_⟩, ?_⟩
  · rw [P104.unit_pulled 2 ds hc, P104.unit_pulled 2 ds' hc]
    refine (Off.chg 2 hc S.off).mono fun z hz hz' => ⟨hz', ?_⟩
    rwa [P104.ball_eq, ← P104.ptsD]
  · rw [P104.ball_eq, ← P104.ptsD]
    refine compact_pre hc hK ?_
    rw [P104.ptsD, ← P104.ball_eq, hf.2.image_eq]; exact hKU

/-- Two cut regions agree or are disjoint. -/
theorem cuts_sep {d : MarkedD} (h : Cuts d g q) (h' : Cuts d g p) :
    bornRegion d g q = bornRegion d g p ∨ Disjoint (bornRegion d g q) (bornRegion d g p) := by
  wlog hle : birthTime d g q ≤ birthTime d g p generalizing q p with H
  · exact (H h' h (le_of_not_ge hle)).imp Eq.symm fun h => h.symm
  by_cases hd : Disjoint (bornRegion d g q) (bornRegion d g p)
  · exact Or.inr hd
  left
  obtain ⟨z, hz, hz'⟩ := Set.not_disjoint_iff.1 hd
  have hn := ENNReal.toNNReal_mono h'.2.1.ne hle
  have hsub : bornRegion d g p ⊆ bornRegion d g q := by
    refine P104.comp_sub h.comp isPreconnected_connectedComponentIn ?_ ⟨z, hz', hz⟩
    exact (connectedComponentIn_subset _ _).trans (sdiff_subset_sdiff_right (image_mono (Icc_subset_Icc_right hn)))
  have hp : p ∉ targetComponent d g (birthTime d g q).toNNReal := fun hT => by
    rcases P103.target_cases d g (birthTime d g q).toNNReal with h1 | h1
    · exact h.2.2.2 (P112.comp_eq h.comp h1.1 (hsub h'.2.2.1) hT)
    · rw [h1] at hT; exact hT
  have h2 : birthTime d g p ≤ birthTime d g q := by
    refine (iInf_le (fun s : {s : ℝ≥0 // p ∉ targetComponent d g s} => (s.val : ℝ≥0∞)) ⟨_, hp⟩).trans ?_
    exact ENNReal.coe_toNNReal_le_self
  have e := le_antisymm hle h2
  have h3 := h'.comp
  rw [← e] at h3
  exact P112.comp_eq h.comp h3 hz hz'

/-- What a set does to a cut region: it is inside or outside. -/
def Fits (K : Set ℂ) (d : MarkedD) (g : Geometry) (q : ℂ) : Prop := Disjoint K (bornRegion d g q) ∨ K ⊆ bornRegion d g q

theorem recd_swap (hK : IsCompact K) (S : SwapS K ds ds') (h : Fits K ((ds, x), y) g q) :
    recd 2 ((ds', x), y) g q = re ds' (recd 2 ((ds, x), y) g q) := by
  have e := pulled_bdy hK S (region_sub ((ds, x), y) g q) h
  unfold recd re
  rw [s_birth ds ds', s_region ds ds', s_trace ds ds', s_side ds ds']
  dsimp only
  rw [e]

/-- **One cut under the swap.** -/
theorem raw_swap (hK : IsCompact K) (S : SwapS K ds ds') (h : Cuts ((ds, x), y) g (rationalPoint n) → Fits K ((ds, x), y) g (rationalPoint n)) :
    rawCut 2 ((ds', x), y) g n = (rawCut 2 ((ds, x), y) g n).map (re ds') := by
  have k : ∀ c, rawCut 2 ((ds', x), y) g n = some c ↔ Cuts ((ds, x), y) g (rationalPoint n) ∧
      n = firstProbe (bornRegion ((ds, x), y) g (rationalPoint n)) ∧ c = recd 2 ((ds', x), y) g (rationalPoint n) := fun c => by
    rw [raw_iff, s_cuts ds ds', s_region ds ds']
  cases hc : rawCut 2 ((ds, x), y) g n with
  | none =>
    cases hc' : rawCut 2 ((ds', x), y) g n with
    | none => rfl
    | some c =>
      obtain ⟨h1, h2, -⟩ := (k c).1 hc'
      have := (raw_iff (γ := 2) (d := ((ds, x), y))).2 ⟨h1, h2, rfl⟩
      rw [hc] at this; exact absurd this (by simp)
  | some c =>
    obtain ⟨h1, h2, rfl⟩ := raw_iff.1 hc
    exact (k _).2 ⟨h1, h2, (recd_swap hK S (h h1)).symm⟩

theorem raw_time {γ : ℝ} {d : MarkedD} {c : PinchDisk S05.D} (h : rawCut γ d g n = some c) :
    Cuts d g (rationalPoint n) ∧ c = recd γ d g (rationalPoint n) := ⟨(raw_iff.1 h).1, (raw_iff.1 h).2.2⟩

/-- **The clock under the swap**, if the cuts up to the time `s` fit. -/
theorem clock_swap (hK : IsCompact K) (S : SwapS K ds ds') {s : ℝ≥0}
    (h : ∀ n, Cuts ((ds, x), y) g (rationalPoint n) → (birthTime ((ds, x), y) g (rationalPoint n)).toNNReal ≤ s →
      Fits K ((ds, x), y) g (rationalPoint n)) :
    quantumClock 2 ((ds', x), y) g s = quantumClock 2 ((ds, x), y) g s := by
  have e : ∀ ε, positiveCount (rawCut 2 ((ds', x), y) g) 0 s ε = positiveCount (rawCut 2 ((ds, x), y) g) 0 s ε := fun ε => by
    unfold positiveCount
    congr 2
    ext n
    by_cases hn : (birthTime ((ds, x), y) g (rationalPoint n)).toNNReal ≤ s
    · have h1 := raw_swap (n := n) hK S fun hc => h n hc hn
      simp only [mem_ofPred_eq, h1]
      constructor
      · rintro ⟨c, hc, h2, h3⟩
        obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.1 hc
        exact ⟨b, hb, h2, h3⟩
      · rintro ⟨b, hb, h2, h3⟩
        exact ⟨re ds' b, by rw [hb]; rfl, h2, h3⟩
    · constructor
      · rintro ⟨c, hc, -, h3⟩
        obtain ⟨-, rfl⟩ := raw_time hc
        have h4 : (birthTime ((ds', x), y) g (rationalPoint n)).toNNReal ≤ s := h3.1.2
        rw [s_birth ds ds'] at h4
        exact absurd h4 hn
      · rintro ⟨c, hc, -, h3⟩
        obtain ⟨-, rfl⟩ := raw_time hc
        exact absurd h3.1.2 hn
  unfold quantumClock recoveredClock
  simp only [e]

theorem prime_swap {c : PinchDisk S05.D} : incomingPrime ((ds', x), y) g (re ds' c) = incomingPrime ((ds, x), y) g c := by
  have h2 : incomingTimes ((ds, x), y) g (re ds' c) = incomingTimes ((ds, x), y) g c := by unfold incomingTimes re; rfl
  unfold incomingPrime
  rw [s_trace ds ds', s_times ds ds', h2]
  unfold re; rfl

theorem child_swap {c : PinchDisk S05.D} (hb : (pulledDisk 2 ds' c.chart).2.2 = c.disk.1.2.2)
    (hq : quantumClock 2 ((ds', x), y) g c.time = quantumClock 2 ((ds, x), y) g c.time) :
    pinchChild 2 ((ds', x), y) g (re ds' c) = re ds' (pinchChild 2 ((ds, x), y) g c) := by
  unfold pinchChild
  rw [prime_swap (ds := ds)]
  generalize incomingPrime ((ds, x), y) g c = p
  unfold re
  dsimp only
  rw [hq, hb]

theorem off_eq (d : MarkedD) (n : ℕ) : (pinchRun 2 d g).offspring n = (rawCut 2 d g n).map (pinchChild 2 d g) := rfl

/-- The geometry of a run, from the trace and the clock. -/
def geoOf (g : Geometry) (T : ℝ≥0 → ℂ) (q : ℝ≥0 → ℝ) (C : ℝ≥0 → ℝ≥0) : Geometry :=
  { g with full := T, trunk := fun t => T (C t), clock := fun s => (q s).toNNReal, complete := C }

theorem geo_eq (d : MarkedD) : (pinchRun 2 d g).geometry = geoOf g (parentTrace d g) (quantumClock 2 d g) (completeAt 2 d g) := rfl

theorem child_at (hK : IsCompact K) (S : SwapS K ds ds') {p : ℂ} (hf : Fits K ((ds, x), y) g p)
    (hq : ∀ s, quantumClock 2 ((ds', x), y) g s = quantumClock 2 ((ds, x), y) g s) :
    pinchChild 2 ((ds', x), y) g (re ds' (recd 2 ((ds, x), y) g p)) = re ds' (pinchChild 2 ((ds, x), y) g (recd 2 ((ds, x), y) g p)) := by
  have e1 : (recd 2 ((ds, x), y) g p).chart = componentChart (bornRegion ((ds, x), y) g p) := rfl
  have e2 : (recd 2 ((ds, x), y) g p).disk.1 = pulledDisk 2 ds (componentChart (bornRegion ((ds, x), y) g p)) := rfl
  refine child_swap ?_ (hq _)
  rw [e1, e2]
  exact pulled_bdy hK S (region_sub _ _ _) hf

/-- **The whole run under the swap**, when `K` lies in one cut region. -/
theorem run_swap (hK : IsCompact K) (S : SwapS K ds ds') (hc : Cuts ((ds, x), y) g q) (hKq : K ⊆ bornRegion ((ds, x), y) g q) :
    (∀ s, quantumClock 2 ((ds', x), y) g s = quantumClock 2 ((ds, x), y) g s) ∧
    (∀ n, (pinchRun 2 ((ds', x), y) g).offspring n = ((pinchRun 2 ((ds, x), y) g).offspring n).map (re ds')) ∧
    (pinchRun 2 ((ds', x), y) g).geometry = (pinchRun 2 ((ds, x), y) g).geometry := by
  have hfit : ∀ n, Cuts ((ds, x), y) g (rationalPoint n) → Fits K ((ds, x), y) g (rationalPoint n) := fun n hn =>
    (cuts_sep hc hn).elim (fun h => Or.inr (hKq.trans h.subset)) fun h => Or.inl (h.mono_left hKq)
  have hq : ∀ s, quantumClock 2 ((ds', x), y) g s = quantumClock 2 ((ds, x), y) g s := fun s => clock_swap hK S fun n hn _ => hfit n hn
  have hco : completeAt 2 ((ds', x), y) g = completeAt 2 ((ds, x), y) g := by
    funext t; unfold completeAt; simp only [hq]
  refine ⟨hq, fun n => ?_, ?_⟩
  · rw [off_eq, off_eq, raw_swap hK S (hfit n)]
    cases h : rawCut 2 ((ds, x), y) g n with
    | none => simp only [Option.map_none]
    | some c =>
      obtain ⟨h1, h2⟩ := raw_time h
      simp only [Option.map_some]
      rw [h2, child_at hK S (hfit n h1) hq]
  · rw [geo_eq, geo_eq, s_trace ds ds', hco, show quantumClock 2 ((ds', x), y) g = quantumClock 2 ((ds, x), y) g from funext hq]

end CriticalFK.P155
