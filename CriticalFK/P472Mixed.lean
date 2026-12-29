import CriticalFK.P472Region
import CriticalFK.P231Tests

/-! P472, part 16: **states and cut disks are good surfaces for random splits.** For one split this is the marked law; the bad sets are read in
charts which depend on the curve alone, so they are null for the mixture too. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped ENNReal NNReal
namespace CriticalFK.P472
open CriticalFK.S05 S44 S07
open P114 (Same kf)
open P112 (Marks)
open MoT (chg)
open P106 (Gen Vd ct Wr)
open QuantumZipper (fwdMapInv)

/-- The surfaces of one sample. -/
structure Fit0 (d : S05.MarkedD) (g : Geometry) : Prop where
  parent : DFull d.1.1
  zero : kf 2 (stateAt 2 d g 0) ∈ GS
  state : ∀ n x, rawCut 2 d g n = some x → kf 2 (stateAt 2 d g x.time) ∈ GS
  child : ∀ n x, rawCut 2 d g n = some x → kc x ∈ GS

/-- The bad set: a countable union, each part read in one chart. -/
def badS : Option ℕ → Set S07.CutSample
  | none => {p | p.2 ∈ (univ : Set Geometry) ∧ chg 2 hWin (fwdMapInv (Wr p.2) ((0 : ℝ≥0) : ℝ)) (Kf p.1) ∉ GS}
  | some k => {p | p.2 ∈ {g | Vd k g} ∧ chg 2 hWin (fwdMapInv (Wr p.2) (ct (rationalPoint k) p.2 : ℝ)) (Kf p.1) ∉ GS}

def badC (k : ℕ) : Set S07.CutSample := {p | p.2 ∈ {g | Vd k g} ∧ chg 2 hWin (Rk k p.2) (Kf p.1) ∉ GS}

theorem inv_conf (g : Geometry) (s : ℝ≥0) : MoT.Conf (fwdMapInv (Wr g) s) hWin hWin := by
  have h := P106.conf g s
  exact ⟨h.1, h.2.injOn, fun z hz => (h.2.mapsTo hz).1⟩

theorem badS_meas (o : Option ℕ) : MeasurableSet (badS o) := by
  cases o with
  | none =>
    exact bad_meas (φ := fun g => fwdMapInv (Wr g) ((0 : ℝ≥0) : ℝ)) (fun g => inv_conf g 0)
      (fun z hz => P106.minv_meas measurable_id measurable_const measurable_const fun _ => hz) MeasurableSet.univ
  | some k =>
    exact bad_meas (φ := fun g => fwdMapInv (Wr g) (ct (rationalPoint k) g : ℝ)) (fun g => inv_conf g _)
      (fun z hz => P106.minv_meas measurable_id (P106.ct_meas _) measurable_const fun _ => hz) (P106.Vd_meas k)

theorem badC_meas (k : ℕ) : MeasurableSet (badC k) := bad_meas (rk_conf k) (fun z _ => rk_meas k z) (P106.Vd_meas k)

variable {h : HField} {g : Geometry} {d : S05.MarkedD}

/-- **The length path has the raw split** at the time zero and at the cuts. -/
structure Raw (d : S05.MarkedD) (g : Geometry) : Prop where
  zero : (pinchRun 2 d g).lengths.val 0 = splitAt 2 d g 0
  cut : ∀ n x, rawCut 2 d g n = some x → (pinchRun 2 d g).lengths.val (quantumClock 2 d g x.time).toNNReal = splitAt 2 d g x.time

/-- The branch at the time zero and at the cuts, in raw time. -/
theorem Smp.fit_of (S : Smp h d g) (h0 : DFull d.1.1)
    (h1 : HasSplit (cutReadout 2 (d, g)) 0 ∧
      ∀ n c, (cutReadout 2 (d, g)).exploration.offspring n = some c → Survives (cutReadout 2 (d, g)).exploration c.time → HasSplit (cutReadout 2 (d, g)) c.time)
    (h2 : ∀ n c, (cutReadout 2 (d, g)).exploration.offspring n = some c → rT c.disk = 0) : Fit0 d g ∧ Raw d g := by
  have hrem : ∀ t : ℝ≥0, (t : ℝ≥0∞) < duration 2 d g → (cutReadout 2 (d, g)).exploration.remaining t = some (stateAt 2 d g (completeAt 2 d g t)) :=
    fun t ht => by
      show (if (t : ℝ≥0∞) < duration 2 d g then _ else none) = _
      exact ite_eq_left ht
  have hoff : ∀ n x, rawCut 2 d g n = some x → (cutReadout 2 (d, g)).exploration.offspring n = some (pinchChild 2 d g x) := fun n x hx => by
    show (rawCut 2 d g n).map _ = _; rw [hx]; rfl
  have hs : ∀ t : ℝ≥0, (t : ℝ≥0∞) < duration 2 d g → HasSplit (cutReadout 2 (d, g)) t → kf 2 (stateAt 2 d g (completeAt 2 d g t)) ∈ GS ∧
      (cutReadout 2 (d, g)).exploration.lengths.val t = splitAt 2 d g (completeAt 2 d g t) := fun t ht ⟨b, hb, hD, he⟩ => by
    rw [hrem t ht] at hb
    obtain rfl := Option.some.inj hb
    exact ⟨hD.mem, he.symm⟩
  have z0 := hs 0 (by exact_mod_cast S.corner.1) h1.1
  rw [S.complete_zero] at z0
  have zc := fun n x (hx : rawCut 2 d g n = some x) => hs _ (S.alive hx).2 (h1.2 n _ (hoff n x hx) (S.alive hx).2)
  refine ⟨⟨h0, z0.1, fun n x hx => ?_, fun n x hx => (rT_zero.1 (h2 n _ (hoff n x hx))).mem⟩, z0.2, fun n x hx => ?_⟩
  · have := (zc n x hx).1; rwa [S.back_at hx] at this
  · have := (zc n x hx).2; rwa [S.back_at hx] at this

theorem Fit0.not_bad (hd : Marks d) (hg : Gen g) (F : Fit0 d g) : (∀ o, (d, g) ∉ badS o) ∧ ∀ k, (d, g) ∉ badC k := by
  refine ⟨fun o => ?_, ?_⟩
  · cases o with
    | none => exact fun k => k.2 ((state_GS hd hg 0).2 F.zero)
    | some k =>
      rintro ⟨hv, hb⟩
      obtain ⟨n, x, hx, ht, -⟩ := of_index 2 hd hg hv
      exact hb ((state_GS hd hg _).2 (ht ▸ F.state n x hx))
  · rintro k ⟨hv, hb⟩
    obtain ⟨n, x, hx, -, e⟩ := of_index 2 hd hg hv
    obtain ⟨θ, hθ⟩ := cut_rep hd hg hx hv e
    refine hb ?_
    show chg 2 hWin (Rk k g) (Kf d) ∈ GS
    rw [hθ]; exact GS_moved θ (F.child n x hx)

theorem Fit0.of_not_bad (hd : Marks d) (hg : Gen g) (h0 : DFull d.1.1) (h1 : ∀ o, (d, g) ∉ badS o) (h2 : ∀ k, (d, g) ∉ badC k) : Fit0 d g := by
  refine ⟨h0, ?_, fun n x hx => ?_, fun n x hx => ?_⟩
  · refine (state_GS hd hg 0).1 ?_
    by_contra k; exact h1 none ⟨mem_univ _, k⟩
  · obtain ⟨k, hv, ht, -⟩ := exists_index hd hg hx
    rw [← ht]
    refine (state_GS hd hg _).1 ?_
    by_contra c; exact h1 (some k) ⟨hv, c⟩
  · obtain ⟨k, hv, -, e⟩ := exists_index hd hg hx
    obtain ⟨θ, hθ⟩ := cut_rep hd hg hx hv e
    rw [← GS_iff (g := θ), ← hθ]
    by_contra c; exact h2 k ⟨hv, c⟩

theorem same_state {g g' : Geometry} (e : Same g g') (s : ℝ≥0) : stateAt 2 d g s = stateAt 2 d g' s := by
  obtain ⟨a, b, c, e⟩ := e
  cases g; cases g'
  simp only at a b c e
  subst a b c e
  rfl

theorem same_raw {g g' : Geometry} (e : Same g g') : rawCut 2 d g = rawCut 2 d g' := by
  obtain ⟨a, b, c, e⟩ := e
  cases g; cases g'
  simp only at a b c e
  subst a b c e
  rfl

theorem Fit0.same {g g' : Geometry} (e : Same g g') (F : Fit0 d g) : Fit0 d g' := by
  refine ⟨F.parent, same_state e 0 ▸ F.zero, fun n x hx => ?_, fun n x hx => F.child n x (by rw [same_raw e]; exact hx)⟩
  rw [← same_state e]; exact F.state n x (by rw [same_raw e]; exact hx)

/-- **Good samples with good surfaces**, for one split. -/
theorem ae_fit0_one (h1 : CritMap_exists) (h2 : Q13_trunk) (h3 : Q13_loops) (h4 : Q13_meet) (h5 : Q13_dense) (h6 : Q17_clock)
    (h7 : S44.CriticalReadout_measurable) (h8 : Q17_law) {z : ℝ × ℝ} (hz : z ∈ F04.positiveQuadrant) :
    ∀ᵐ p ∂cutLaw z, ∃ h g₀, Smp h p.1 g₀ ∧ Same p.2 g₀ ∧ Fit0 p.1 g₀ ∧ Raw p.1 g₀ := by
  have hL := h8 z hz
  have hp := hL.1
  have hc := h6 _ (splitLaw_dirac hz)
  have hs := ae_smp h1 h2 h3 h4 h5 h6 (splitLaw_dirac hz)
  rw [cutMix_dirac] at hc hs
  have a1 := all_states (h7 z hz).1 hL.2.2.2.2 (hc.mono fun p k => ⟨k.2.2.1, k.1, k.2.2.2⟩)
  have a2 := P231.ae_child_test (h7 z hz).1 hL.2.2.2.1 (hc.mono fun p k => k.2.2.1) rT_meas rT_inv rT_le fun l hl => rT_K hl
  have hq := critLaw_prob
  have a3 : ∀ᵐ p ∂cutLaw z, DFull p.1.1.1 := Measure.quasiMeasurePreserving_fst.ae (J_full hz)
  filter_upwards [hs, a1, a2, a3] with p ⟨h, g₀, S, e⟩ b1 b2 b3
  have er : cutReadout 2 p = cutReadout 2 (p.1, g₀) := same_run e
  rw [er] at b1 b2
  exact ⟨h, g₀, S, e, S.fit_of b3 b1 b2⟩

theorem same_gen {g g' : Geometry} (e : Same g g') (hg : Gen g') : Gen g := by
  obtain ⟨a, b, c, e⟩ := e
  cases g; cases g'
  simp only at a b c e
  subst a b c e
  exact ⟨hg.tame, hg.full0, hg.cont, hg.zero, hg.gen⟩

/-- **Good samples with good surfaces**, for random splits. -/
theorem ae_fit0 (h1 : CritMap_exists) (h2 : Q13_trunk) (h3 : Q13_loops) (h4 : Q13_meet) (h5 : Q13_dense) (h6 : Q17_clock)
    (h7 : S44.CriticalReadout_measurable) (h8 : Q17_law) {ρ : Measure (ℝ × ℝ)} (hρ : SplitLaw ρ) :
    ∀ᵐ p ∂cutMix ρ, ∃ h g₀, Smp h p.1 g₀ ∧ Same p.2 g₀ ∧ Fit0 p.1 g₀ := by
  have key : ∀ z ∈ F04.positiveQuadrant, (∀ o, cutLaw z (badS o) = 0) ∧ ∀ k, cutLaw z (badC k) = 0 := fun z hz => by
    have h9 := ae_fit0_one h1 h2 h3 h4 h5 h6 h7 h8 hz
    have h10 : ∀ᵐ p ∂cutLaw z, (∀ o, p ∉ badS o) ∧ ∀ k, p ∉ badC k := by
      filter_upwards [h9] with p ⟨h, g₀, S, e, F, _⟩
      exact Fit0.not_bad (d := p.1) (g := p.2) S.marks (same_gen e S.crit.gen) (F.same ⟨e.full.symm, e.driver.symm, e.force.symm, e.exc.symm⟩)
    refine ⟨fun o => ?_, fun k => ?_⟩
    · exact measure_mono_null (fun p hp (k : (∀ o, p ∉ badS o) ∧ ∀ k, p ∉ badC k) => k.1 o hp) (ae_iff.1 h10)
    · exact measure_mono_null (fun p hp (c : (∀ o, p ∉ badS o) ∧ ∀ k, p ∉ badC k) => c.2 k hp) (ae_iff.1 h10)
  have a1 : ∀ᵐ p ∂cutMix ρ, ∀ o, p ∉ badS o := ae_all_iff.2 fun o => by
    rw [ae_iff]; simpa using mix_null hρ (badS_meas o) fun z hz => (key z hz).1 o
  have a2 : ∀ᵐ p ∂cutMix ρ, ∀ k, p ∉ badC k := ae_all_iff.2 fun k => by
    rw [ae_iff]; simpa using mix_null hρ (badC_meas k) fun z hz => (key z hz).2 k
  filter_upwards [ae_smp h1 h2 h3 h4 h5 h6 hρ, a1, a2, ae_disk (R := fun d => DFull d.1.1) (measurable_fst.fst measurable_full) (fun z hz => J_full hz) hρ]
    with p ⟨h, g₀, S, e⟩ b1 b2 b3
  exact ⟨h, g₀, S, e, (Fit0.of_not_bad (d := p.1) (g := p.2) S.marks (same_gen e S.crit.gen) b3 b1 b2).same e⟩

end CriticalFK.P472
