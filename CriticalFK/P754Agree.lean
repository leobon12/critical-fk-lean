import CriticalFK.P151Readout

/-! P754, part 2: jump matching and the intrinsic clock pass to a branch which agrees, up to a constant shift of the lengths, with
good branches on every compact interval before its end. No geometry. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P754
open S07

/-- The data of a cut disk which `MatchedJumps` reads. -/
structure SameCut (c c' : S05.PinchDisk S05.D) : Prop where
  time : c'.time = c.time
  side : c'.side = c.side
  positive : c'.positive = c.positive
  perimeter : c'.perimeter = c.perimeter

/-- Two branches have the same cuts and, up to a constant, the same lengths on `[0,T]`. -/
structure Agree (b b' : CriticalBranch) (T : ℝ≥0) : Prop where
  life : (T : ℝ≥0∞) < (branchPath b).1
  life' : (T : ℝ≥0∞) < (branchPath b').1
  shift : ∃ q : ℝ × ℝ, ∀ t ≤ T, (branchPath b').2.val t = (branchPath b).2.val t + q
  fwd : ∀ n c, b.exploration.offspring n = some c → c.time ≤ T →
    ∃ c', b'.exploration.offspring n = some c' ∧ SameCut c c'
  bwd : ∀ n c', b'.exploration.offspring n = some c' → c'.time ≤ T →
    ∃ c, b.exploration.offspring n = some c ∧ SameCut c c'

variable {b b' : CriticalBranch} {T : ℝ≥0}

theorem Agree.jump (H : Agree b b' T) (a : Side) {t : ℝ≥0} (h0 : 0 < t) (ht : t ≤ T) :
    sideJump (branchPath b') a t = sideJump (branchPath b) a t := by
  obtain ⟨q, hq⟩ := H.shift
  have hs : ∀ r ≤ T, sidePath (branchPath b') a r = sidePath (branchPath b) a r + coordinate a q := by
    intro r hr
    unfold sidePath
    rw [hq r hr]
    cases a <;> rfl
  have : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, h0⟩
  have hl : sideLeft (branchPath b') a t = sideLeft (branchPath b) a t + coordinate a q := by
    refine leftLim_eq_of_tendsto ?_
    refine (((P142.cadlag_side (branchPath b) a).tendsto_nhdsLT_leftLim t).add_const _).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact (hs r (hr.le.trans ht)).symm
  unfold sideJump
  rw [hs t ht, hl]; ring

theorem Agree.isJump (H : Agree b b' T) {j : ℝ≥0 × Side} (ht : j.1 ≤ T) :
    IsJump (branchPath b') j ↔ IsJump (branchPath b) j := by
  have h1 := (ENNReal.coe_le_coe.2 ht).trans_lt H.life
  have h2 := (ENNReal.coe_le_coe.2 ht).trans_lt H.life'
  unfold IsJump
  refine and_congr_right fun h0 => ?_
  rw [H.jump j.2 h0 ht]
  exact and_congr_left fun _ => ⟨fun _ => h1, fun _ => h2⟩

/-- **Jump matching.** -/
theorem matched_of_agree (hlife : ∀ n c, b.exploration.offspring n = some c → (c.time : ℝ≥0∞) < (branchPath b).1)
    (h : ∀ T : ℝ≥0, (T : ℝ≥0∞) < (branchPath b).1 → ∃ b', MatchedJumps b' ∧ Agree b b' T) : MatchedJumps b := by
  constructor
  · intro n c hc
    obtain ⟨b', hM, H⟩ := h c.time (hlife n c hc)
    obtain ⟨c', hc', e⟩ := H.fwd n c hc le_rfl
    obtain ⟨a, h1, h2, h3, h4⟩ := hM.1 n c' hc'
    rw [e.time] at h2 h3 h4
    have hj := H.jump a h2.1 le_rfl
    refine ⟨a, h1.trans e.side, (H.isJump (j := (c.time, a)) le_rfl).1 h2, ?_, ?_⟩
    · rw [← e.perimeter, h3, hj]
    · rw [← e.positive, h4, hj]
  · intro j hj
    obtain ⟨b', hM, H⟩ := h j.1 hj.2.1
    obtain ⟨n, ⟨c', hc', h1, h2⟩, hu⟩ := hM.2 j ((H.isJump le_rfl).2 hj)
    obtain ⟨c, hc, e⟩ := H.bwd n c' hc' h1.le
    refine ⟨n, ⟨c, hc, e.time.symm.trans h1, e.side.symm.trans h2⟩, ?_⟩
    rintro m ⟨k, hk, k1, k2⟩
    obtain ⟨k', hk', e'⟩ := H.fwd m k hk k1.le
    exact hu m ⟨k', hk', e'.time.trans k1, e'.side.trans k2⟩

theorem Agree.big (H : Agree b b' T) (a : Side) (ε : ℝ) {t : ℝ≥0} (ht : t ≤ T) :
    P229.bigJumps (sidePath (branchPath b') a) ε t = P229.bigJumps (sidePath (branchPath b) a) ε t := by
  ext u
  refine and_congr_right fun hu => ?_
  have := H.jump a hu.1 (hu.2.trans ht)
  change ε < sideJump (branchPath b') a u ↔ ε < sideJump (branchPath b) a u
  rw [this]

theorem slots_finite (v : CornerPath) (a : Side) {t : ℝ≥0} (ht : (t : ℝ≥0∞) < v.1) {ε : ℝ} (hε : 0 < ε) :
    {n | ∃ j, jumpEnumeration v n = some j ∧ j.2 = a ∧ j.1 ≤ t ∧ ε < sideJump v a j.1}.Finite := by
  refine (P151.slots_bij v a ht (p := fun x => ε < x) (not_lt.2 hε.le)).finite_iff_finite.2 ?_
  exact (P151.finite_largeJumps (P142.cadlag_side v a) hε t).subset fun u hu =>
    ⟨hu.1, lt_of_lt_of_le hu.2 (le_abs_self _)⟩

/-- **The intrinsic clock.** -/
theorem clock_of_agree
    (h : ∀ T : ℝ≥0, (T : ℝ≥0∞) < (branchPath b).1 → ∃ b', IntrinsicClock (branchPath b') ∧ Agree b b' T) :
    IntrinsicClock (branchPath b) := by
  intro T hT a
  refine ⟨fun ε hε => slots_finite _ a hT hε, fun ε hε => ?_⟩
  obtain ⟨b', hI, H⟩ := h T hT
  filter_upwards [(hI T H.life' a).2 ε hε] with n hn t ht
  have k := hn t ht
  have hp : (0 : ℝ) < (1 / 2 : ℝ) ^ n := by positivity
  rw [P151.count_eq _ a ((ENNReal.coe_le_coe.2 ht).trans_lt H.life') hp, H.big a _ ht] at k
  rwa [P151.count_eq _ a ((ENNReal.coe_le_coe.2 ht).trans_lt hT) hp]

#print axioms matched_of_agree
#print axioms clock_of_agree
end CriticalFK.P754
