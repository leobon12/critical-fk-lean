import CriticalFK.P764Birth
import CriticalFK.P764Canonical
import CriticalFK.P469PlanDefs
import CriticalFK.P469Exhaust
import CriticalFK.P469Perimeter

/-! The trunk clock at a raw birth is the discovery coordinate of its cell; range of the bank parameter. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P764
open S41 S44 P468 P469

/-- The bounded time of `Curve.run` for the trunk time `u`. -/
def unitTime (u : ℝ≥0) : ℝ := (u : ℝ) / (1 + u)

theorem unitTime_mem (u : ℝ≥0) : unitTime u ∈ Ico (0 : ℝ) 1 := by
  have hpos : (0 : ℝ) < 1 + u := by positivity
  exact ⟨div_nonneg u.coe_nonneg hpos.le, (div_lt_one hpos).2 (by linarith)⟩

/-- What is needed of the clocks on the two sides of the trunk. -/
structure ClockData (x : Duo) : Prop where
  simple : (line x.2).Simple
  one : (line x.2).run 1 = pole
  half : (line x.2).trace ⊆ closure half
  cont : ContinuousOn (seamClock (initialList .left x) .left) (Icc 0 1)
  mono : StrictMonoOn (seamClock (initialList .left x) .left) (Icc 0 1)
  start : seamClock (initialList .left x) .left 0 = 0
  final : seamClock (initialList .left x) .left 1 = (trunkLen .left x).toReal
  same : ∀ s, EqOn (seamClock (initialList s x) s) (seamClock (initialList .left x) .left) (Icc 0 1)
  fin : ∀ s, trunkLen s x < ⊤

theorem clockData {x : Duo} (N : NodesGood x) (hF : ∀ s, trunkLen s x < ⊤) : ClockData x := by
  have h0 : ∀ s, GoodNode s 0 ⟨0, x, id⟩ := fun s => N s [] _ rfl
  have hg : GoodCut 2 (x.1, line x.2) := by simpa [nodeLine] using (h0 .left).cut
  obtain ⟨hc, he⟩ := initial_clocks h0 (hF .left)
  obtain ⟨h1, h2, h3, h4⟩ := hc .left
  refine ⟨hg.1, hg.2.1.2.1, hg.2.1.2.2, h1, h2, h3, h4, ?_, hF⟩
  rintro (_ | _)
  · exact fun _ _ => rfl
  · exact fun t ht => (he ht).symm

theorem ClockData.pt_trunk {x : Duo} (h : ClockData x) (u : ℝ≥0) :
    pt (trunkAt x.2 u) = (line x.2).run (unitTime u) := by
  have ht := unitTime_mem u
  have hn : (line x.2).run (unitTime u) ≠ pole := by
    intro he
    exact ht.2.ne (h.simple ⟨ht.1, ht.2.le⟩ ⟨zero_le_one, le_rfl⟩ (he.trans h.one.symm))
  obtain ⟨z, hz⟩ := OnePoint.ne_infty_iff_exists.1 hn
  change pt z = _ at hz
  change pt (value ((line x.2).run (unitTime u))) = _
  rw [← hz]
  rfl

theorem ClockData.bank_coe {x : Duo} (h : ClockData x) (g : S05.Geometry) (r : ℝ≥0) :
    (bankParameter x g r : ℝ) = 2 / Real.pi *
      seamClock (initialList .left x) .left (unitTime (g.clock r)) :=
  Real.coe_toNNReal _ (mul_nonneg clockFactor_pos.le ENNReal.toReal_nonneg)

theorem ClockData.bank_mono {x : Duo} (h : ClockData x) {g : S05.Geometry}
    (hg : Monotone g.clock) : Monotone (bankParameter x g) := by
  intro r r' hr
  rw [← NNReal.coe_le_coe, h.bank_coe, h.bank_coe]
  have hu := unitTime_mem (g.clock r)
  have hu' := unitTime_mem (g.clock r')
  refine mul_le_mul_of_nonneg_left (h.mono.monotoneOn ⟨hu.1, hu.2.le⟩ ⟨hu'.1, hu'.2.le⟩ ?_)
    clockFactor_pos.le
  have hc : (g.clock r : ℝ) ≤ g.clock r' := hg hr
  have h1 : (0 : ℝ) ≤ g.clock r := (g.clock r).coe_nonneg
  unfold unitTime
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

theorem ClockData.bank_zero {x : Duo} (h : ClockData x) {g : S05.Geometry}
    (h0 : g.clock 0 = 0) : bankParameter x g 0 = 0 := by
  apply NNReal.coe_injective
  rw [h.bank_coe, h0]
  simp [unitTime, h.start]

theorem ClockData.bank_lt {x : Duo} (h : ClockData x) (g : S05.Geometry) (r : ℝ≥0) :
    (bankParameter x g r : ℝ≥0∞) < ENNReal.ofReal (2 / Real.pi * (trunkLen .left x).toReal) := by
  rw [ENNReal.coe_lt_ofReal, h.bank_coe]
  have hu := unitTime_mem (g.clock r)
  refine mul_lt_mul_of_pos_left ?_ clockFactor_pos
  rw [← h.final]
  exact h.mono ⟨hu.1, hu.2.le⟩ ⟨zero_le_one, le_rfl⟩ hu.2

theorem unitTime_tendsto : Tendsto unitTime atTop (𝓝[Icc 0 1] 1) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, .of_forall fun u =>
    ⟨(unitTime_mem u).1, (unitTime_mem u).2.le⟩⟩
  have h1 : Tendsto (fun u : ℝ≥0 => 1 - (1 + (u : ℝ))⁻¹) atTop (𝓝 (1 - 0)) := by
    refine tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp ?_)
    exact tendsto_atTop_add_const_left _ _ (NNReal.tendsto_coe_atTop.2 tendsto_id)
  rw [sub_zero] at h1
  refine h1.congr fun u => ?_
  have : (1 + (u : ℝ)) ≠ 0 := by positivity
  unfold unitTime
  field_simp
  ring

/-- The bank parameter exhausts the lifetime. -/
theorem ClockData.bank_sup {x : Duo} (h : ClockData x) {g : S05.Geometry}
    (hg : Tendsto g.clock atTop atTop) :
    (⨆ r, (bankParameter x g r : ℝ≥0∞)) =
      ENNReal.ofReal (2 / Real.pi * (trunkLen .left x).toReal) := by
  apply le_antisymm (iSup_le fun r => (h.bank_lt g r).le)
  have h1 := ((h.cont 1 ⟨zero_le_one, le_rfl⟩).tendsto.comp (unitTime_tendsto.comp hg)).const_mul
    (2 / Real.pi)
  rw [h.final] at h1
  refine le_of_tendsto' (ENNReal.tendsto_ofReal h1) fun r => ?_
  exact le_iSup (fun r => (bankParameter x g r : ℝ≥0∞)) r

/-- The clock value at a point of the trunk which is visited at a birth. -/
theorem ClockData.bank_at {x : Duo} (h : ClockData x) {g : S05.Geometry} {r : ℝ≥0} {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (he : pt (trunkAt x.2 (g.clock r)) = (line x.2).run t) (s : Side) :
    (bankParameter x g r : ℝ) = 2 / Real.pi * seamClock (initialList s x) s t := by
  have hu := unitTime_mem (g.clock r)
  rw [h.pt_trunk] at he
  rw [h.bank_coe, h.simple ⟨hu.1, hu.2.le⟩ ht he, h.same s ht]

/-- **The key identity**: at the birth of a cell the bank parameter is its discovery coordinate. -/
theorem bank_at_birth {d : S05.MarkedD} {x : Duo} {g : S05.Geometry}
    (H : GeometryData d x g) (N : NodesGood x) (K : ClockData x)
    {s : Side} {σ : List ℕ} {v : Node} (hv : cell s x σ = some v)
    (hlt : foundAt (nestLens s x) σ < (trunkLen .left x).toReal)
    {j : ℕ} {raw : S05.PinchDisk S05.D} (hj : S05.rawCut 2 d g j = some raw)
    (hroot : RootAt d v (decide (Even σ.length)) raw) :
    (bankParameter x g raw.time : ℝ) = 2 / Real.pi * foundAt (nestLens s x) σ := by
  have hσ := cell_nonempty_address hv
  obtain ⟨b, hb⟩ : ∃ b, bead s x σ = some b := by
    simp only [cell, hσ, ite_false] at hv
    obtain ⟨b, hb, -⟩ := Option.bind_eq_some_iff.1 hv
    exact ⟨b, hb⟩
  obtain ⟨⟨t0, ht0, e0, c0⟩, ⟨t1, ht1, e1, c1⟩⟩ :=
    cell_clock_ends hσ hb hv N (canonical_of_good (N s)) (K.fin .left) (K.fin s)
  obtain ⟨t, ht, et, ct⟩ : ∃ t ∈ Icc (0 : ℝ) 1,
      (line x.2).run t = v.chart (if decide (Even σ.length) = true then pt 0 else pole) ∧
      seamClock (initialList s x) s t = foundAt (nestLens s x) σ := by
    by_cases he : Even σ.length
    · exact ⟨t0, ht0, by simpa [he] using e0, by simpa [foundAt, he] using c0⟩
    · refine ⟨t1, ht1, by simpa [he] using e1, ?_⟩
      rw [c1]
      simp [foundAt, he, nestLens, hσ, hb]
  have ht' : t < 1 := by
    refine lt_of_le_of_ne ht.2 ?_
    rintro rfl
    rw [K.same s ht, K.final] at ct
    exact hlt.ne ct.symm
  have hnp : (line x.2).run t ≠ pole := fun h =>
    ht'.ne (K.simple ht ⟨zero_le_one, le_rfl⟩ (h.trans K.one.symm))
  have hmem : (line x.2).run t ∈ closure half := K.half ⟨t, ht, rfl⟩
  have B := (raw_born H.marks H.gen hj).1
  have hS : raw.time = (S05.birthTime d g (S05.rationalPoint j)).toNNReal := by
    obtain ⟨-, -, rfl⟩ := P100.raw_iff.1 hj
    rfl
  have hr : raw.root = S05.parentTrace d g raw.time := by
    obtain ⟨-, -, rfl⟩ := P100.raw_iff.1 hj
    rfl
  rw [← hS] at B
  have hfull := born_trunk H.marks H.gen H.tour H.domains H.disjoint B
  unfold RootAt at hroot
  rw [hr, P114.ma_trace H.marks H.gen.tame, ← et] at hroot
  have hpt := parentChart_inj H.marks (H.gen.tame.2 _) hmem hnp hroot
  rw [hfull] at hpt
  rw [K.bank_at ht hpt s, ct]

end CriticalFK.P764
#print axioms CriticalFK.P764.bank_at_birth
