import CriticalFK.P1291Assembly
import CriticalFK.P1291Frame
import CriticalFK.P1291Entry
import CriticalFK.P1295Defs
import CriticalFK.P1311Estimate
import CriticalFK.P562StageTape
import CriticalFK.P1115
import CriticalFK.P33
import CriticalFK.P1342Joined

/-! P1291: at finite size a query with a small window around the target of an inherited entry
shares the steps of the entry as long as both sides of the entry stay macroscopic. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1291
open I01 S03 S08 S48 P656 P659 P559

section scale
variable {P : ℝ} (hP : 1 < P)
include hP

theorem mesh_real : ((P163.clockMesh P : ℝ≥0) : ℝ) = 1 / F05.peelingTime P := by
  have := P163.clock_pos hP
  exact Real.coe_toNNReal _ (by positivity)

theorem floor_time (q : ℝ≥0) : ⌊q / P163.clockMesh P⌋₊ = ⌊(q : ℝ) * F05.peelingTime P⌋₊ := by
  refine Nat.floor_congr fun n => ?_
  rw [← NNReal.coe_le_coe, NNReal.coe_div, mesh_real hP, div_div_eq_mul_div, div_one,
    NNReal.coe_natCast]

theorem path_zero (c : ℕ → SideLengths) (q : ℝ≥0) :
    P661.sidesPath P c q 0 = ((c ⌊(q : ℝ) * F05.peelingTime P⌋₊).left : ℝ) / P := by
  rw [P661.sidesPath_apply hP, floor_time hP]; rfl

theorem path_one (c : ℕ → SideLengths) (q : ℝ≥0) :
    P661.sidesPath P c q 1 = ((c ⌊(q : ℝ) * F05.peelingTime P⌋₊).right : ℝ) / P := by
  rw [P661.sidesPath_apply hP, floor_time hP]; rfl

/-- Held up to time s: every step up to s has both sides at least δ P. -/
theorem held_steps {c : ℕ → SideLengths} {s : ℝ≥0} {δ : ℝ} (h : Held (P661.sidesPath P c) s δ)
    {n : ℕ} (hn : n ≤ ⌊(s : ℝ) * F05.peelingTime P⌋₊) (a : Side) : δ * P ≤ (c n).get a := by
  have hτ := P163.clock_pos hP
  have hP0 : 0 < P := by linarith
  let q : ℝ≥0 := ⟨n / F05.peelingTime P, by positivity⟩
  have hq : (q : ℝ) * F05.peelingTime P = n := div_mul_cancel₀ _ hτ.ne'
  have hqs : q ≤ s := by
    have h1 : (n : ℝ) ≤ s * F05.peelingTime P :=
      (Nat.cast_le.2 hn).trans (Nat.floor_le (by positivity))
    exact NNReal.coe_le_coe.1 ((div_le_iff₀ hτ).2 h1)
  cases a with
  | left =>
    have := h q hqs 0
    rw [path_zero hP, hq, Nat.floor_natCast, le_div_iff₀ hP0] at this
    exact this
  | right =>
    have := h q hqs 1
    rw [path_one hP, hq, Nat.floor_natCast, le_div_iff₀ hP0] at this
    exact this

/-- Constant shifts have equal increments. -/
theorem shift_increment {c d : ℕ → SideLengths} {a : Side} {h N : ℕ}
    (H : ∀ n ≤ N, Shift a h (c n) (d n)) {q : ℝ≥0} (hq : ⌊(q : ℝ) * F05.peelingTime P⌋₊ ≤ N) :
    P661.sidesPath P d q - P661.sidesPath P d 0 = P661.sidesPath P c q - P661.sidesPath P c 0 := by
  have h1 := H _ hq
  have h0 := H _ (Nat.zero_le N)
  have hz : ⌊((0 : ℝ≥0) : ℝ) * F05.peelingTime P⌋₊ = 0 := by simp
  have key : ((d ⌊(q : ℝ) * F05.peelingTime P⌋₊).left : ℝ) - (d 0).left =
      (c ⌊(q : ℝ) * F05.peelingTime P⌋₊).left - (c 0).left ∧
      ((d ⌊(q : ℝ) * F05.peelingTime P⌋₊).right : ℝ) - (d 0).right =
      (c ⌊(q : ℝ) * F05.peelingTime P⌋₊).right - (c 0).right := by
    obtain ⟨a1, a2⟩ := h1
    obtain ⟨b1, b2⟩ := h0
    cases a <;> simp only [SideLengths.get, F14.Side.other] at a1 a2 b1 b2 <;>
      (have a1 := congrArg (Nat.cast : ℕ → ℝ) a1; have a2 := congrArg (Nat.cast : ℕ → ℝ) a2
       have b1 := congrArg (Nat.cast : ℕ → ℝ) b1; have b2 := congrArg (Nat.cast : ℕ → ℝ) b2
       push_cast at a1 a2 b1 b2; constructor <;> linarith)
  ext i
  fin_cases i
  · show P661.sidesPath P d q 0 - P661.sidesPath P d 0 0 = P661.sidesPath P c q 0 - P661.sidesPath P c 0 0
    simp only [path_zero hP, hz]
    rw [← sub_div, ← sub_div, key.1]
  · show P661.sidesPath P d q 1 - P661.sidesPath P d 0 1 = P661.sidesPath P c q 1 - P661.sidesPath P c 0 1
    simp only [path_one hP, hz]
    rw [← sub_div, ← sub_div, key.2]
end scale

/-- **The finite comparison** for one inherited caller and one window. -/
theorem query_shares {k : ℕ} {x : FiniteSample k} (hx : Visits x.2)
    {c : FanCaller (ST1.representative x.1.1)} (hv : CallerValid c) (hl : Located c.disk)
    (hs0 : c.sourceIndex = 0) {P : ℝ} (hP : 1 < P) {l r : ℚ} (hl0 : 0 ≤ l) (hr1 : r ≤ 1)
    {s s' : ℝ≥0} (hss : s' < s) {δ : ℝ} (hδ : 0 < δ) (hlarge : 1 ≤ δ * P * ((r : ℝ) - l))
    (hclock : 1 ≤ ((s : ℝ) - s') * F05.peelingTime P)
    (hdur : (s : ℝ≥0∞) < ENNReal.ofReal ((callerTrace x c).length / F05.peelingTime P))
    (hheld : Held (callerPath x c P) s δ) (hbl : Beside l (δ / 2) (callerPath x c P))
    (hbr : Beside r (δ / 2) (callerPath x c P)) :
    ∃ J, joinedDisk c.disk.filling.2 = some J ∧
      let u := localizedDiskSeeds x c.disk J
      let d := diskQueryCaller J u ((0 : ℚ), [((l : ℝ), (r : ℝ))])
      Agreeing s' (callerPath (J.sample, u) d P, callerPath x c P,
        ENNReal.ofReal ((callerTrace (J.sample, u) d).length / F05.peelingTime P)) := by
  have hτ := P163.clock_pos hP
  have hP0 : 0 < P := by linarith
  have hδP : 0 < δ * P := by positivity
  rw [P661.callerPath_eq] at hheld hbl hbr
  set N := ⌊(s : ℝ) * F05.peelingTime P⌋₊ with hN
  -- the first route has more than N steps, hence a target
  have hdur' : (s : ℝ) < (callerTrace x c).length / F05.peelingTime P := by
    have h0 : (0 : ℝ) ≤ (callerTrace x c).length / F05.peelingTime P := by positivity
    rw [← ENNReal.ofReal_coe_nnreal] at hdur
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg s.2).1 hdur
  have hNlen : N ≤ (callerTrace x c).length := by
    have := (lt_div_iff₀ hτ).1 hdur'
    exact Nat.floor_le_of_le this.le
  have htr : callerTrace x c ≠ [] := by
    intro h
    rw [h] at hdur'
    simp only [List.length_nil, Nat.cast_zero, zero_div] at hdur'
    exact absurd s.2 (not_le.2 hdur')
  obtain ⟨t, ht⟩ : ∃ t, c.target x = some t := by
    cases h : c.target x with
    | none => simp [callerTrace, h] at htr
    | some t => exact ⟨t, rfl⟩
  have hc : Ready x c t := ⟨hv, hl, hs0, ht⟩
  set i := c.disk.boundary.idxOf t with hi
  set p := c.disk.filling.1 with hp
  have hi1 : i < p := hc.index_lt
  have hi0 : 0 < i := hc.index_pos
  have hsplit : P661.callerSides x c 0 = ⟨i - 1, p - i - 1⟩ := (sides_zero c).trans hc.split
  have hLL := held_steps hP hheld (Nat.zero_le _) .left
  have hRR := held_steps hP hheld (Nat.zero_le _) .right
  rw [hsplit] at hLL hRR
  change δ * P ≤ ((i - 1 : ℕ) : ℝ) at hLL
  change δ * P ≤ ((p - i - 1 : ℕ) : ℝ) at hRR
  have ei : ((i - 1 : ℕ) : ℝ) = i - 1 := by rw [Nat.cast_sub hi0]; simp
  have ep : ((p - i - 1 : ℕ) : ℝ) = p - i - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub hi1.le]; simp
  have beside {a : ℚ} (h : Beside a (δ / 2) (P661.sidesPath P (P661.callerSides x c))) :
      |(a : ℝ) * (p - 2) - (i - 1)| < δ / 2 * P := by
    unfold Beside at h
    rw [path_zero hP, path_one hP] at h
    simp only [NNReal.coe_zero, zero_mul, Nat.floor_zero, hsplit] at h
    rw [ei, ep, show (a : ℝ) * (((i : ℝ) - 1) / P + ((p : ℝ) - i - 1) / P) - ((i : ℝ) - 1) / P =
      ((a : ℝ) * (p - 2) - (i - 1)) / P by field_simp; ring, abs_div, abs_of_pos hP0,
      div_lt_iff₀ hP0] at h
    exact h
  have hbl := abs_lt.1 (beside hbl)
  have hbr := abs_lt.1 (beside hbr)
  rw [ei] at hLL; rw [ep] at hRR
  have hl0' : (0 : ℝ) ≤ l := by exact_mod_cast hl0
  have hr1' : (r : ℝ) ≤ 1 := by exact_mod_cast hr1
  have hp0 : (0 : ℝ) < p := by have : 0 < p := by omega
                               exact_mod_cast this
  have hlr : (0 : ℝ) < r - l := by
    by_contra h
    have : δ * P * ((r : ℝ) - l) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hδP.le (not_lt.1 h)
    linarith
  -- a slot of the window
  have hwide : 2 ≤ ((r : ℝ) - l) * p := by
    have h1 : 2 * (δ * P) ≤ p := by linarith
    nlinarith
  have hmul : (l : ℝ) * p + 2 ≤ r * p := by linarith [sub_mul (r : ℝ) l p]
  have hrp : (r : ℝ) * p ≤ p := by nlinarith
  set m₀ := ⌈(l : ℝ) * p⌉₊ with hm₀
  have hm1 : (l : ℝ) * p ≤ m₀ := Nat.le_ceil _
  have hm2 : (m₀ : ℝ) < l * p + 1 := Nat.ceil_lt_add_one (by positivity)
  -- every slot of the window is close to i
  have close {m : ℝ} (h1 : (l : ℝ) * p ≤ m) (h2 : m ≤ r * p) :
      i - 1 - δ / 2 * P < m ∧ m < i - 1 + δ / 2 * P + 2 := by
    constructor
    · nlinarith [hbl.1]
    · nlinarith [hbr.2]
  have hm₀pos : 0 < m₀ := by
    have := (close hm1 (by linarith)).1
    have h3 : (0 : ℝ) < m₀ := by linarith
    exact_mod_cast h3
  have hm₀lt : m₀ < p := by
    have h3 : (m₀ : ℝ) < p := by linarith
    exact_mod_cast h3
  obtain ⟨J, hJ, -⟩ := P1342.joined_exists _ (show 0 < c.disk.filling.1 by omega)
    c.disk.filling.2
  refine ⟨J, hJ, ?_⟩
  intro u d
  obtain ⟨hdv, hds, t', ht', hw1, hw2⟩ := query_target hx c.disk J l r hl0' (sub_pos.1 hlr) hr1' hm₀pos hm₀lt
    ((le_div_iff₀ hp0).2 hm1) ((div_le_iff₀ hp0).2 (by linarith))
  obtain ⟨S, hS⟩ := capped_across x hl hv.1 hJ
  have hd : Ready (J.sample, u) d t' :=
    ⟨hdv, cap_located (D := ⟨_, _⟩) (P1118.joined_exact hJ), hds, ht'⟩
  set m := J.interior.boundary.idxOf t' with hm
  have hw := close ((le_div_iff₀ hp0).1 hw1) ((div_le_iff₀ hp0).1 hw2)
  -- the common result: N steps, equal increments
  have main : N ≤ (callerTrace (J.sample, u) d).length ∧ ∀ q : ℝ≥0,
      ⌊(q : ℝ) * F05.peelingTime P⌋₊ ≤ N →
      callerPath (J.sample, u) d P q - callerPath (J.sample, u) d P 0 =
        callerPath x c P q - callerPath x c P 0 := by
    simp only [P661.callerPath_eq]
    by_cases hmi : m = i
    · obtain ⟨h1, h2⟩ := runs_equal S hc hd hS hmi
      refine ⟨hNlen.trans h1.ge, fun q _ => ?_⟩
      rw [show P661.callerSides (J.sample, u) d = P661.callerSides x c from funext h2]
    · have hheight : (heightOf i m : ℝ) < δ * P := by
        unfold heightOf
        split_ifs with h
        · rw [Nat.cast_sub (by omega), ei]; linarith [hw.1]
        · rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
          push_cast; linarith [hw.2]
      obtain ⟨h1, h2⟩ := runs_agree S hc hd hS rfl rfl hmi hNlen (fun n hn => by
        have := held_steps hP hheld hn (sideOf i m)
        exact_mod_cast hheight.trans_le this)
      exact ⟨h1, fun q hq => shift_increment hP h2 hq⟩
  constructor
  · show (s' : ℝ≥0∞) ≤ ENNReal.ofReal _
    rw [← ENNReal.ofReal_coe_nnreal]
    apply ENNReal.ofReal_le_ofReal
    rw [le_div_iff₀ hτ]
    have h1 : (s : ℝ) * F05.peelingTime P < N + 1 := Nat.lt_floor_add_one _
    have h2 : (N : ℝ) ≤ (callerTrace (J.sample, u) d).length := by exact_mod_cast main.1
    nlinarith
  · intro q hq
    refine main.2 q (Nat.floor_le_floor ?_)
    exact mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.2 (hq.trans hss).le) hτ.le

theorem clock_tendsto : Tendsto F05.peelingTime atTop atTop := P33.tendsto_peelingTime

theorem root_path {T : S12.PrimaryInput} {v} (h : T [] = .inr v) :
    rootPath T = v.2.2.2.2.2.2.1 := by unfold rootPath; rw [h]
theorem root_duration {T : S12.PrimaryInput} {v} (h : T [] = .inr v) :
    rootDuration T = v.2.2.2.2.1 := by unfold rootDuration; rw [h]

theorem chart_realized {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω)
    (hp : IsMarkedPrimaryExtraction p) (c : FiniteChartCode) (bound j : ℕ) :
    ∀ᵐ z ∂finiteChartMeasure p c bound j, c.Realized (p.finite j z.1) (p.scale j) z.2 :=
  (ae_restrict_mem (P1115.event_measurable p c bound j (hp.1.2.1 j).2.1)).mono fun _ h => h.2

/-- **The finite agreement**, for the actual records. -/
theorem finiteAgreement_of {Ω : Type} [MeasurableSpace Ω] (c : FiniteChartCode) (b : Fin c.blocks)
    (i : ℕ) (p : PrimaryData Ω) (F : LocalReaders) (hp : IsMarkedPrimaryExtraction p) :
    FiniteAgreement c b i p F := by
  intro l r s s' δ hl hlr hr hss hδ bound
  have hsc : Tendsto p.scale atTop atTop := hp.1.1
  have hlr' : (0 : ℝ) < (r : ℝ) - l := by
    have : (l : ℝ) < r := by exact_mod_cast hlr
    linarith
  have hss' : (0 : ℝ) < (s : ℝ) - s' := sub_pos.2 (NNReal.coe_lt_coe.2 hss)
  have h2 : ∀ᶠ j in atTop, 1 ≤ δ * p.scale j * ((r : ℝ) - l) := by
    filter_upwards [hsc.eventually_ge_atTop (1 / (δ * ((r : ℝ) - l)))] with j hj
    rw [div_le_iff₀ (by positivity)] at hj
    linarith
  have h3 : ∀ᶠ j in atTop, 1 ≤ ((s : ℝ) - s') * F05.peelingTime (p.scale j) := by
    filter_upwards [(clock_tendsto.comp hsc).eventually_ge_atTop (1 / ((s : ℝ) - s'))] with j hj
    rw [div_le_iff₀ hss'] at hj
    simpa [mul_comm] using hj
  filter_upwards [hsc.eventually_gt_atTop 1, h2, h3] with j hP hlarge hclock
  have hseeds : ∀ᵐ z ∂finiteChartMeasure p c bound j, Visits (p.finite j z.1).2.1.2 := by
    have h := (P562.stageTape_ac p hp c bound j).ae_le visits_ae
    exact ae_of_ae_map (P562.stageTape_measurable p hp j).aemeasurable h
  have hbit : ∀ᵐ z ∂finiteChartMeasure p c bound j, (p.finite j z.1).2.2.2 = false := by
    have h : ∀ᵐ ω ∂p.law, (p.finite j ω).2.2.2 = false := by
      have h := P1311.start_bit (p.scale j)
      rw [← (hp.1.2.1 j).2.2] at h
      exact ae_of_ae_map (hp.1.2.1 j).2.1.aemeasurable h
    have : SFinite mosaicMarkLaw := by
      have : IsProbabilityMeasure seedsLaw := P657.seeds_probability
      unfold mosaicMarkLaw; infer_instance
    exact ae_restrict_of_ae (Measure.quasiMeasurePreserving_fst.ae h)
  have hev : ∀ᵐ z ∂finiteChartMeasure p c bound j, c.Realized (p.finite j z.1) (p.scale j) z.2 :=
    chart_realized p hp c bound j
  filter_upwards [hseeds, hbit, hev] with z hz hb hr'
  rintro ⟨hmode, hdur, hheld, hbl, hbr⟩
  obtain ⟨d, hd, hf⟩ := P1295.mode_entry p F c b j i z hmode
  have hI := entry_inherited hb hr' hd hf
  have hT : actualTree c b i (finiteJointAt p F c j z) =
      callerTree (p.finite j z.1).2.1 d (p.scale j) (pairAreaUnit (p.scale j)) := by
    have := P1295.finite_continuation p F c b j i z
    rw [hd] at this
    exact this
  have hpath : rootPath (actualTree c b i (finiteJointAt p F c j z)) =
      callerPath (p.finite j z.1).2.1 d (p.scale j) := by rw [hT]; rfl
  have hlen : rootDuration (actualTree c b i (finiteJointAt p F c j z)) =
      ENNReal.ofReal ((callerTrace (p.finite j z.1).2.1 d).length / F05.peelingTime (p.scale j)) := by
    rw [hT]; rfl
  rw [hpath] at hheld hbl hbr
  rw [hlen] at hdur
  obtain ⟨J, hJ, hA⟩ := query_shares hz hI.good.1 hI.good.2 hI.source hP hl hr hss hδ hlarge hclock
    hdur hheld hbl hbr
  have hQ := inherited_payload hI (F j c b) hJ (P1295.windowQuery l r)
  have hQ' : queryTree c b i l r (finiteJointAt p F c j z) [] = _ := hQ
  rw [P1295.diskEntryQuery_window] at hQ'
  unfold Shared
  rw [hpath, root_path hQ', root_duration hQ']
  rw [Rat.cast_zero] at hA
  exact hA

end CriticalFK.P1291
