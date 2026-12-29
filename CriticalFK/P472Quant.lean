import CriticalFK.P472Mean
import CriticalFK.P472Region
import CriticalFK.P472Kid
import CriticalFK.P106Side

/-! P472, part 17b: **the quantum clock and the completed time as Borel functions of the sample and the time**, and the raw split at a quantum
time. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P472
open S05 S44 S07
open P112 (Marks)
open P106 (Gen Vd ct Wr Ps d0)

variable {h : HField} {d : MarkedD} {g : Geometry}

/-- The perimeter of a model cut. -/
def Pk (k : ℕ) (p : CutSample) : ℝ := Tm (chg 2 hWin (Rk k p.2) (Kf p.1))

theorem Pk_meas (k : ℕ) : Measurable (Pk k) := by
  have h2 := MoT.S05M6.measurable_chg_family (Ω := Geometry) 2 (U := hWin) (V := hWin) (rk_conf k) (fun z _ => rk_meas k z)
  have h3 : Measurable fun p : CutSample => (Kf p.1, p.2) := (Kf_meas.comp measurable_fst).prodMk measurable_snd
  have h4 : Measurable fun p : CutSample => chg 2 hWin (Rk k p.2) (Kf p.1) :=
    Measurable.comp (g := fun q : HField × Geometry => chg 2 hWin (Rk k q.2) q.1) (f := fun p : CutSample => (Kf p.1, p.2)) h2 h3
  exact Measurable.comp (g := Tm) (f := fun p : CutSample => chg 2 hWin (Rk k p.2) (Kf p.1)) Tm_meas h4

theorem Ps_meas (k : ℕ) : MeasurableSet {g | Ps k g} := P106.positive_meas (P106.ct_meas _)

/-- The model cuts which are counted. -/
def Cn (k : ℕ) (p : CutSample × ℝ≥0) : Set ℕ :=
  {n | Vd n p.1.2 ∧ Ps n p.1.2 ∧ ct (rationalPoint n) p.1.2 ∈ Ioc (0 : ℝ≥0) p.2 ∧ Pk n p.1 ∈ Ioc ((1 / 2 : ℝ) ^ k) (2 * (1 / 2 : ℝ) ^ k)}

/-- The clock. -/
def Qm (p : CutSample × ℝ≥0) : ℝ := limUnder atTop fun k : ℕ => ((Cn k p).ncard : ℝ) / countRate 2 ((1 / 2 : ℝ) ^ k)

theorem Qm_meas : Measurable Qm := by
  have h1 (k : ℕ) : Measurable fun p => ((Cn k p).ncard : ℝ) := by
    refine MoT.S08I.measurable_ncard fun n => ?_
    have hc : Measurable fun p : CutSample × ℝ≥0 => ct (rationalPoint n) p.1.2 := (P106.ct_meas _).comp measurable_fst.snd
    refine MeasurableSet.inter (measurable_fst.snd (P106.Vd_meas n)) (MeasurableSet.inter
      (measurable_fst.snd (Ps_meas n)) (MeasurableSet.inter ?_ ?_))
    · have h1 : MeasurableSet {p : CutSample × ℝ≥0 | 0 < ct (rationalPoint n) p.1.2} := measurableSet_lt measurable_const hc
      have h2 : MeasurableSet {p : CutSample × ℝ≥0 | ct (rationalPoint n) p.1.2 ≤ p.2} := measurableSet_le hc measurable_snd
      exact h1.inter h2
    · exact ((Pk_meas n).comp measurable_fst) measurableSet_Ioc
  exact measurable_limUnder fun k => (h1 k).div_const _

theorem ball_D (q : ℂ) : q ∈ IGBlueprint.D ↔ q ∈ Metric.ball (0 : ℂ) 1 := Iff.rfl

/-- Two model cuts with one region are one cut. -/
theorem index_one (hd : Marks d) (hg : Gen g) {k k' : ℕ} (hv : Vd k g) (hv' : Vd k' g)
    (e : Nd d '' bornRegion d0 g (rationalPoint k) = Nd d '' bornRegion d0 g (rationalPoint k')) : k = k' := by
  have e1 : bornRegion d0 g (rationalPoint k) = bornRegion d0 g (rationalPoint k') :=
    ((nd_bij hd).injOn.image_eq_image_iff (P106.cut_sub g _) (P106.cut_sub g _)).1 e
  rw [((P106.Vd_iff hg k).1 hv).2.2.2.1, ((P106.Vd_iff hg k').1 hv').2.2.2.1, e1]

theorem raw_one {n n' : ℕ} {x x' : PinchDisk S05.D} (hx : rawCut 2 d g n = some x) (hx' : rawCut 2 d g n' = some x')
    (e : bornRegion d g (rationalPoint n) = bornRegion d g (rationalPoint n')) : n = n' := by
  rw [(P100.raw_iff.1 hx).2.1, (P100.raw_iff.1 hx').2.1, e]

/-- **The clock of the readout is the Borel one.** -/
theorem clock_eq (hd : Marks d) (hg : Gen g) (hC : ∀ n x, rawCut 2 d g n = some x → Child4 x) (s : ℝ≥0) :
    quantumClock 2 d g s = Qm ((d, g), s) := by
  unfold quantumClock recoveredClock Qm
  congr 1
  funext k
  congr 1
  unfold S05.positiveCount
  congr 1
  have per : ∀ {n j : ℕ} {x : PinchDisk S05.D}, rawCut 2 d g n = some x → Vd j g →
      Nd d '' bornRegion d0 g (rationalPoint j) = bornRegion d g (rationalPoint n) → Pk j (d, g) = x.perimeter := fun {n j x} hx hv e => by
    obtain ⟨θ, hθ⟩ := cut_rep hd hg hx hv e
    have C := hC n x hx
    show Tm (chg 2 hWin (Rk j g) (Kf d)) = _
    rw [hθ, Tm_eq C.good, ← C.len]; exact (raw_per hx).symm
  have pos : ∀ {n j : ℕ} {x : PinchDisk S05.D}, rawCut 2 d g n = some x → ct (rationalPoint j) g = x.time → (x.positive = true ↔ Ps j g) :=
    fun {n j x} hx e => by
      have h1 : x.positive = decide (isPositiveBirth g x.time) := by rw [(P100.raw_iff.1 hx).2.2]; unfold P100.recd; rfl
      rw [h1]; unfold P106.Ps; rw [e]; exact decide_eq_true_iff
  have ex : ∀ n ∈ {n | ∃ c, rawCut 2 d g n = some c ∧ c.positive = true ∧ InWindow 0 s ((1 / 2 : ℝ) ^ k) (2 * (1 / 2 : ℝ) ^ k) c},
      ∃ j, j ∈ Cn k ((d, g), s) ∧ Nd d '' bornRegion d0 g (rationalPoint j) = bornRegion d g (rationalPoint n) := by
    rintro n ⟨x, hx, hp, hw⟩
    obtain ⟨j, hv, ht, e⟩ := exists_index hd hg hx
    exact ⟨j, ⟨hv, (pos hx ht).1 hp, by rw [ht]; exact hw.1, by rw [per hx hv e]; exact hw.2⟩, e⟩
  choose! f hf1 hf2 using ex
  rw [← Set.ncard_congr (fun n _ => f n) (fun n hn => hf1 n hn) (fun n n' hn hn' e => ?_) (fun j hj => ?_)]
  · have e1 := hf2 n hn
    have e2 := hf2 n' hn'
    obtain ⟨x, hx, -⟩ := hn
    obtain ⟨x', hx', -⟩ := hn'
    refine raw_one hx hx' ?_
    rw [← e1, ← e2]
    exact congrArg (fun j => Nd d '' bornRegion d0 g (rationalPoint j)) e
  · obtain ⟨hv, hp, ht, hl⟩ := hj
    obtain ⟨n, x, hx, hxt, e⟩ := of_index 2 hd hg hv
    have hn : n ∈ {n | ∃ c, rawCut 2 d g n = some c ∧ c.positive = true ∧ InWindow 0 s ((1 / 2 : ℝ) ^ k) (2 * (1 / 2 : ℝ) ^ k) c} :=
      ⟨x, hx, (pos hx hxt.symm).2 hp, by rw [hxt]; exact ht, by rw [← per hx hv e]; exact hl⟩
    exact ⟨n, hn, index_one hd hg (hf1 n hn).1 hv ((hf2 n hn).trans e.symm)⟩

end CriticalFK.P472
