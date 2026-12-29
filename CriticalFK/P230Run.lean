import CriticalFK.P230Field
import CriticalFK.P230Count
import CriticalFK.P230Clock

/-! P230: if the sizes of the positive cuts obey the law of large numbers for ALL small sizes at
every raw time, then the run of the shifted field is the run of the field, rescaled. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P230
open S05

variable {a : ℝ} {d d' : MarkedD} {g : Geometry} {n : ℕ}

/-- Indices of the positive cuts. -/
def posi (d : MarkedD) (g : Geometry) : Set ℕ :=
  {n | ∃ c, rawCut 2 d g n = some c ∧ c.positive = true}

/-- Raw birth time. -/
def rawT (d : MarkedD) (g : Geometry) (n : ℕ) : ℝ≥0 := (birthTime d g (rationalPoint n)).toNNReal

theorem raw_fields {c : PinchDisk S05.D} (h : rawCut 2 d g n = some c) :
    P100.Cuts d g (rationalPoint n) ∧ c.time = rawT d g n ∧ c.perimeter = size d g n := by
  obtain ⟨h1, -, rfl⟩ := P100.raw_iff.1 h
  exact ⟨h1, rfl, rfl⟩

theorem posi_cuts (h : n ∈ posi d g) : P100.Cuts d g (rationalPoint n) := by
  obtain ⟨c, hc, -⟩ := h
  exact (raw_fields hc).1

theorem positiveCount_eq (s : ℝ≥0) (ε : ℝ) : S05.positiveCount (rawCut 2 d g) 0 s ε =
    cnt (size d g) (born (posi d g) (rawT d g) s) ε := by
  unfold S05.positiveCount cnt born posi InWindow
  congr 2
  ext n
  constructor
  · rintro ⟨c, hc, hp, h1, h2⟩
    obtain ⟨-, e1, e2⟩ := raw_fields hc
    exact ⟨⟨⟨c, hc, hp⟩, e1 ▸ h1⟩, e2 ▸ h2⟩
  · rintro ⟨⟨⟨c, hc, hp⟩, h1⟩, h2⟩
    obtain ⟨-, e1, e2⟩ := raw_fields hc
    exact ⟨c, hc, hp, by rw [e1]; exact h1, by rw [e2]; exact h2⟩

theorem clock_eq (s : ℝ≥0) :
    quantumClock 2 d g s = recov (size d g) (born (posi d g) (rawT d g) s) := by
  unfold quantumClock recoveredClock recov
  simp only [positiveCount_eq]

/-- The clock is the limit along all sizes, at every raw time. -/
def Key (d : MarkedD) (g : Geometry) : Prop := ∀ s, Tendsto
  (fun ε => 2 * ε * cnt (size d g) (born (posi d g) (rawT d g) s) ε) (𝓝[>] 0)
    (𝓝 (quantumClock 2 d g s))

theorem shift_shift_neg {U : IGBlueprint.Window} (h : IGBlueprint.Fld U) (c : ℝ) :
    IGBlueprint.shift (IGBlueprint.shift h c) (-c) = h := by
  rw [P130.shift_shift, add_neg_cancel, P130.shift_zero]

theorem Shifted.symm (h : Shifted a d d') : Shifted (-a) d' d :=
  ⟨by rw [h.field, shift_shift_neg], h.src.symm, h.tgt.symm⟩

theorem Shifted.raw (h : Shifted a d d') {c : PinchDisk S05.D} (hc : rawCut 2 d g n = some c) :
    ∃ c', rawCut 2 d' g n = some c' ∧ c'.time = c.time ∧ c'.side = c.side ∧
      c'.positive = c.positive ∧ c'.chart = c.chart := by
  obtain ⟨h1, h2, rfl⟩ := P100.raw_iff.1 hc
  obtain ⟨-, e2, e3, e4, -⟩ := h.geom g
  refine ⟨_, P100.raw_iff.2 ⟨(h.cuts _).2 h1, by rw [e3]; exact h2, rfl⟩, ?_, ?_, ?_, ?_⟩
  · show (birthTime d' g _).toNNReal = (birthTime d g _).toNNReal
    rw [e2]
  · show birthSide d' g _ = birthSide d g _
    rw [e4]
  · show decide (isPositiveBirth g (birthTime d' g _).toNNReal) =
      decide (isPositiveBirth g (birthTime d g _).toNNReal)
    rw [e2]
  · show componentChart (bornRegion d' g _) = componentChart (bornRegion d g _)
    rw [e3]

theorem Shifted.posi_eq (h : Shifted a d d') : posi d' g = posi d g := by
  ext n
  constructor
  · rintro ⟨c, hc, hp⟩
    obtain ⟨c', h1, -, -, h2, -⟩ := h.symm.raw hc
    exact ⟨c', h1, h2.trans hp⟩
  · rintro ⟨c, hc, hp⟩
    obtain ⟨c', h1, -, -, h2, -⟩ := h.raw hc
    exact ⟨c', h1, h2.trans hp⟩

theorem Shifted.rawT_eq (h : Shifted a d d') : rawT d' g = rawT d g := by
  funext n; unfold rawT; rw [(h.geom g).2.1]

theorem Shifted.cnt_eq (h : Shifted a d d') (hd : P112.Marks d) (hg : P100.Fair g) (s : ℝ≥0)
    (ε : ℝ) : cnt (P230.size d' g) (born (posi d' g) (rawT d' g) s) ε =
      cnt (fun n => Real.exp a * P230.size d g n) (born (posi d g) (rawT d g) s) ε := by
  rw [h.posi_eq, h.rawT_eq]
  unfold cnt
  congr 2
  ext n
  refine and_congr_right fun hn => ?_
  rw [h.size hd hg (posi_cuts hn.1)]

theorem Shifted.key (h : Shifted a d d') (hd : P112.Marks d) (hg : P100.Fair g) (hk : Key d g)
    (s : ℝ≥0) : Tendsto (fun ε => 2 * ε *
      cnt (P230.size d' g) (born (posi d' g) (rawT d' g) s) ε) (𝓝[>] 0)
        (𝓝 (Real.exp a * quantumClock 2 d g s)) := by
  simp only [h.cnt_eq hd hg]
  exact scaled_tendsto (Real.exp_pos a) (hk s)

/-- **The clock of the shifted field.** -/
theorem Shifted.clock (h : Shifted a d d') (hd : P112.Marks d) (hg : P100.Fair g) (hk : Key d g)
    (s : ℝ≥0) : quantumClock 2 d' g s = fac a * quantumClock 2 d g s := by
  rw [fac_coe, clock_eq]
  exact recov_eq (h.key hd hg hk s)

theorem Shifted.key' (h : Shifted a d d') (hd : P112.Marks d) (hg : P100.Fair g) (hk : Key d g) :
    Key d' g := fun s => by
  rw [h.clock hd hg hk, fac_coe]; exact h.key hd hg hk s

/-! ### The run -/

theorem complete_of {b : ℝ≥0} (hb : 0 < b)
    (H : ∀ s, quantumClock 2 d' g s = b * quantumClock 2 d g s) (t : ℝ≥0) :
    completeAt 2 d' g (b * t) = completeAt 2 d g t := by
  unfold completeAt
  congr 1
  ext s
  simp only [mem_ofPred_eq, H, NNReal.coe_mul]
  exact mul_lt_mul_iff_right₀ (NNReal.coe_pos.2 hb)

theorem duration_of {b : ℝ≥0} (H : ∀ s, quantumClock 2 d' g s = b * quantumClock 2 d g s) :
    duration 2 d' g = b * duration 2 d g := by
  unfold duration
  rw [ENNReal.mul_iSup]
  refine iSup_congr fun s => ?_
  rw [H, ENNReal.ofReal_mul (NNReal.coe_nonneg b), ENNReal.ofReal_coe_nnreal]

theorem cadlag_mul {z : ℝ≥0 → Split} (h : IsCadlag z) {b : ℝ≥0} (hb : 0 < b) (c : ℝ) :
    IsCadlag fun t => c • z (b * t) := by
  have hm : ∀ x, ContinuousAt (fun t : ℝ≥0 => b * t) x := fun x =>
    (continuous_const.mul continuous_id).continuousAt
  constructor
  · intro x
    refine ContinuousWithinAt.const_smul ?_ c
    exact (h.isRightContinuous (b * x)).comp (hm x).continuousWithinAt
      fun t ht => mul_lt_mul_of_pos_left ht hb
  · intro x
    obtain ⟨l, hl⟩ := h.tendsto_nhdsLT (b * x)
    refine ⟨c • l, (hl.comp ?_).const_smul c⟩
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((hm x).tendsto.mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [self_mem_nhdsWithin] with s hs using mul_lt_mul_of_pos_left hs hb

/-- Positive rescaling preserves almost-every-time agreement. -/
theorem scaled_version {z : ℝ≥0 → Split} {Z : LengthPath}
    (h : ∀ᵐ t : ℝ, 0 < t → Z.val t.toNNReal = z t.toNNReal)
    {b : ℝ≥0} (hb : 0 < b) (c : ℝ) :
    ∀ᵐ t : ℝ, 0 < t → c • Z.val (b * t.toNNReal) = c • z (b * t.toNNReal) := by
  have hm : Measure.QuasiMeasurePreserving (fun t : ℝ => (b : ℝ) * t) volume volume := by
    refine ⟨measurable_const_mul _, ?_⟩
    rw [Real.map_volume_mul_left (NNReal.coe_ne_zero.2 hb.ne')]
    exact Measure.smul_absolutelyContinuous
  filter_upwards [hm.ae h] with t ht ht0
  have e : ((b : ℝ) * t).toNNReal = b * t.toNNReal := by
    rw [Real.toNNReal_mul (NNReal.coe_nonneg b), Real.toNNReal_coe]
  simpa only [e] using congrArg (fun x : Split => c • x)
    (ht (mul_pos (NNReal.coe_pos.2 hb) ht0))

theorem lengths_of {b : ℝ≥0} (hb : 0 < b)
    (H : ∀ s, quantumClock 2 d' g s = b * quantumClock 2 d g s)
    (hs : ∀ s, splitAt 2 d' g s = (b : ℝ) • splitAt 2 d g s) (t : ℝ≥0) :
    (lengthReadout 2 d' g).val (b * t) = (b : ℝ) • (lengthReadout 2 d g).val t := by
  set z : ℝ≥0 → Split := fun t => if (t : ℝ≥0∞) < duration 2 d g then
    splitAt 2 d g (completeAt 2 d g t) else 0 with hz
  set z' : ℝ≥0 → Split := fun t => if (t : ℝ≥0∞) < duration 2 d' g then
    splitAt 2 d' g (completeAt 2 d' g t) else 0 with hz'
  have e : ∀ t, z' (b * t) = (b : ℝ) • z t := by
    intro t
    have h1 : ((b * t : ℝ≥0) : ℝ≥0∞) < duration 2 d' g ↔ (t : ℝ≥0∞) < duration 2 d g := by
      rw [duration_of H, ENNReal.coe_mul]
      exact ENNReal.mul_lt_mul_iff_right (by exact_mod_cast hb.ne') ENNReal.coe_ne_top
    simp only [hz, hz', h1, complete_of hb H]
    split_ifs
    · exact hs _
    · rw [smul_zero]
  have e' : z' = fun t => (b : ℝ) • z (b⁻¹ * t) := by
    funext t
    rw [← e, mul_inv_cancel_left₀ hb.ne']
  have e'' : z = fun t => (b : ℝ)⁻¹ • z' (b * t) := by
    funext t
    rw [e, smul_smul, inv_mul_cancel₀ (NNReal.coe_pos.2 hb).ne', one_smul]
  by_cases h : ∃ Z : LengthPath, ∀ᵐ t : ℝ, 0 < t → Z.val t.toNNReal = z t.toNNReal
  · obtain ⟨Z, hZ⟩ := h
    let Z' : LengthPath := ⟨fun t => (b : ℝ) • Z.val (b⁻¹ * t),
      cadlag_mul Z.2 (inv_pos.2 hb) _⟩
    have hZ' : ∀ᵐ t : ℝ, 0 < t → Z'.val t.toNNReal = z' t.toNNReal := by
      filter_upwards [scaled_version hZ (inv_pos.2 hb) (b : ℝ)] with t ht ht0
      exact (ht ht0).trans (congrFun e' t.toNNReal).symm
    have hp : lengthReadout 2 d g = Z :=
      (lengthReadout_two d g).trans (pathReadout_of hZ)
    have hp' : lengthReadout 2 d' g = Z' :=
      (lengthReadout_two d' g).trans (pathReadout_of hZ')
    rw [hp, hp']
    dsimp only [Z']
    rw [inv_mul_cancel_left₀ hb.ne']
  · have h' : ¬ ∃ Z : LengthPath, ∀ᵐ t : ℝ, 0 < t → Z.val t.toNNReal = z' t.toNNReal := by
      rintro ⟨Z, hZ⟩
      apply h
      refine ⟨⟨fun t => (b : ℝ)⁻¹ • Z.val (b * t), cadlag_mul Z.2 hb _⟩, ?_⟩
      filter_upwards [scaled_version hZ hb (b : ℝ)⁻¹] with t ht ht0
      exact (ht ht0).trans (congrFun e'' t.toNNReal).symm
    rw [lengthReadout_two, lengthReadout_two]
    change ¬ ∃ Z : LengthPath, ∀ᵐ u : ℝ, 0 < u →
      Z.val u.toNNReal = rawSplit 2 d g u.toNNReal at h
    change ¬ ∃ Z : LengthPath, ∀ᵐ u : ℝ, 0 < u →
      Z.val u.toNNReal = rawSplit 2 d' g u.toNNReal at h'
    unfold pathReadout
    rw [dite_eq_right h, dite_eq_right h']
    exact (smul_zero _).symm

/-- Everything which the later statements read from the two runs. -/
structure RunScaled (b : ℝ≥0) (B B' : S07.CriticalBranch) : Prop where
  path : Rescaled b (S07.branchPath B) (S07.branchPath B')
  trunk : ∀ t, B'.exploration.geometry.trunk (b * t) = B.exploration.geometry.trunk t
  complete : ∀ t, B'.exploration.geometry.complete (b * t) = B.exploration.geometry.complete t
  full : B'.exploration.geometry.full = B.exploration.geometry.full
  remaining : ∀ t X, B.exploration.remaining t = some X →
    ∃ X', B'.exploration.remaining (b * t) = some X' ∧ X'.chart = X.chart ∧
      X'.source = X.source ∧ X'.target = X.target
  remaining' : ∀ t X', B'.exploration.remaining (b * t) = some X' →
    ∃ X, B.exploration.remaining t = some X
  offspring : ∀ n c, B.exploration.offspring n = some c →
    ∃ c', B'.exploration.offspring n = some c' ∧ c'.time = b * c.time ∧ c'.side = c.side ∧
      c'.positive = c.positive ∧ c'.chart = c.chart
  offspring' : ∀ n c', B'.exploration.offspring n = some c' →
    ∃ c, B.exploration.offspring n = some c ∧ c'.time = b * c.time ∧ c'.side = c.side ∧
      c'.positive = c.positive ∧ c'.chart = c.chart

theorem Shifted.run (h : Shifted a d d') (hd : P112.Marks d) (hg : P100.Fair g) (hk : Key d g) :
    RunScaled (fac a) (S07.cutReadout 2 (d, g)) (S07.cutReadout 2 (d', g)) := by
  have H := h.clock hd hg hk
  have hb := fac_pos a
  have hT : ∀ s, (quantumClock 2 d' g s).toNNReal = fac a * (quantumClock 2 d g s).toNNReal := by
    intro s; rw [H, Real.toNNReal_mul (NNReal.coe_nonneg _), Real.toNNReal_coe]
  have hdur : ∀ t : ℝ≥0, ((fac a * t : ℝ≥0) : ℝ≥0∞) < duration 2 d' g ↔
      (t : ℝ≥0∞) < duration 2 d g := by
    intro t
    rw [duration_of H, ENNReal.coe_mul]
    exact ENNReal.mul_lt_mul_iff_right (by exact_mod_cast hb.ne') ENNReal.coe_ne_top
  refine ⟨⟨duration_of H, lengths_of hb H (h.split hd hg)⟩, ?_, complete_of hb H,
    show parentTrace d' g = parentTrace d g by rw [h.trace],
    ?_, ?_, ?_, ?_⟩
  · intro t
    show parentTrace d' g (completeAt 2 d' g _) = parentTrace d g (completeAt 2 d g t)
    rw [h.trace, complete_of hb H]
  · intro t X hX
    change (if (t : ℝ≥0∞) < duration 2 d g then some (stateAt 2 d g (completeAt 2 d g t))
      else none) = some X at hX
    split_ifs at hX with ht
    obtain rfl := Option.some.inj hX
    refine ⟨stateAt 2 d' g (completeAt 2 d' g (fac a * t)), ?_, ?_⟩
    · show (if _ then _ else _) = _
      rw [ite_eq_left ((hdur t).2 ht)]
    · rw [complete_of hb H]
      obtain ⟨h1, h2, h3, -⟩ := h.state hd hg (completeAt 2 d g t)
      exact ⟨h1, h2, h3⟩
  · intro t X hX
    change (if ((fac a * t : ℝ≥0) : ℝ≥0∞) < duration 2 d' g then _ else none) = some X at hX
    split_ifs at hX with ht
    refine ⟨stateAt 2 d g (completeAt 2 d g t), ?_⟩
    show (if _ then _ else _) = _
    rw [ite_eq_left ((hdur t).1 ht)]
  · intro n c hc
    change (rawCut 2 d g n).map (pinchChild 2 d g) = some c at hc
    obtain ⟨c₀, hc₀, rfl⟩ := Option.map_eq_some_iff.1 hc
    obtain ⟨c', h1, h2, h3, h4, h5⟩ := h.raw hc₀
    refine ⟨pinchChild 2 d' g c', ?_, ?_, h3, h4, h5⟩
    · show (rawCut 2 d' g n).map _ = _
      rw [h1]; rfl
    · show (quantumClock 2 d' g c'.time).toNNReal = fac a * (quantumClock 2 d g c₀.time).toNNReal
      rw [h2, hT]
  · intro n c hc
    change (rawCut 2 d' g n).map (pinchChild 2 d' g) = some c at hc
    obtain ⟨c₀, hc₀, rfl⟩ := Option.map_eq_some_iff.1 hc
    obtain ⟨c', h1, h2, h3, h4, h5⟩ := h.symm.raw hc₀
    refine ⟨pinchChild 2 d g c', ?_, ?_, h3.symm, h4.symm, h5.symm⟩
    · show (rawCut 2 d g n).map _ = _
      rw [h1]; rfl
    · show (quantumClock 2 d' g c₀.time).toNNReal = fac a * (quantumClock 2 d g c'.time).toNNReal
      rw [h2, hT]

end CriticalFK.P230
