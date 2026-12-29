import CriticalFK.P229Root
import CriticalFK.P230Readout
import CriticalFK.P88Fields
import MoT.S08JH

/-! P229: the almost sure facts of one caller branch which the comparison uses; they are
transferred from perimeter one to any perimeter. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P229
open S07 S11
open P100 (state)
open P230 (Shifted fac fac_pos fac_coe resc rawT size posi qT)

/-! ### The intrinsic boundary measure and constants -/

theorem half_shift (h : HField) (a : ℝ) :
    S04.halfLength 2 (shift h a) = ENNReal.ofReal (Real.exp a) • S04.halfLength 2 h := by
  unfold S04.halfLength S04.boundaryInitial
  rw [ite_eq_left rfl, ite_eq_left rfl, P99.critical_shift, smul_comm]

theorem reconstructed_shift (g : S04.DiskAut) (h : S04.DiskField) (a : ℝ) :
    S04.reconstructedBoundary 2 g (shift h a) =
      ENNReal.ofReal (Real.exp a) • S04.reconstructedBoundary 2 g h := by
  have hc : Measurable fun x : ℝ => S04.cayley (x : ℂ) :=
    P88.measurable_cayley.comp Complex.measurable_ofReal
  unfold S04.reconstructedBoundary S04.diskChartBoundary S04.autField
  rw [MoT.S08J.chg_shift (P88.conf_aut g), MoT.S08J.chg_shift P88.conf_cayley, half_shift,
    Measure.map_smul _ hc.aemeasurable,
    Measure.map_smul _ (P88.measurable_autMap g).aemeasurable]

theorem intr_ae {D : S04.DiskState} (h : P231.Intr D) : ∀ᵐ g ∂S04.automorphismLaw,
    S04.reconstructedBoundary 2 g (S05.unitField 2 D) = (D.2.2 : Measure ℂ) := by
  obtain ⟨⟨h1, h2⟩, h3⟩ := P88.intrinsic_to le_rfl h.mem
  filter_upwards [P88.ae_reading h1.1, h2] with g a b
  rw [← P88.reading_raw b, a, ← h3, h.eq]

theorem unit_resc (a : ℝ) (D : S04.DiskState) :
    S05.unitField 2 (resc a D) = shift (S05.unitField 2 D) a := by
  unfold S05.unitField
  exact MoT.S08J.chg_shift P104.conf_strip _ _

theorem intr_resc {D : S04.DiskState} (h : P231.Intr D) (a : ℝ) : P231.Intr (resc a D) := by
  have e : ((resc a D).2.2 : Measure ℂ) = ENNReal.ofReal (Real.exp a) • (D.2.2 : Measure ℂ) :=
    FiniteMeasure.toMeasure_smul _ _
  obtain ⟨h1, h2⟩ := P88.value_eq (γ := 2) (h := S05.unitField 2 (resc a D))
    (ν := ((resc a D).2.2 : Measure ℂ)) (by
      filter_upwards [intr_ae h] with g hg
      rw [unit_resc, reconstructed_shift, hg, e])
  refine ⟨⟨h1, by rw [h2]; infer_instance, ?_⟩, h2⟩
  rw [h2, e, Measure.smul_apply, h.circle, smul_zero]

/-! ### One caller branch -/

/-- What the comparison uses of one branch. -/
structure Able (d : S05.MarkedD) (g : S05.Geometry) : Prop where
  marks : P112.Marks d
  fin : P100.Fine2 g
  key : P230.Key d g
  late : ∀ m, P112.Marks m → P230.Late m g
  matched : MatchedJumps (cutReadout 2 (d, g))
  uniform : ∀ T : ℝ≥0, (T : ℝ≥0∞) < S05.duration 2 d g →
    UniformClock (branchPath (cutReadout 2 (d, g))) T
  cuts : P231.AllIntr d g
  post : ∀ᵐ t : ℝ, ((t.toNNReal : ℝ≥0) : ℝ≥0∞) < S05.duration 2 d g →
    P231.Intr (state 2 d g (S05.completeAt 2 d g t.toNNReal)).1.1
  lengths : ∀ᵐ t : ℝ, 0 < t → ((t.toNNReal : ℝ≥0) : ℝ≥0∞) < S05.duration 2 d g →
    (S05.pinchRun 2 d g).lengths.val t.toNNReal =
      S05.splitAt 2 d g (S05.completeAt 2 d g t.toNNReal)

theorem able_of {p : CutSample} (h : Fine ClockReadout p) (k : Solid p) : Able p.1 p.2 := by
  refine ⟨h.good.marks, k.fin, h.good.key, k.late, h.matched, h.path.1, k.cuts, k.post, ?_⟩
  filter_upwards [k.lengths] with t ht ht0 hs
  exact (ht ht0).trans (ite_eq_left hs)

variable {a : ℝ} {d d' : S05.MarkedD} {g : S05.Geometry}

theorem matched_shift (h : P230.Good d g) (hM : MatchedJumps (cutReadout 2 (d, g)))
    (s : Shifted a d d') : MatchedJumps (cutReadout 2 (d', g)) := by
  have r := h.run s
  have hb := fac_pos a
  have hb' : (0 : ℝ) < fac a := hb
  have hj : ∀ (t : ℝ≥0) (i : S07.Side), IsJump (branchPath (cutReadout 2 (d', g))) (fac a * t, i) ↔
      IsJump (branchPath (cutReadout 2 (d, g))) (t, i) := fun t i => by
    unfold IsJump
    dsimp only
    rw [r.path.lt_life hb, r.path.jump hb, mul_pos_iff_of_pos_left hb, mul_ne_zero_iff_left hb'.ne']
  have hsz : ∀ n c c', (cutReadout 2 (d, g)).exploration.offspring n = some c →
      (cutReadout 2 (d', g)).exploration.offspring n = some c' →
        c'.perimeter = (fac a : ℝ) * c.perimeter := by
    intro n c c' hc hc'
    change (S05.rawCut 2 d g n).map (S05.pinchChild 2 d g) = some c at hc
    change (S05.rawCut 2 d' g n).map (S05.pinchChild 2 d' g) = some c' at hc'
    obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 hc
    obtain ⟨x', hx', rfl⟩ := Option.map_eq_some_iff.1 hc'
    show x'.perimeter = _ * x.perimeter
    rw [(P230.raw_fields hx).2.2, (P230.raw_fields hx').2.2, fac_coe]
    exact s.size h.marks h.fair (P230.raw_fields hx).1
  refine ⟨fun n c' hc' => ?_, fun j hjj => ?_⟩
  · obtain ⟨c, hc, h1, h2, h3, -⟩ := r.offspring' n c' hc'
    obtain ⟨i, a1, a2, a3, a4⟩ := hM.1 n c hc
    refine ⟨i, a1.trans h2.symm, ?_, ?_, ?_⟩
    · rw [h1]; exact (hj _ _).2 a2
    · rw [h1, r.path.jump hb, hsz n c c' hc hc', a3, abs_mul, abs_of_pos hb']
    · rw [h3, a4, h1, r.path.jump hb, mul_pos_iff_of_pos_left hb']
  · obtain ⟨t, i⟩ := j
    have e : fac a * ((fac a)⁻¹ * t) = t := mul_inv_cancel_left₀ hb.ne' t
    rw [← e] at hjj ⊢
    obtain ⟨n, ⟨c, hc, h1, h2⟩, hu⟩ := hM.2 _ ((hj _ _).1 hjj)
    obtain ⟨c', hc', b1, b2, -⟩ := r.offspring n c hc
    refine ⟨n, ⟨c', hc', by rw [b1, h1], b2.trans h2⟩, ?_⟩
    rintro m ⟨x, hx, k1, k2⟩
    obtain ⟨y, hy, l1, l2, -⟩ := r.offspring' m x hx
    refine hu m ⟨y, hy, ?_, l2.symm.trans k2⟩
    exact mul_left_cancel₀ hb.ne' (l1.symm.trans k1)

theorem Able.shift (A : Able d g) (s : Shifted a d d') : Able d' g := by
  have G : P230.Good d g := ⟨A.marks, A.fin.fair, A.key⟩
  have G' := G.shift s
  have r := G.run s
  have hb := fac_pos a
  have e : ∀ t, fac a * ((fac a)⁻¹ * t) = t := mul_inv_cancel_left₀ hb.ne'
  have hdur : ∀ t : ℝ≥0, ((fac a * t : ℝ≥0) : ℝ≥0∞) < S05.duration 2 d' g ↔
      (t : ℝ≥0∞) < S05.duration 2 d g := r.path.lt_life hb
  have hcomp : ∀ t, S05.completeAt 2 d' g (fac a * t) = S05.completeAt 2 d g t := r.complete
  refine ⟨G'.marks, A.fin, G'.key, A.late, matched_shift G A.matched s, fun T hT => ?_, ?_, ?_, ?_⟩
  · rw [← e T] at hT ⊢
    exact r.path.clock hb (A.uniform _ ((hdur _).1 hT))
  · intro n c hc
    obtain ⟨c', h1, -⟩ := s.symm.raw hc
    have h2 := A.cuts n c' h1
    have hC := (P230.raw_fields h1).1
    have e1 : c.disk.1 = S05.pulledDisk 2 d'.1.1
        (S05.componentChart (S05.bornRegion d' g (S05.rationalPoint n))) := by
      obtain ⟨-, -, rfl⟩ := P100.raw_iff.1 hc; rfl
    have e2 : c'.disk.1 = S05.pulledDisk 2 d.1.1
        (S05.componentChart (S05.bornRegion d g (S05.rationalPoint n))) := by
      obtain ⟨-, -, rfl⟩ := P100.raw_iff.1 h1; rfl
    rw [e1, (s.geom g).2.2.1, s.pulled (P100.Cht.conf (hC.chart A.marks A.fin.fair) hC.sub), ← e2]
    exact intr_resc h2 a
  · have hq : ∀ᵐ t : ℝ, (((((fac a : ℝ)⁻¹ * t).toNNReal : ℝ≥0) : ℝ≥0∞) < S05.duration 2 d g →
        P231.Intr (state 2 d g (S05.completeAt 2 d g ((fac a : ℝ)⁻¹ * t).toNNReal)).1.1) := by
      have hne : ((fac a : ℝ))⁻¹ ≠ 0 := inv_ne_zero (NNReal.coe_ne_zero.2 hb.ne')
      have hm : Measure.QuasiMeasurePreserving (fun t : ℝ => (fac a : ℝ)⁻¹ * t) volume volume := by
        refine ⟨measurable_const_mul _, ?_⟩
        rw [Real.map_volume_mul_left hne]
        exact Measure.smul_absolutelyContinuous
      exact hm.ae A.post
    filter_upwards [hq] with t ht hs
    have e3 : t.toNNReal = fac a * ((fac a : ℝ)⁻¹ * t).toNNReal := by
      rw [Real.toNNReal_mul (inv_nonneg.2 (NNReal.coe_nonneg _)), ← NNReal.coe_inv,
        Real.toNNReal_coe, e]
    rw [e3] at hs ⊢
    rw [hcomp]
    have h1 := ht ((hdur _).1 hs)
    show P231.Intr (S05.pulledDisk 2 d'.1.1 (S05.componentChart (S05.targetComponent d' g _)))
    rw [(s.geom g).1, s.pulled (P230.target_conf A.marks A.fin.fair _)]
    exact intr_resc h1 a
  · have hm : Measure.QuasiMeasurePreserving (fun t : ℝ => (fac a : ℝ)⁻¹ * t) volume volume := by
      refine ⟨measurable_const_mul _, ?_⟩
      rw [Real.map_volume_mul_left (inv_ne_zero (NNReal.coe_ne_zero.2 hb.ne'))]
      exact Measure.smul_absolutelyContinuous
    filter_upwards [hm.ae A.lengths] with t ht ht0 hs
    have e3 : t.toNNReal = fac a * ((fac a : ℝ)⁻¹ * t).toNNReal := by
      rw [Real.toNNReal_mul (inv_nonneg.2 (NNReal.coe_nonneg _)), ← NNReal.coe_inv,
        Real.toNNReal_coe, e]
    rw [e3] at hs ⊢
    have h1 := r.path.2 (((fac a : ℝ)⁻¹ * t).toNNReal)
    change (S05.pinchRun 2 d' g).lengths.val _ = _ • (S05.pinchRun 2 d g).lengths.val _ at h1
    rw [h1, ht (mul_pos (inv_pos.2 (NNReal.coe_pos.2 hb)) ht0) ((hdur _).1 hs),
      hcomp, s.split A.marks A.fin.fair]

end CriticalFK.P229
