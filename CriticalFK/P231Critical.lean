import CriticalFK.P100Same
import CriticalFK.P100Move
import CriticalFK.P88Fields

/-! P231: two corresponding critical parents have the same cuts and the same clock. In place of
the regularity set of P100 (γ < 2) the boundary measure of every cut disk is the intrinsic one;
this is a root-invariant property, hence the critical disk laws give it for every cut disk. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology MoT
open scoped ENNReal NNReal
namespace CriticalFK.P231
open S05
open S04 (DiskAut autMap autInv intrinsicGood intrinsicDiskBoundary)
open P100 (Cov Scaled Fine2 Cuts Fair)

/-- The boundary measure of the disk is the intrinsic one of its field. -/
structure Intr (D : S04.DiskState) : Prop where
  mem : unitField 2 D ∈ intrinsicGood 2
  eq : intrinsicDiskBoundary 2 (unitField 2 D) = (D.2.2 : Measure ℂ)

theorem Intr.circle {D : S04.DiskState} (h : Intr D) : (D.2.2 : Measure ℂ) S04.boundaryCircleᶜ = 0 := by
  rw [← h.eq]; exact h.mem.2.2

theorem Intr.boundary {D D' : S04.DiskState} (h : Intr D) (h' : Intr D') {θ : DiskAut}
    (e : unitField 2 D' = chg 2 IGBlueprint.dWin (autMap θ) (unitField 2 D)) :
    (D.2.2 : Measure ℂ) = (D'.2.2 : Measure ℂ).map (autMap θ) := by
  have h1 := ((P88.intrinsic_clauses le_rfl).2.2 _ h.mem θ).2
  have e' : unitField 2 D' = S04.autField 2 θ (unitField 2 D) := e
  rw [← e', h'.eq, h.eq] at h1
  rw [h1, Measure.map_map (P88.measurable_autMap θ) (P88.measurable_autInv θ)]
  symm
  refine (Measure.map_congr ?_).trans Measure.map_id
  have h2 : ∀ᵐ z ∂(D.2.2 : Measure ℂ), z ∈ S04.boundaryCircle := by
    rw [ae_iff]; exact h.circle
  exact h2.mono fun z hz => P88.autMap_autInv θ (le_of_eq (show ‖z‖ = 1 from hz))

theorem Intr.mass {D D' : S04.DiskState} (h : Intr D) (h' : Intr D') {θ : DiskAut}
    (e : unitField 2 D' = chg 2 IGBlueprint.dWin (autMap θ) (unitField 2 D)) :
    (D.2.2 : Measure ℂ) univ = (D'.2.2 : Measure ℂ) univ := by
  rw [h.boundary h' e, Measure.map_apply (P88.measurable_autMap θ) MeasurableSet.univ, preimage_univ]

/-- Every cut disk has its intrinsic boundary measure. -/
def AllIntr (d : MarkedD) (g : Geometry) : Prop := ∀ n c, rawCut 2 d g n = some c → Intr c.disk.1

variable {A : DiskAut} {c : ℝ≥0} {d d' : MarkedD} {g g' : Geometry}

/-- Corresponding critical parents. -/
structure Twin (A : DiskAut) (c : ℝ≥0) (d d' : MarkedD) (g g' : Geometry) : Prop where
  cov : Cov 2 A c d d'
  scl : Scaled c g g'
  fin : Fine2 g
  fin' : Fine2 g'
  good : AllIntr d g
  good' : AllIntr d' g'

/-- Corresponding cuts, with the automorphism between their charts. -/
structure Pair (A : DiskAut) (c : ℝ≥0) (d d' : MarkedD) (g g' : Geometry) (x x' : PinchDisk S05.D) : Prop where
  time : x.time = c * x'.time
  side : x.side = x'.side
  positive : x.positive = x'.positive
  perimeter : x.perimeter = x'.perimeter
  chart : ∃ θ : DiskAut, (∀ z : ℂ, ‖z‖ ≤ 1 → x.chart (autMap θ z) = autMap A (x'.chart z)) ∧
    unitField 2 x'.disk.1 = chg 2 IGBlueprint.dWin (autMap θ) (unitField 2 x.disk.1) ∧
    autMap θ (incomingPrime d' g' x') = incomingPrime d g x
  prime : ‖incomingPrime d' g' x'‖ = 1

theorem scaled_one (g : Geometry) : Scaled 1 g g where
  pos := one_pos
  full s := by simp
  driver s := by simp
  force s := by simp
  exc s e := by simp

/-- The side is the same at all points of a cut region, for any marks. -/
theorem side_same' {q p : ℂ} (hd : P112.Marks d) (hG : Fine2 g) (hq : Cuts d g q)
    (hp : p ∈ bornRegion d g q) : birthSide d g p = birthSide d g q := by
  obtain ⟨T, k⟩ := P100.cov_flat 2 hd 0
  have e1 : ((Real.exp 0 ^ 2).toNNReal : ℝ≥0) = 1 := by simp
  rw [e1] at k
  have s := scaled_one g
  have hf := hG.fair
  have hpD : p ∈ IGBlueprint.D := P100.region_sub _ _ _ hp
  set q0 := autMap (P88.autI T) q with hq0
  set p0 := autMap (P88.autI T) p with hp0
  have eq0 : autMap T q0 = q := P100.aut_right T (P100.mem_D.1 hq.1).le
  have ep0 : autMap T p0 = p := P100.aut_right T (P100.mem_D.1 hpD).le
  have hD0 : q0 ∈ IGBlueprint.D := P100.aut_ball _ hq.1
  have hE0 : p0 ∈ IGBlueprint.D := P100.aut_ball _ hpD
  have hc0 := (k.cuts s hf hD0).1 (by rw [eq0]; exact hq)
  have hr : p0 ∈ bornRegion (fieldParent (P110.tra 2 0 (P100.flat 2 d))) g q0 := by
    have h1 := k.region s hf hD0
    rw [eq0] at h1
    rw [h1, ← ep0] at hp
    exact (P100.mem_aut (P100.region_sub _ _ _) hE0).1 hp
  have hcp := hc0.of_mem k.marks' hf hr
  rw [← eq0, ← ep0, k.side s hG hG hD0 (hc0.cut k.marks' hf).pos,
    k.side s hG hG hE0 (hcp.cut k.marks' hf).pos]
  exact P100.side_same hG hc0 hr

open scoped Classical in
/-- **The partner of a cut**, critical case. -/
theorem Twin.partner (r : Twin A c d d' g g') {n : ℕ} {x : PinchDisk S05.D}
    (hx : rawCut 2 d g n = some x) : ∃ n' x', rawCut 2 d' g' n' = some x' ∧
      autMap A '' bornRegion d' g' (rationalPoint n') = bornRegion d g (rationalPoint n) ∧
        Pair A c d d' g g' x x' := by
  have k := r.cov
  have s := r.scl
  have hf := r.fin.fair
  have hf' := r.fin'.fair
  have hgood := r.good n x hx
  obtain ⟨h1, h2, h3⟩ := P100.raw_iff.1 hx
  set q := rationalPoint n
  set q0 := autMap (P88.autI A) q with hq0
  have eq0 : autMap A q0 = q := P100.aut_right A (P100.mem_D.1 h1.1).le
  have hD0 : q0 ∈ IGBlueprint.D := P100.aut_ball _ h1.1
  have hc0 : Cuts d' g' q0 := (k.cuts s hf hD0).1 (by rw [eq0]; exact h1)
  set n' := firstProbe (bornRegion d' g' q0) with hn'
  set p' := rationalPoint n'
  have hp' : p' ∈ bornRegion d' g' q0 := hc0.probe k.marks' hf'
  have hcp : Cuts d' g' p' := hc0.of_mem k.marks' hf' hp'
  have er : bornRegion d' g' p' = bornRegion d' g' q0 := hc0.region_eq k.marks' hf' hp'
  have eb : birthTime d' g' p' = birthTime d' g' q0 := hc0.birth_eq k.marks' hf' hp'
  have hx' : rawCut 2 d' g' n' = some (P100.recd 2 d' g' p') := hc0.raw k.marks' hf' 2
  have eU : autMap A '' bornRegion d' g' p' = bornRegion d g q := by rw [er, ← k.region s hf hD0, eq0]
  have ht : (birthTime d g q).toNNReal = c * (birthTime d' g' p').toNNReal := by
    rw [eb, ← eq0, k.birth s hf hD0, ENNReal.toNNReal_mul, ENNReal.toNNReal_coe]
  have cF := h1.chart k.marks hf
  have cF' := hcp.chart k.marks' hf'
  obtain ⟨θ, hθ⟩ := P100.chart_aut A cF cF' hcp.sub eU
  have hu := P100.child_unit (γ := 2) cF h1.sub cF' hcp.sub k.field hθ
  have hgood' := r.good' n' _ hx'
  rw [h3] at hgood hx ⊢
  obtain ⟨e1, e2⟩ := P100.prime_corr k s hf hx hx' ht cF cF' hcp.sub hθ
  refine ⟨n', _, hx', eU, ht, ?_, ?_, ?_, ⟨θ, hθ, hu, e1⟩, e2⟩
  · show birthSide d g q = birthSide d' g' p'
    rw [← eq0, k.side s r.fin r.fin' hD0 (hc0.cut k.marks' hf').pos]
    exact (side_same' k.marks' r.fin' hc0 hp').symm
  · show decide (isPositiveBirth g _) = decide (isPositiveBirth g' _)
    rw [ht]
    exact decide_eq_decide.2 (P100.positive_scale s _)
  · show ENNReal.toReal _ = ENNReal.toReal _
    exact congrArg ENNReal.toReal (hgood.mass hgood' hu)

theorem Twin.onto (r : Twin A c d d' g g') {n' : ℕ} {x' : PinchDisk S05.D}
    (hx : rawCut 2 d' g' n' = some x') : ∃ n x, rawCut 2 d g n = some x ∧
      autMap A '' bornRegion d' g' (rationalPoint n') = bornRegion d g (rationalPoint n) := by
  have k := r.cov
  have hf := r.fin.fair
  obtain ⟨h1, -, -⟩ := P100.raw_iff.1 hx
  have h2 := (k.cuts r.scl hf h1.1).2 h1
  refine ⟨_, _, h2.raw k.marks hf 2, ?_⟩
  rw [h2.region_eq k.marks hf (h2.probe k.marks hf), k.region r.scl hf h1.1]

theorem Twin.back (r : Twin A c d d' g g') {n' : ℕ} {x' : PinchDisk S05.D}
    (hx' : rawCut 2 d' g' n' = some x') : ∃ n x, rawCut 2 d g n = some x ∧
      autMap A '' bornRegion d' g' (rationalPoint n') = bornRegion d g (rationalPoint n) ∧
        Pair A c d d' g g' x x' := by
  obtain ⟨n, x, hx, e⟩ := r.onto hx'
  obtain ⟨m, y, hy, e2, M⟩ := r.partner hx
  have e3 := P100.aut_image_inj A (P100.region_sub _ _ _) (P100.region_sub _ _ _) (e2.trans e.symm)
  have e4 := P100.raw_index hy hx' e3
  subst e4
  rw [hy] at hx'
  obtain rfl := Option.some.inj hx'
  exact ⟨n, x, hx, e, M⟩

theorem Twin.count (r : Twin A c d d' g g') {P P' : PinchDisk S05.D → Prop}
    (hP : ∀ x x', Pair A c d d' g g' x x' → (P x ↔ P' x')) :
    {n | ∃ x, rawCut 2 d g n = some x ∧ P x}.ncard =
      {n | ∃ x, rawCut 2 d' g' n = some x ∧ P' x}.ncard := by
  choose! i y h1 h2 h3 using fun n (x : PinchDisk S05.D) (hx : rawCut 2 d g n = some x) =>
    r.partner hx
  have key : ∀ n x, rawCut 2 d g n = some x → ∀ n₁ x₁, rawCut 2 d g n₁ = some x₁ →
      i n x = i n₁ x₁ → n = n₁ := fun n x hx n₁ x₁ hx₁ e =>
    P100.raw_index hx hx₁ (by rw [← h2 n x hx, ← h2 n₁ x₁ hx₁, e])
  refine Set.ncard_congr (fun n hn => i n hn.choose) ?_ ?_ ?_
  · intro n hn
    obtain ⟨hx, hp⟩ := hn.choose_spec
    exact ⟨_, h1 n _ hx, (hP _ _ (h3 n _ hx)).1 hp⟩
  · intro n m hn hm e
    exact key n _ hn.choose_spec.1 m _ hm.choose_spec.1 e
  · rintro n' ⟨x', hx', hp⟩
    obtain ⟨n, x, hx, e, M⟩ := r.back hx'
    have hn : ∃ x, rawCut 2 d g n = some x ∧ P x := ⟨x, hx, (hP _ _ M).2 hp⟩
    refine ⟨n, hn, ?_⟩
    have hy := hn.choose_spec.1
    exact P100.raw_index (h1 n _ hy) hx' (P100.aut_image_inj A (P100.region_sub _ _ _)
      (P100.region_sub _ _ _) ((h2 n _ hy).trans e.symm))

theorem Twin.clock (r : Twin A c d d' g g') (s : ℝ≥0) :
    quantumClock 2 d g (c * s) = quantumClock 2 d' g' s := by
  unfold quantumClock recoveredClock
  congr 1
  funext n
  congr 1
  unfold positiveCount
  congr 1
  refine r.count fun x x' M => ?_
  unfold InWindow
  rw [M.positive, M.perimeter, M.time]
  refine and_congr_right fun _ => and_congr_left fun _ => ?_
  have hc := r.scl.pos
  exact ⟨fun h => ⟨pos_of_mul_pos_right h.1 zero_le, le_of_mul_le_mul_left h.2 hc⟩,
    fun h => ⟨mul_pos hc h.1, mul_le_mul_right h.2 c⟩⟩

theorem Twin.duration (r : Twin A c d d' g g') : S05.duration 2 d g = S05.duration 2 d' g' := by
  unfold S05.duration
  refine le_antisymm (iSup_le fun s => ?_) (iSup_le fun s => ?_)
  · refine le_iSup_of_le (c⁻¹ * s) (le_of_eq ?_)
    rw [← r.clock, mul_inv_cancel_left₀ r.scl.pos.ne']
  · exact le_iSup_of_le (c * s) (le_of_eq (by rw [r.clock]))

theorem Twin.complete (r : Twin A c d d' g g') (t : ℝ≥0) :
    completeAt 2 d g t = c * completeAt 2 d' g' t := by
  have hc := r.scl.pos
  have e : {s | (t : ℝ) < quantumClock 2 d g s} =
      (fun s => c * s) '' {s | (t : ℝ) < quantumClock 2 d' g' s} := by
    ext s
    constructor
    · intro hs
      refine ⟨c⁻¹ * s, ?_, mul_inv_cancel_left₀ hc.ne' s⟩
      show (t : ℝ) < quantumClock 2 d' g' _
      rw [← r.clock, mul_inv_cancel_left₀ hc.ne']; exact hs
    · rintro ⟨u, hu, rfl⟩
      show (t : ℝ) < quantumClock 2 d g _
      rw [r.clock]; exact hu
  unfold completeAt
  rw [e]
  rcases ({s | (t : ℝ) < quantumClock 2 d' g' s} : Set ℝ≥0).eq_empty_or_nonempty with h0 | h0
  · rw [h0, image_empty, NNReal.sInf_empty, mul_zero]
  · exact (Monotone.map_csInf_of_continuousAt (f := fun s : ℝ≥0 => c * s)
      (continuous_const_mul c).continuousAt (fun a b h => mul_le_mul_right h c) h0
        (OrderBot.bddBelow _)).symm

end CriticalFK.P231
