import CriticalFK.P100Child

/-! The cuts of two corresponding disks: the record of a cut and its partner. -/
noncomputable section
open Set Filter Topology MeasureTheory MoT
open IGBlueprint
open scoped ENNReal NNReal
namespace CriticalFK.P100
open CriticalFK.S05
open MoT.Anc6 (ofStrip toStrip)
open S04 (DiskAut autMap uncayley)
open P112 (Cht)

/-- the record made at a probe -/
def recd (γ : ℝ) (d : MarkedD) (g : Geometry) (q : ℂ) : PinchDisk S05.D :=
  let s := birthTime d g q
  let U := bornRegion d g q
  let f := componentChart U
  let ds := pulledDisk γ d.1.1 f
  let root := parentTrace d g s.toNNReal
  let p := primePreimage f root
  let side := birthSide d g q
  let l := (ds.2.2 univ).toReal
  { disk := (ds, p), time := s.toNNReal, side := side, positive := by classical exact decide (isPositiveBirth g s.toNNReal),
    perimeter := l, root := root, chart := f, boundary := ds.2.2,
    prime := fun h => S04.boundaryLabel ds.2.2 p ((if side then h else -h) / l) }

theorem raw_iff {γ : ℝ} {d : MarkedD} {g : Geometry} {n : ℕ} {x : PinchDisk S05.D} : rawCut γ d g n = some x ↔
    Cuts d g (rationalPoint n) ∧ n = firstProbe (bornRegion d g (rationalPoint n)) ∧ x = recd γ d g (rationalPoint n) := by
  classical
  have e : rawCut γ d g n = if rationalPoint n ∈ IGBlueprint.D ∧ birthTime d g (rationalPoint n) < ⊤ ∧
      rationalPoint n ∈ bornRegion d g (rationalPoint n) ∧ n = firstProbe (bornRegion d g (rationalPoint n)) ∧
        bornRegion d g (rationalPoint n) ≠ targetComponent d g (birthTime d g (rationalPoint n)).toNNReal then
      some (recd γ d g (rationalPoint n)) else none := by
    unfold rawCut recd; congr
  rw [e]
  constructor
  · intro h
    split_ifs at h with h1
    exact ⟨⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.2⟩, h1.2.2.2.1, (Option.some.inj h).symm⟩
  · rintro ⟨h1, h2, rfl⟩
    rw [ite_eq_left ⟨h1.1, h1.2.1, h1.2.2.1, h2, h1.2.2.2⟩]

variable {γ : ℝ} {B : Set HField} {A : DiskAut} {c : ℝ≥0} {d d' : MarkedD} {g g' : Geometry} {q : ℂ}

theorem Cuts.cut (h : Cuts d g q) (hd : P112.Marks d) (hg : Fair g) :
    P112.Cut (parentTrace d g) (birthTime d g q).toNNReal (bornRegion d g q) (targetComponent d g (birthTime d g q).toNNReal) :=
  P112.birth_cut hd hg.1 hg.2 h.1 h.2.2.1 h.2.2.2

theorem Cuts.chart (h : Cuts d g q) (hd : P112.Marks d) (hg : Fair g) :
    Cht (bornRegion d g q) (componentChart (bornRegion d g q)) := by
  refine P112.comp_chart (P103.pathTo d hg.1 (birthTime d g q).toNNReal) ?_
    (by rw [P103.range_pathTo]; exact (h.cut hd hg).hU)
  show ‖parentTrace d g (0 * _)‖ = 1
  rw [zero_mul]; exact P112.trace_zero hd hg.1 hg.2

open scoped Classical in
theorem Cuts.probe (h : Cuts d g q) (hd : P112.Marks d) (hg : Fair g) :
    rationalPoint (firstProbe (bornRegion d g q)) ∈ bornRegion d g q := by
  have h1 := P112.exists_probe (h.chart hd hg).uo ⟨q, h.2.2.1⟩
  unfold firstProbe
  rw [dite_eq_left h1]
  exact Nat.find_spec h1

/-- **Every cut region is recorded once**, at its first probe. -/
theorem Cuts.raw (h : Cuts d g q) (hd : P112.Marks d) (hg : Fair g) (γ : ℝ) :
    rawCut γ d g (firstProbe (bornRegion d g q)) = some (recd γ d g (rationalPoint (firstProbe (bornRegion d g q)))) := by
  have hp := h.probe hd hg
  exact raw_iff.2 ⟨h.of_mem hd hg hp, by rw [h.region_eq hd hg hp], rfl⟩

/-- Corresponding parents: the second one has the strip marks, the first one has good cuts. -/
structure Rel (γ : ℝ) (B : Set HField) (A : DiskAut) (c : ℝ≥0) (d d' : MarkedD) (g g' : Geometry) : Prop where
  cov : Cov γ A c d d'
  scl : Scaled c g g'
  fin : Fine2 g
  fin' : Fine2 g'
  strip : ∃ h, d' = fieldParent h
  good : AllGood γ B d g

/-- The observations of two cuts agree; the times differ by the factor `c`. -/
structure Match (γ : ℝ) (c : ℝ≥0) (d d' : MarkedD) (g g' : Geometry) (x x' : PinchDisk S05.D) : Prop where
  time : x.time = c * x'.time
  side : x.side = x'.side
  positive : x.positive = x'.positive
  perimeter : x.perimeter = x'.perimeter
  root : ∀ G : S05.D → ℝ≥0∞, RootInvariant γ G → G (x.disk.1, incomingPrime d g x) = G (x'.disk.1, incomingPrime d' g' x')

theorem positive_scale (s : Scaled c g g') (t : ℝ≥0) : isPositiveBirth g (c * t) ↔ isPositiveBirth g' t := by
  constructor
  · rintro ⟨n, a, b, h, e⟩
    have e3 : c * (c⁻¹ * a) = a := mul_inv_cancel_left₀ s.pos.ne' _
    obtain ⟨m, hm⟩ := (s.exc (c⁻¹ * a) t).2 ⟨n, by rw [e3, e]; exact h⟩
    exact ⟨m, _, _, hm, rfl⟩
  · rintro ⟨n, a, b, h, rfl⟩
    obtain ⟨m, hm⟩ := (s.exc a t).1 ⟨n, h⟩
    exact ⟨m, _, _, hm, rfl⟩

/-- The incoming prime ends correspond. -/
theorem prime_corr (k : Cov γ A c d d') (s : Scaled c g g') (hf : Fair g) {n n' : ℕ} {x x' : PinchDisk S05.D}
    (hx : rawCut γ d g n = some x) (hx' : rawCut γ d' g' n' = some x') (ht : x.time = c * x'.time)
    {U U' : Set ℂ} (hF : Cht U x.chart) (hF' : Cht U' x'.chart) (hU' : U' ⊆ IGBlueprint.D)
    {θ : DiskAut} (hθ : ∀ z : ℂ, ‖z‖ ≤ 1 → x.chart (autMap θ z) = autMap A (x'.chart z)) :
    autMap θ (incomingPrime d' g' x') = incomingPrime d g x ∧ ‖incomingPrime d' g' x'‖ = 1 := by
  have hf' := s.fair hf
  obtain ⟨b1, l1, -, -⟩ := P112.pinch_run k.marks hf.1 hf.2 hx
  obtain ⟨-, l2, c2, -⟩ := P112.pinch_run k.marks' hf'.1 hf'.2 hx'
  have r1 : x.root = parentTrace d g x.time := by obtain ⟨-, -, rfl⟩ := raw_iff.1 hx; rfl
  have r2 : x'.root = parentTrace d' g' x'.time := by obtain ⟨-, -, rfl⟩ := raw_iff.1 hx'; rfl
  have tr : ∀ u, autMap A (parentTrace d' g' (c⁻¹ * u)) = parentTrace d g u := fun u => by
    rw [k.trace s hf, mul_inv_cancel_left₀ s.pos.ne']
  have hin : ∀ u ∈ incomingTimes d g x, c⁻¹ * u ∈ incomingTimes d' g' x' ∧
      autMap θ (primePreimage x'.chart (parentTrace d' g' (c⁻¹ * u))) = primePreimage x.chart (parentTrace d g u) := by
    rintro u ⟨h1, h2, h3⟩
    obtain ⟨p, ⟨hp, ep⟩, hu⟩ := h3
    have hp1 : ‖p‖ = 1 := hp
    have back : ∀ y : ℂ, ‖y‖ = 1 → (x'.chart y = parentTrace d' g' (c⁻¹ * u) ↔ autMap θ y = p) := by
      intro y hy
      constructor
      · intro e
        refine hu _ ⟨P88.autMap_circle θ hy, ?_⟩
        rw [hθ y hy.le, e, tr]
      · intro e
        refine aut_inj A (Cht.closed hF' hU' hy.le) (trace_le hf' k.marks' _) ?_
        rw [← hθ y hy.le, e, tr]; exact ep
    set y0 := autMap (P88.autI θ) p
    have hy0 : ‖y0‖ = 1 := P88.autMap_circle _ hp1
    have ey0 : autMap θ y0 = p := aut_right θ hp1.le
    have huni : ∃! y, y ∈ S04.boundaryCircle ∧ x'.chart y = parentTrace d' g' (c⁻¹ * u) := by
      refine ⟨y0, ⟨hy0, (back y0 hy0).2 ey0⟩, fun y hy => ?_⟩
      exact aut_inj θ (le_of_eq hy.1) hy0.le (((back y hy.1).1 hy.2).trans ey0.symm)
    refine ⟨⟨?_, fun e => h2 ?_, huni⟩, ?_⟩
    · rw [ht] at h1; exact (inv_mul_lt_iff₀ s.pos).2 h1
    · rw [r2] at e
      rw [r1, ht, ← tr, e, k.trace s hf]
    · obtain ⟨a1, a2⟩ := P112.prime_spec hF' ⟨y0, hy0, (back y0 hy0).2 ey0⟩
      obtain ⟨a3, a4⟩ := P112.prime_spec hF ⟨p, hp1, ep⟩
      rw [(back _ a1).1 a2]
      exact (hu _ ⟨a3, a4⟩).symm
  have hm : Tendsto (fun u : ℝ≥0 => c⁻¹ * u) (𝓝[incomingTimes d g x] x.time) (𝓝[incomingTimes d' g' x'] x'.time) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_mem_nhdsWithin.mono fun u hu => (hin u hu).1⟩
    have h0 : Continuous fun u : ℝ≥0 => c⁻¹ * u := by fun_prop
    have := (h0.tendsto x.time).mono_left (nhdsWithin_le_nhds (s := incomingTimes d g x))
    have e0 : c⁻¹ * x.time = x'.time := by rw [ht, inv_mul_cancel_left₀ s.pos.ne']
    simp only [e0] at this
    exact this
  have hc2 : ‖incomingPrime d' g' x'‖ = 1 := c2
  refine ⟨tendsto_nhds_unique ?_ l1, hc2⟩
  have l3 := ((P104.cont_autMap θ hc2.le).tendsto.comp l2).comp hm
  exact l3.congr' (eventually_mem_nhdsWithin.mono fun u hu => (hin u hu).2)

open scoped Classical in
/-- **The partner of a cut.** -/
theorem Rel.partner (h : Subcritical γ) (hB : Nice γ B) (r : Rel γ B A c d d' g g') {n : ℕ} {x : PinchDisk S05.D}
    (hx : rawCut γ d g n = some x) : ∃ n' x', rawCut γ d' g' n' = some x' ∧
      autMap A '' bornRegion d' g' (rationalPoint n') = bornRegion d g (rationalPoint n) ∧ Match γ c d d' g g' x x' := by
  have k := r.cov
  have s := r.scl
  have hf := r.fin.fair
  have hf' := r.fin'.fair
  have hgood := r.good n x hx
  obtain ⟨h1, h2, h3⟩ := raw_iff.1 hx
  set q := rationalPoint n
  set q0 := autMap (P88.autI A) q with hq0
  have eq0 : autMap A q0 = q := aut_right A (mem_D.1 h1.1).le
  have hD0 : q0 ∈ IGBlueprint.D := aut_ball _ h1.1
  have hc0 : Cuts d' g' q0 := (k.cuts s hf hD0).1 (by rw [eq0]; exact h1)
  set n' := firstProbe (bornRegion d' g' q0) with hn'
  set p' := rationalPoint n'
  have hp' : p' ∈ bornRegion d' g' q0 := hc0.probe k.marks' hf'
  have hcp : Cuts d' g' p' := hc0.of_mem k.marks' hf' hp'
  have er : bornRegion d' g' p' = bornRegion d' g' q0 := hc0.region_eq k.marks' hf' hp'
  have eb : birthTime d' g' p' = birthTime d' g' q0 := hc0.birth_eq k.marks' hf' hp'
  have hx' : rawCut γ d' g' n' = some (recd γ d' g' p') := hc0.raw k.marks' hf' γ
  have eU : autMap A '' bornRegion d' g' p' = bornRegion d g q := by rw [er, ← k.region s hf hD0, eq0]
  have ht : (birthTime d g q).toNNReal = c * (birthTime d' g' p').toNNReal := by
    rw [eb, ← eq0, k.birth s hf hD0, ENNReal.toNNReal_mul, ENNReal.toNNReal_coe]
  have cF := h1.chart k.marks hf
  have cF' := hcp.chart k.marks' hf'
  obtain ⟨θ, hθ⟩ := chart_aut A cF cF' hcp.sub eU
  have hu := child_unit (γ := γ) cF h1.sub cF' hcp.sub k.field hθ
  rw [h3] at hgood hx ⊢
  refine ⟨n', _, hx', eU, ht, ?_, ?_, ?_, fun G hG => ?_⟩
  · show birthSide d g q = birthSide d' g' p'
    obtain ⟨h0, rfl⟩ := r.strip
    rw [← eq0, k.side s r.fin r.fin' hD0 (hc0.cut k.marks' hf').pos]
    exact (side_same r.fin' hc0 hp').symm
  · show decide (isPositiveBirth g _) = decide (isPositiveBirth g' _)
    rw [ht]
    exact decide_eq_decide.2 (positive_scale s _)
  · show ENNReal.toReal _ = ENNReal.toReal _
    exact congrArg ENNReal.toReal (len_corr h hB hgood hu)
  · obtain ⟨e1, e2⟩ := prime_corr k s hf hx hx' ht cF cF' hcp.sub hθ
    exact root_corr h hB hgood hu e2.le e1 hG

/-- Every cut of the second parent is a partner. -/
theorem Rel.onto (r : Rel γ B A c d d' g g') {n' : ℕ} {x' : PinchDisk S05.D} (hx : rawCut γ d' g' n' = some x') :
    ∃ n x, rawCut γ d g n = some x ∧ autMap A '' bornRegion d' g' (rationalPoint n') = bornRegion d g (rationalPoint n) := by
  have k := r.cov
  have hf := r.fin.fair
  obtain ⟨h1, -, -⟩ := raw_iff.1 hx
  have h2 := (k.cuts r.scl hf h1.1).2 h1
  refine ⟨_, _, h2.raw k.marks hf γ, ?_⟩
  rw [h2.region_eq k.marks hf (h2.probe k.marks hf), k.region r.scl hf h1.1]

/-- The region determines the index. -/
theorem raw_index {n m : ℕ} {x y : PinchDisk S05.D} (hx : rawCut γ d g n = some x) (hy : rawCut γ d g m = some y)
    (e : bornRegion d g (rationalPoint n) = bornRegion d g (rationalPoint m)) : n = m := by
  rw [(raw_iff.1 hx).2.1, (raw_iff.1 hy).2.1, e]

end CriticalFK.P100
#print axioms CriticalFK.P100.Rel.partner
#print axioms CriticalFK.P100.Rel.onto
