import CriticalFK.P2121Good
import CriticalFK.P2123Ring
import CriticalFK.P1801Roles
import CriticalFK.P1800

/-! P2122: a code with mass in the limit has one good chart, whose rings are long. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal
namespace CriticalFK.P2122
open I01 P865 P2123

/-- One good chart. -/
structure Chart (c : FiniteChartCode) (x : PalmSample) (P : ℝ) (m : MosaicMarks) : Prop where
  real : c.Realized x P m
  nice : P1684.Nice c x P m
  fine : P2121.Fine c P m x
  dist : P2123.Distinct m
  long : ∀ (i : ℕ) r, (P865.reqs c)[i]? = some r → isRing r = true → beg r = .start → ∀ e side runs,
    (mosaicTrace x r.address)[firstAt x P m (P865.reqs c) i]? = some e → e.step = .face side runs → 4 ≤ ⌊(runs.length : ℝ) * mosaicTime m (fin r)⌋₊

theorem good_chart (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω}
    (hp : IsMarkedPrimaryExtraction p) (c : FiniteChartCode) (bound : ℕ) (h0 : limitChartMeasure p c bound ≠ 0) :
    ∃ x P m, Chart c x P m := by
  have : IsProbabilityMeasure p.law := hp.1.2.2.1.1
  have := P1402.marks_sfinite
  have hT := P1514.typical_ae h1 h3 (.inl hp.1) hp.2
  have hQ := P1160.quiet_ae (p := p) hp.1.2.2.1.2.1 (hT.mono fun ω h => h.2)
  have hA : ∀ᵐ z ∂p.law.prod mosaicMarkLaw, P1755.Apart z.2 := Measure.quasiMeasurePreserving_snd.ae P1341.marks_apart
  have hB : ∀ᵐ z ∂p.law.prod mosaicMarkLaw, P1374.Base p z.1 ∧ ∀ A, _ :=
    Measure.quasiMeasurePreserving_fst.ae hT
  have h := hB.and ((hQ.and hA).and (P2123.distinct_ae p.law))
  have h5 : (p.law.prod mosaicMarkLaw) (stableChartEvent p c bound) ≠ 0 := by
    intro h; exact h0 (Measure.restrict_eq_zero.2 h)
  obtain ⟨z, hz, ⟨g, hG⟩, ⟨hq, ha⟩, hD⟩ : ∃ z, z ∈ stableChartEvent p c bound ∧ _ := by
    by_contra hcon
    push Not at hcon
    refine h5 (measure_mono_null (fun z hz => ?_) (ae_iff.1 h))
    exact hcon z hz
  have hz : ∀ᶠ j in atTop, z ∈ finiteChartEvent p c bound j := hz
  have H : P1514.Typ p z.1 z.2 c.key.requests := ⟨g, hG, hq, hz.mono fun j hj => hj.2.1.2.1⟩
  -- the ends of the slices are positive times
  have grow : ∀ᶠ j in atTop, ∀ i ∈ Finset.range (P865.reqs c).length, ∀ r, (P865.reqs c)[i]? = some r → isRing r = true → ∀ e side runs,
      (mosaicTrace (p.finite j z.1) r.address)[firstAt (p.finite j z.1) (p.scale j) z.2 (P865.reqs c) i]? = some e → e.step = .face side runs →
        ⌈4 / mosaicTime z.2 (fin r)⌉₊ ≤ runs.length := by
    refine (Filter.eventually_all_finset _).2 fun i _ => ?_
    cases hr : (P865.reqs c)[i]? with
    | none => exact .of_forall fun j r h => by cases h
    | some r =>
      cases hg : isRing r with
      | false => exact .of_forall fun j r' h h' => by cases h; rw [hg] at h'; cases h'
      | true =>
        filter_upwards [P1800.ring_grows H hr hg ⌈4 / mosaicTime z.2 (fin r)⌉₊] with j hj r' h _
        cases h
        exact hj
  obtain ⟨j, e1, e2, e3, e4, e5, e6, e7, e8⟩ := (hz.and ((P1755.noGap_ev g hG hq c).and ((P1755.linked_ev g hG hq ha c).and
    ((P1926.closed_ev g hG hq c).and ((P1926.tight_ev g hG hq c).and ((P1514.sit_ev H).and ((P1683.clean_ev H).and grow))))))).exists
  have hx := e1.2
  refine ⟨_, _, _, hx, P1684.nice_of hx e6 e7, ⟨hx, P2121.apart_all hx, e3 hx, e2 hx, e4 hx, e5 hx⟩, hD, fun i r hr hg hb e side runs he hs => ?_⟩
  have hi : i ∈ Finset.range (P865.reqs c).length := Finset.mem_range.2 (List.getElem?_eq_some_iff.1 hr).1
  have h6 := e8 i hi r hr hg e side runs he hs
  have hv := (P865.adm_of hx.1).valid i r hr
  obtain ⟨t1, t2, t3, t4⟩ := times_ok hg hv
  have hu : 0 < mosaicTime z.2 (fin r) := by
    obtain ⟨_, _, _, runs', -, -, -, o1, -⟩ := P1648.face_read hr hg hv
    rw [cuts_eq r hg] at o1
    by_contra hn
    rw [Nat.floor_of_nonpos (a := (runs'.length : ℝ) * (mosaicTime z.2 (beg r), mosaicTime z.2 (fin r)).2)
      (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (not_lt.1 hn))] at o1
    omega
  refine Nat.le_floor ?_
  rw [← div_le_iff₀ hu]
  exact_mod_cast (Nat.le_ceil _).trans (by exact_mod_cast h6)

end CriticalFK.P2122
