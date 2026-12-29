import CriticalFK.P1863Size
import CriticalFK.P1869Defs

/-! P1889, part 3: two good draws with the same real field, whose blue roots have the same domain, have the same length measure on the
central loop (`spread_same`). The two charts differ by an automorphism of the disk, which carries one rim to the other. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1889
open I01 P704 K13 P1832 P1863
open S04 (DiskAut autMap boundaryCircle)

variable {r r' : Tour} {n n' : ℕ}

/-- `P1863.exists_move`, read from the domains of the callers. -/
theorem move_of_domain (h : GoodCharts r) (h' : GoodCharts r') (e : realField r.1 = realField r'.1) (m : Met r.2.1 n) (m' : Met r'.2.1 n')
    (hD : (caller r.2.1 n).node.domain = (caller r'.2.1 n').node.domain) :
    ∃ A : DiskAut, (∀ z ∈ Metric.closedBall (0 : ℂ) 1, (quantum r'.2.1 n').embed z = (quantum r.2.1 n).embed (autMap A z)) ∧
      rim r.2.1 n = (rim r'.2.1 n').map (autMap A) := by
  have v := h.charts n m
  have v' := h'.charts n' m'
  have f := P231.fits_slot v
  have f' := P231.fits_slot v'
  have hD : (S11.slotCaller depth (alone r.2.1).1 0 n).node.domain = (S11.slotCaller depth (alone r'.2.1).1 0 n').node.domain := hD
  rw [← hD] at f'
  obtain ⟨A, hA⟩ := P231.exists_relative f' f
  have hL : (alone r'.2.1).1.liouville 0 = (alone r.2.1).1.liouville 0 := by
    show r'.2.1.1.2.1 = r.2.1.1.2.1
    rw [h.real, h'.real, e]
  have hf : S05.unitField 2 (quantum r'.2.1 n').disk = MoT.chg 2 dWin (autMap A) (S05.unitField 2 (quantum r.2.1 n).disk) := by
    have := P231.reading_eq f f' hA 2 le_top le_top (c := 0) (by rw [P231.Q_two]; exact v.2.2) (by rw [P231.Q_two]; exact v'.2.2)
      (by rw [IGBlueprint.Lib.N25_2Pin.shift_zero, hL])
    rwa [IGBlueprint.Lib.N25_2Pin.shift_zero] at this
  exact ⟨A, fun z hz => hA.2.2 z hz, (h.disks n m).intr.boundary (h'.disks n' m').intr hf⟩

/-- Sampling by length commutes with a map of the plane. -/
theorem seed_map {ν : Measure ℂ} {A : ℂ → ℂ} (hA : Measurable A) (h0 : 0 < ν univ) (h1 : ν univ < ⊤) :
    S11.seedLaw 0 (ν.map A) = (S11.seedLaw 0 ν).map A := by
  have e : ν.map A univ = ν univ := by rw [Measure.map_apply hA MeasurableSet.univ, preimage_univ]
  unfold S11.seedLaw S11.lengthSampling
  rw [e, ite_eq_left ⟨h0, h1⟩, ite_eq_left ⟨h0, h1⟩, Measure.map_smul]
  exact hA.aemeasurable

/-- **The same length measure on the central loop.** -/
theorem spread_same (h : GoodCharts r) (h' : GoodCharts r') (e : realField r.1 = realField r'.1) (m : Met r.2.1 (rootCaller r.2.1 true))
    (m' : Met r'.2.1 (rootCaller r'.2.1 true))
    (hD : (caller r.2.1 (rootCaller r.2.1 true)).node.domain = (caller r'.2.1 (rootCaller r'.2.1 true)).node.domain) :
    P1869.rootSpread r.2 = P1869.rootSpread r'.2 := by
  obtain ⟨A, hA, hr⟩ := move_of_domain h h' e m m' hD
  have g := h'.disks _ m'
  have hAm := P88.measurable_autMap A
  have p0 : 0 < rim r'.2.1 (rootCaller r'.2.1 true) univ := g.pos
  have p1 : rim r'.2.1 (rootCaller r'.2.1 true) univ < ⊤ := measure_lt_top ((quantum r'.2.1 (rootCaller r'.2.1 true)).disk.2.2 : Measure ℂ) _
  have hc : rim r'.2.1 (rootCaller r'.2.1 true) boundaryCircleᶜ = 0 := g.rim.1
  unfold P1869.rootSpread
  rw [hr, seed_map hAm p0 p1, Measure.map_map (quantum r.2.1 _).continuous_embed.measurable hAm]
  refine Measure.map_congr ?_
  have h1 : ∀ᵐ z ∂rim r'.2.1 (rootCaller r'.2.1 true), z ∈ boundaryCircle := ae_iff.2 hc
  have h2 : S11.seedLaw 0 (rim r'.2.1 (rootCaller r'.2.1 true)) ≪ rim r'.2.1 (rootCaller r'.2.1 true) := by
    unfold S11.seedLaw S11.lengthSampling
    rw [ite_eq_left ⟨p0, p1⟩]; exact Measure.smul_absolutelyContinuous
  filter_upwards [h2.ae_le h1] with z hz
  exact (hA z (circle_closed hz)).symm

end CriticalFK.P1889
