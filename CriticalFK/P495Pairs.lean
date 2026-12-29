import CriticalFK.S48StatementsSphere
import CriticalFK.P495Couple

/-! P495: one almost sure coupling of the exact pairs along a subsequence. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal Classical
namespace CriticalFK.P495
open S09 S48

theorem insideOne_mono {ε δ : ℝ} {𝒦 : Set (Set ℂ)} {S : Set ST3.Sphere}
    (h : ε ≤ δ) (hp : InsideOne ε 𝒦 S) : InsideOne δ 𝒦 S := by
  obtain ⟨K, hK, hp⟩ := hp
  exact ⟨K, hK, fun z hz => (hp z hz).imp fun u hu => ⟨hu.1, hu.2.trans_le h⟩⟩

theorem spatialNear_mono {ε δ : ℝ} {𝒦 : Set (Set ℂ)} {D : S08.Filling}
    {F : Frame D} {y : LoopDisk} (h : ε ≤ δ) (hp : SpatialNear ε 𝒦 F y) :
    SpatialNear δ 𝒦 F y := by
  obtain ⟨hb, hf, A, B, e, hs, he, ha, hb'⟩ := hp
  refine ⟨fun i s t ht p hp => (hb i s t ht p hp).trans_le h, ?_, A, B, e, hs, ?_, ?_, ?_⟩
  · intro t
    exact (hf t).imp (fun ht p q hp hq => (ht p q hp hq).trans_le h) (insideOne_mono h)
  · intro i
    exact ⟨(he i).1.trans_le h, (he i).2.1.trans_le h, (he i).2.2.trans_le h⟩
  · intro i hi hs
    exact (ha i hi hs).imp (fun hi => hi.trans_le h) (insideOne_mono h)
  · intro j hj
    exact (hb' j hj).imp (fun hj => hj.trans_le h) (insideOne_mono h)

theorem areaNear_mono {ε δ : ℝ} {R : Set ℂ} {D : S08.Filling}
    {F : Frame D} {y : LoopDisk} (h : ε ≤ δ) (hp : AreaNear ε R F y) :
    AreaNear δ R F y := by
  intro S hS
  exact (measure_mono (sdiff_subset_sdiff_right (Metric.thickening_mono h _))).trans
    ((hp S hS).trans (add_le_add (measure_mono (Metric.thickening_mono h _))
      (ENNReal.ofReal_le_ofReal h)))

theorem resolvedNear_mono {ε δ : ℝ} {D : S08.Filling} {y : LoopDisk}
    (h : ε ≤ δ) (hp : ResolvedNear ε D y) : ResolvedNear δ D y := by
  obtain ⟨F, hs, ha⟩ := hp
  exact ⟨F, spatialNear_mono h hs, areaNear_mono h ha⟩

theorem pairNear_mono {ε δ : ℝ} {n : ℕ} {c : P191.CutCode} {z : PairSample}
    (h : ε ≤ δ) (hp : PairNear ε n c z) : PairNear δ n c z := by
  obtain ⟨u, h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := hp
  exact ⟨u, resolvedNear_mono h h₁, resolvedNear_mono h h₂,
    h₃.trans_le h, h₄.trans_le h, h₅.trans_le h, h₆.trans_le h,
    fun i => ⟨(h₇ i).1.trans_le h, (h₇ i).2.trans_le h⟩⟩

/-- The size parameter is the number of edges. A finite sample at index `m` has `m+1` edges. -/
theorem exactPairs_along (h : CriticalFK.S48.ExactPairs)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) (side : Bool)
    {r : ℕ → ℕ} (hr : StrictMono r) :
    ∃ s : ℕ → ℕ, StrictMono s ∧
      ∃ Q : Measure ((ℕ → P191.CutCode) × PairSample), IsProbabilityMeasure Q ∧
        (∀ j, Q.map (fun x => x.1 j) =
          normalizedFinite (codeWindow a b side (r (s j) + 1))) ∧
        Q.map Prod.snd = normalizedFinite (pairWindow a b) ∧
        ∃ N : Set ((ℕ → P191.CutCode) × PairSample), MeasurableSet N ∧ Q N = 0 ∧
          ∀ x ∉ N, ∀ ε > 0, ∀ᶠ j in atTop, PairNear ε (r (s j) + 1) (x.1 j) x.2 := by
  apply couple_sequence_indexed (E := P191.CutCode) (F := PairSample)
    (μ := fun n => normalizedFinite (codeWindow a b side n))
    (ν := normalizedFinite (pairWindow a b)) (p := PairNear)
    (r := fun n => r n + 1)
  · intro ε δ n c z hε hp
    exact pairNear_mono hε hp
  · exact h a b ha hab side
  · exact hr.add_const 1

#print axioms exactPairs_along
end CriticalFK.P495
