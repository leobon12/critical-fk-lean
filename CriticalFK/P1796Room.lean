import CriticalFK.P1514
import CriticalFK.P1160Repaired
import CriticalFK.P1159Main

/-! P1796: every stable chart has a sweep or a terminal, and so, without groups, a hole of macroscopic perimeter. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical BigOperators ENNReal
namespace CriticalFK.P1796
open I01 P594 P1514 P865 P872 P873

/-- Some sweep or terminal exists: go down along the first step of each caller. -/
theorem covers_exists {x : PalmSample} {P : ℝ} {q : MosaicRequests} {m : MosaicMarks} (A : Adm x P q m) (S : Sit x P q m) (B : Births x q) :
    ∀ (k : ℕ) (n : S12.Address), Named q n → (q.map fun r => r.address.length).sum + 2 ≤ n.length + k → ∃ i r a l, Covers x P m q i r a l := by
  intro k
  induction k with
  | zero => intro n hn hk; have := named_length hn; omega
  | succ k ih =>
    intro n hn hk
    obtain ⟨l, e, t, -, a2, a3, -, -⟩ := S.flag n hn .zero trivial
    obtain ⟨c, hc⟩ := S.caller hn
    rcases who A S B hn (child_at hc a2 a3) with ⟨i, r, h⟩ | ⟨s, ho, -, -⟩ | ⟨a, s, i, r, -, -, h⟩ | ⟨i, r, -, -, -, -, -, h⟩
    · exact ⟨i, r, _, _, h⟩
    · exact ih (child n s) (named_of_occurs ho) (by rw [child_length]; omega)
    · exact ⟨i, r, _, _, h⟩
    · exact (h e a2 a3).elim

/-- The chart without groups. -/
def bare (c : FiniteChartCode) : FiniteChartCode := { c with groups := [], rows := [] }

theorem bare_realized {c : FiniteChartCode} {x : PalmSample} {P : ℝ} {m : MosaicMarks} (h : c.Realized x P m) : (bare c).Realized x P m := by
  refine ⟨h.1, ?_⟩
  have h1 := h.2
  change finiteChartCode x P c.key.requests m [] = bare c
  conv_rhs => rw [← h1]
  rfl

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {m : MosaicMarks}

theorem reservoir {c : FiniteChartCode} (H : Typ p ω m c.key.requests)
    (hA : ∃ᶠ j in atTop, finiteMosaicAdmissible (p.finite j ω) (p.scale j) c.key.requests m) : HasReservoir (bare c) := by
  obtain ⟨j, h1, h2⟩ := (hA.and_eventually (sit_ev H)).exists
  have A := adm_of h1
  obtain ⟨i, r, a, l, h3, h4⟩ := covers_exists A h2 (births_of h2 A.unique) _ [] (.inl rfl) (Nat.le_add_left _ _)
  refine ⟨i, r, h3, fun g hg => by simp [bare] at hg, ?_⟩
  rcases h4 with ⟨⟨u, v, rfl⟩, -⟩ | ⟨⟨u, rfl⟩, -⟩
  · exact .inl rfl
  · right
    change (match (mosaicRequests c.key.requests)[i]? with | some (.terminal _ _) => true | _ => false) = true
    rw [h3]

/-- **Every stable chart has a hole of macroscopic perimeter.** -/
theorem hole_ae (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) {n : ℕ → ℕ} (hp : IsUnitPrimaryExtraction n p)
    (c : FiniteChartCode) (bound : ℕ) : ∀ᵐ z ∂p.law.prod mosaicMarkLaw, z ∈ stableChartEvent p c bound →
      ∃ (l : S12.Address) (M : ℕ), ∀ᶠ j in atTop, (p.finite j z.1, z.2) ∈ P1158.holeEvent (bare c) bound (p.scale j) l ∧
        (((M : ℝ) + 2)⁻¹ ≤ (diskPerimeter l (p.finite j z.1) : ℝ) / p.scale j ∧ (diskPerimeter l (p.finite j z.1) : ℝ) / p.scale j ≤ (M : ℝ) + 2) := by
  have hb := P1160.exact_base h1 h3 hp
  have pp : IsProbabilityMeasure p.law := hp.2.2.2.1.1
  have hq := P1160.quiet_ae hp.2.2.2.1.2.1 (hb.mono fun ω h => h.2)
  filter_upwards [hq, Measure.quasiMeasurePreserving_fst.ae hb] with z z2 z3 hz
  have hre : ∀ᶠ j in atTop, c.Realized (p.finite j z.1) (p.scale j) z.2 := hz.mono fun j hj => hj.2
  have hl : P1311.Legal p z.1 z.2 c.key.requests := hre.mono fun j hj => hj.1.2.1
  have hr := reservoir (c := c) ⟨z3.1, z3.2, z2, hl⟩ (hre.mono fun j hj => hj.1).frequently
  obtain ⟨l, -, hpos, hs⟩ := P1160.strong_exists z3.1 z3.2 z2 (c := bare c) hl hr ∅
  have ht := P1159.perimeter_tendsto z3.1.scale l (z3.1.node l)
  set a := (p.limit z.1).perimeter l
  obtain ⟨M, hM⟩ := exists_nat_gt (max a a⁻¹)
  have hM1 : a < (M : ℝ) + 2 := ((le_max_left _ _).trans_lt hM).trans (by linarith)
  have hM2 : ((M : ℝ) + 2)⁻¹ < a := inv_lt_of_inv_lt₀ hpos (((le_max_right _ _).trans_lt hM).trans (by linarith))
  refine ⟨l, M, ?_⟩
  filter_upwards [hz, hs, ht.eventually (Ioo_mem_nhds hM2 hM1)] with j k1 k2 k3
  exact ⟨⟨⟨k1.1, bare_realized k1.2⟩, k2.hole_repaired⟩, k3.1.le, k3.2.le⟩

end CriticalFK.P1796
#print axioms CriticalFK.P1796.hole_ae
