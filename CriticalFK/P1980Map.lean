import CriticalFK.P1980Real
import CriticalFK.P1893Mass
import CriticalFK.P1972Cut

/-! P1980: the boxes of the two sides have positive mass, so there is a map whose capped sides carry the prescribed callers. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal
namespace CriticalFK.P1980
open I01 S03 S08 S48 P656 P659 P1893
open P1302 (callers)
open P1596 (wordRuns codeSet)

/-- Every list of runs is read from a word. -/
theorem word_of_runs (rs : List ℕ) : ∃ w : RingWord rs.length rs.sum, wordRuns w = rs := by
  have hl : (P1117.blocks rs).length = rs.length + rs.sum := by
    induction rs with
    | nil => rfl
    | cons r rs ih =>
      have h : P1117.blocks (r :: rs) = true :: (List.replicate r false ++ P1117.blocks rs) := by simp [P1117.blocks]
      rw [h]; simp only [List.length_cons, List.length_append, List.length_replicate, ih, List.sum_cons]; omega
  let v : Fin (rs.length + rs.sum) → Bool := fun i => (P1117.blocks rs)[i.val]'(by omega)
  have hv : List.ofFn v = P1117.blocks rs := List.ext_getElem (by simp [hl]) fun i h1 h2 => by simp [v]
  refine ⟨⟨v, (P480.card_count _ _ hl).trans (P1117.blocks_count rs)⟩, ?_⟩
  have key : ∀ (L : List Bool) (n : ℕ), L.length = n → ∀ j, ((List.finRange n).filter fun i => (L.take (i.val+1)).count true - 1 = j).length =
      (P1117.ranks 0 L).count j := by rintro L _ rfl j; exact P1117.fibre_count L j
  refine List.ext_getElem (by simp [wordRuns]) fun j h1 h2 => ?_
  simp only [wordRuns, P1596.blues, hv, List.getElem_map, List.getElem_range]
  rw [key _ _ hl, P1117.count_ranks, ite_eq_left ⟨Nat.zero_le _, by omega⟩, Nat.sub_zero, List.getD_eq_getElem _ _ h2]; rfl

/-- Address of the root caller of one side. -/
def rootAt (s : Bool) : S12.Address := if s then [0] else []

variable {c : FiniteChartCode} {B : Blueprint} {W : Views}

/-- A filling and a box of tapes for one side. -/
theorem side_box (H : Legal c B W) (s : Bool) : ∃ (D : Filling) (U : Set Seeds), D.1 = (if s then B.runs.sum else B.runs.length) ∧
    MeasurableSet U ∧ seedsLaw U ≠ 0 ∧ (rootAt s ∈ callers c → 0 < D.1) ∧ ∀ u ∈ U, rootAt s ∈ callers c → ∀ C : Filling, C = D →
      ∀ J : JoinedDisk C.1 C.2, joinedDisk C.2 = some J → Tree c B W (seeded J u) (rootAt s) (freshCaller (seeded J u) J.interior true) := by
  have hlen : ∀ p i, (rimView p i).length = p := fun p i => by simp [rimView]
  have hview : (W.view (rootAt s)).length = (if s then B.runs.sum else B.runs.length) ∧ W.birth (rootAt s) = rootAt s := by
    obtain ⟨h1, h2, h3, h4⟩ := H.roots
    cases s
    · exact ⟨by simp only [rootAt, Bool.false_eq_true, ite_false, h1, hlen], h2⟩
    · exact ⟨by simp only [rootAt, ite_true, h3, hlen], h4⟩
  have hprob : IsProbabilityMeasure seedsLaw := seeds_probability
  by_cases hr : rootAt s ∈ callers c
  · obtain ⟨F, hF⟩ := real_all H _ hr
    have h0 : F.1 = (if s then B.runs.sum else B.runs.length) := hF.1.trans hview.1
    have hp : 0 < F.1 := by rw [hF.1]; exact (H.own _ hr).1
    cases hJ : joinedDisk F.2 with
    | none =>
      refine ⟨F, univ, h0, .univ, by simp, fun _ => hp, ?_⟩
      rintro u - - _ rfl J hJ'
      rw [hJ] at hJ'; cases hJ'
    | some J =>
      obtain ⟨U, h1, h2, h3⟩ := (hF.full H hr (k := J.index) (y := J.sample) (R := J.interior) rfl (P952.interior_injective J)
        (cap_located (D := F) (P1118.joined_exact hJ))).mass
      refine ⟨F, U, h0, h1, h2, fun _ => hp, ?_⟩
      rintro u hu - _ rfl J' hJ'
      obtain rfl := Option.some.inj (hJ.symm.trans hJ')
      obtain ⟨g1, g2⟩ := h3 u hu
      exact g2 _ rfl (g1 hview.2 true)
  · obtain ⟨D⟩ : Nonempty (Disk (if s then B.runs.sum else B.runs.length)) := by
      by_contra hno
      have := not_nonempty_iff.1 hno
      have h1 := measure_univ (μ := criticalDisk (if s then B.runs.sum else B.runs.length))
      rw [univ_eq_empty_iff.2 this, measure_empty] at h1
      exact zero_ne_one h1
    exact ⟨⟨_, D⟩, univ, rfl, .univ, by simp, fun h => absurd h hr, fun u _ h => absurd h hr⟩

/-- A map with the runs of B, whose capped sides carry the prescribed callers. -/
structure Found (c : FiniteChartCode) (B : Blueprint) (W : Views) (y : PalmSample) (D : Bool → EmbeddedDisk (ST1.representative y.2.1.1.1)) : Prop where
  bit : y.2.2.2 = false
  aimed : P1920.Aimed c y
  seeds : ∀ q, 0 < y.2.1.2 q ∧ y.2.1.2 q < 1
  runs : P1302.centralRuns y = B.runs
  blue : palmBlue y = B.runs.length
  cut : embeddedCut (markedLoop y) = some (D false, D true)
  size : 0 < (D false).filling.1
  inj : ∀ s, Function.Injective (D s).dart
  loc : ∀ s, Located (D s)
  side : ∀ s, rootAt s ∈ callers c → ∃ (l : ℕ) (z : FiniteSample l) (S : Across y.2.1 z) (twist : Bool) (R : EmbeddedDisk (ST1.representative z.1.1)),
    Marked S twist ∧ DiskRel S.rel (D s) R ∧ R.blue = (twist ^^ (D s).blue) ∧ Function.Injective R.dart ∧ Located R ∧
      Tree c B W z (rootAt s) (freshCaller z R true)

theorem found (H : Legal c B W) (hw : centralWindow B.runs.length B.runs.sum) : ∃ y D, Found c B W y D := by
  choose Q U h1 h2 h3 h4 h5 using fun s => side_box H s
  obtain ⟨w₀, hw₀⟩ := word_of_runs B.runs
  have hP : (0 : ℝ) < 2 := two_pos
  let F : Bool → Set FanInput := fun s => {Q s} ×ˢ U s
  have hF : ∀ s, MeasurableSet (F s) := fun s => (measurableSet_singleton _).prod (h2 s)
  have hprob : IsProbabilityMeasure seedsLaw := seeds_probability
  have hfan : ∀ s, fanLaw (if s then B.runs.sum else B.runs.length) (F s) ≠ 0 := fun s => by
    change ((P480.crit _).prod seedsLaw) ({Q s} ×ˢ U s) ≠ 0
    rw [Measure.prod_prod]
    exact mul_ne_zero (P480.crit_pos (h1 s)) (h3 s)
  have hG : Measurable fun y => (readCode y, P1920.tapes P505.ring_law y) :=
    readCode_measurable.prodMk (P1920.tapes_measurable P505.ring_law)
  have hm := Measure.map_apply (μ := pairLaw 2) hG (P1596.codeSet_measurable (k := B.runs.length) (l := B.runs.sum) (r := wordRuns w₀) hF)
  rw [P1920.joint_law P505.ring_law hP, P1920.code_mass_eq hP H.ring w₀ hF, ite_eq_left hw] at hm
  have hne : pairLaw 2 ((fun y => (readCode y, P1920.tapes P505.ring_law y)) ⁻¹' codeSet B.runs.length B.runs.sum (wordRuns w₀) F) ≠ 0 := by
    rw [← hm]
    exact mul_ne_zero (ENNReal.inv_ne_zero.2 (codeIntensity_finite P505.ring_law hP).ne)
      (mul_ne_zero (ring_ne hP (by rw [hw₀]; exact H.ring)) (mul_ne_zero (hfan false) (hfan true)))
  obtain ⟨y, hy, hb, ha, hs⟩ : ∃ y, y ∈ (fun y => (readCode y, P1920.tapes P505.ring_law y)) ⁻¹' codeSet B.runs.length B.runs.sum (wordRuns w₀) F ∧
      (y.2.2.2 = false ∧ P1920.Aimed c y ∧ ∀ q, 0 < y.2.1.2 q ∧ y.2.1.2 q < 1) := by
    by_contra hno
    exact hne (measure_mono_null (fun y hy hg => hno ⟨y, hy, hg⟩) (ae_iff.1 (P1920.good_ae c hP)))
  obtain ⟨⟨g1, g2⟩, g3⟩ := hy
  dsimp only at g1 g2 g3
  obtain ⟨k1, k2⟩ := P1596.central_runs P505.ring_law y hb
  obtain ⟨D, hD, hg, hc⟩ := P1920.tapes_match P505.ring_law y hb
  have hQ : ∀ s, codeDisk (readCode y) s = Q s := fun s => (g3 s).1
  refine ⟨y, D, hb, ha, hs, k1.trans (g2.trans hw₀), ?_, hD, ?_, fun s => (hg s).2.1, fun s => (hg s).2.2, fun s hr => ?_⟩
  · exact congrArg Prod.fst (k2.symm.trans g1)
  · rw [(hg false).1, hQ, h1]; exact H.ring
  · obtain ⟨J, hJ, S, twist, hM, hr1, hb1⟩ := hc s (by rw [hQ]; exact h4 s hr)
    exact ⟨_, _, S, twist, J.interior, hM, hr1, hb1, P952.interior_injective J, cap_located (D := codeDisk (readCode y) s) (P1118.joined_exact hJ),
      h5 s _ (g3 s).2 hr _ (hQ s) J hJ⟩

end CriticalFK.P1980
