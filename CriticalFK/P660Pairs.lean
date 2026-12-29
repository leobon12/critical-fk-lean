import CriticalFK.P660MixedLaw
import CriticalFK.P660Close
import CriticalFK.P660Sequence
import CriticalFK.P192Standard

/-! P660: the mixed pair with its two finite fans is coupled to the limit length with two independent fans, up to a small error. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P660
open P191 S48 S03

variable {Ω Z : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace Z] [StandardBorelSpace Z] {T : TreeSpace Ω}

/-- All that is asked of one pair. -/
def Near (Φ : FanSpace T Z) (X : Extra Z) (ε P : ℝ) (x : CutCode × (Bool → I01.Seeds)) (y : ℝ × (Bool → Z)) : Prop :=
  (∀ side, |((codeDisk x.1 side).1 : ℝ) / P - y.1| < ε) ∧ P494.WordNear ε x.1.2.1 ∧
    ∀ side, ∃ d : ℕ, 1 / ε ≤ d ∧ ∃ ε', 0 < ε' ∧ ε' ≤ ε ∧ FullWith Φ X d ε' (codeDisk x.1 side, x.2 side) (y.2 side)

/-- One disk is coupled with the fan, with the property `X` of its frame. -/
def DiskCoupled (Φ : FanSpace T Z) (X : Extra Z) : Prop :=
  ∀ d, ∀ ε > 0, ∀ᶠ k in atTop, CoupledUpTo ε (fanLaw k) Φ.law (FullWith Φ X d ε)

theorem mixed_coupled {Φ : FanSpace T Z} {X : Extra Z} (hΦ : IsFan Φ) (hF : DiskCoupled Φ X) {P : ℕ → ℝ}
    (hP : Tendsto P atTop atTop) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop, CoupledUpTo ε ((mixedCode (P j)).prod (Measure.pi fun _ : Bool => I01.seedsLaw)) (pairFanLaw Φ) (Near Φ X ε (P j)) := by
  have hp := hΦ.2.2.2.1
  obtain ⟨d, hd⟩ := exists_nat_ge (1 / ε)
  have he : 0 < ε / 4 := by positivity
  obtain ⟨K, hK⟩ := eventually_atTop.1 (hF d (min (ε / 4) ε) (by positivity))
  obtain ⟨N, hN⟩ := P494.word_small hε he
  filter_upwards [length_coupled hP he (max (max K N) 1), hP.eventually_gt_atTop 0] with j h1 hj
  have hi := index_prob hj
  have hm : min (ε / 4) ε = ε / 4 := min_eq_left (by linarith)
  rw [hm] at hK
  have h2 := glue_coupled he.le (by positivity) h1 (D := cellLaw) (fun i => inferInstance) (N := Measure.pi fun _ : Bool => Φ.law)
    (q := fun p x zz => x.1.1 = p ∧ P494.WordNear ε x.1.2.1 ∧ ∀ side, FullWith Φ X d (ε / 4) (codeDisk x.1 side, x.2 side) (zz side))
    (ε₂ := ε / 4 + (ε / 4 + ε / 4)) (by
      rintro ⟨k, l⟩ ⟨s, -, -, h3, h4, h5, h6⟩
      simp only [max_le_iff] at h3 h4
      exact cell_coupled he.le (hK k h3.1.1) (hK l h4.1.1) (hN k l h3.2 h4.2 h5 h6 (by omega)))
  rw [mixed_eq]
  refine CoupledUpTo.mono (by linarith) ?_ h2
  rintro x y ⟨p, h3, rfl, h5, h6⟩
  refine ⟨fun side => ?_, h5, fun side => ⟨d, hd, ε / 4, he, by linarith, h6 side⟩⟩
  cases side
  · exact h3.1.trans (by linarith)
  · exact h3.2.1.trans (by linarith)

omit [StandardBorelSpace Ω] [StandardBorelSpace Z] in
theorem near_mono {Φ : FanSpace T Z} {X : Extra Z} {ε δ P : ℝ} (h : ε ≤ δ) {x : CutCode × (Bool → I01.Seeds)} {y : ℝ × (Bool → Z)} (hn : Near Φ X ε P x y) :
    Near Φ X δ P x y := by
  obtain ⟨h1, h2, h3⟩ := hn
  refine ⟨fun side => (h1 side).trans_le h, fun i => ⟨(h2 i).1.trans_le h, (h2 i).2.trans_le h⟩, fun side => ?_⟩
  obtain ⟨d, h4, ε', h5, h6, h7⟩ := h3 side
  exact ⟨d, (one_div_le_one_div_of_le (h5.trans_le h6) h).trans h4, ε', h5, h6.trans h, h7⟩

/-- The finite sample with its code. -/
abbrev Full : Type := I01.PalmSample × CutCode × (Bool → I01.Seeds)

theorem full_standard : StandardBorelSpace Full := by
  have h1 : ∀ k : ℕ, StandardBorelSpace (I01.FiniteSample k × ST1.Flag (ST4.size k)) := fun k => inferInstance
  have h2 : StandardBorelSpace I01.PalmSample := P192.sigma_standard
  exact inferInstanceAs (StandardBorelSpace (I01.PalmSample × CutCode × (Bool → I01.Seeds)))

/-- **The finite pairs with their codes, coupled to the limit.** -/
theorem full_coupled {Φ : FanSpace T Z} {X : Extra Z} (hΦ : IsFan Φ) (hF : DiskCoupled Φ X) {P : ℕ → ℝ}
    (hP0 : ∀ j, 0 < P j) (hP : Tendsto P atTop atTop) : ∃ Q : ℕ → Measure Full, (∀ j, (Q j).map Prod.fst = I01.pairLaw (P j)) ∧
      ∀ ε > (0 : ℝ), ∀ᶠ j in atTop, CoupledUpTo ε (Q j) (fairBit.prod (pairFanLaw Φ))
        (fun (v : Full) (y : Bool × ℝ × (Bool → Z)) => ((I01.physicalDirection v.1.2.1 v.1.2.2 = y.1) ∧ Near Φ X ε (P j) v.2 y.2) ∧ Linked v) := by
  have hst := full_standard
  have hp := hΦ.2.2.2.1
  have hfb : IsProbabilityMeasure fairBit := P659.fairBit_probability
  choose Q q1 q2 q3 q4 using fun j => mixedCut_rims ring_law (hP0 j)
  refine ⟨Q, q2, fun ε hε => ?_⟩
  filter_upwards [mixed_coupled hΦ hF hP hε] with j hj
  have h1 : IsProbabilityMeasure (mixedCode (P j)) := P659.mixedCode_probability ring_law (hP0 j)
  have h2 : IsProbabilityMeasure (pairFanLaw Φ) := by
    obtain ⟨C, c1, -, c3, -⟩ := hj
    rw [← c3]; exact (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).2 inferInstance
  have h3 := common_coupled (ι := fairBit) hε.le hj
  have hq := q1 j
  have hg : Measurable fun v : Full => (I01.physicalDirection v.1.2.1 v.1.2.2, v.2) :=
    (P659.readBit_measurable.comp measurable_fst).prodMk measurable_snd
  exact lift_coupled (Q := Q j) hg (p := fun (x : Bool × P191.CutCode × (Bool → I01.Seeds)) (y : Bool × ℝ × (Bool → Z)) => x.1 = y.1 ∧ Near Φ X ε (P j) x.2 y.2) (by rw [q3]; exact h3) (q4 j)

omit [StandardBorelSpace Ω] [StandardBorelSpace Z] in
/-- A property of the finite sample which holds with high probability holds in the coupling, too. -/
theorem coupled_and {E F : Type} [MeasurableSpace E] [MeasurableSpace F] {A : Type} [MeasurableSpace A] {f : E → A} (hf : Measurable f) {ε : ℝ} (hε : 0 < ε)
    {μ : Measure E} {ν : Measure F} {p : E → F → Prop} (h : CoupledUpTo (ε / 2) μ ν p) {B : A → Prop}
    (hB : μ.map f {x | ¬ B x} ≤ ENNReal.ofReal (ε / 2)) : CoupledUpTo ε μ ν fun x y => p x y ∧ B (f x) := by
  obtain ⟨C, c1, c2, c3, c4⟩ := h
  refine ⟨C, c1, c2, c3, ?_⟩
  have h1 : {z : E × F | ¬ (p z.1 z.2 ∧ B (f z.1))} ⊆ {z | ¬ p z.1 z.2} ∪ (fun z : E × F => f z.1) ⁻¹' {x | ¬ B x} := by
    intro z hz
    by_cases h2 : p z.1 z.2
    · exact Or.inr fun h3 => hz ⟨h2, h3⟩
    · exact Or.inl h2
  have h2 : C ((fun z : E × F => f z.1) ⁻¹' {x | ¬ B x}) ≤ ENNReal.ofReal (ε / 2) := by
    refine (Measure.le_map_apply (hf.comp measurable_fst).aemeasurable _).trans ?_
    have h3 : C.map (fun z : E × F => f z.1) = μ.map f := by rw [← c2, Measure.map_map hf measurable_fst]; rfl
    exact (congrArg (fun m : Measure A => m {x | ¬ B x}) h3).le.trans hB
  refine (measure_mono h1).trans ((measure_union_le _ _).trans ((add_le_add c4 h2).trans_eq ?_))
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]

end CriticalFK.P660
#print axioms CriticalFK.P660.full_coupled
