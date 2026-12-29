import CriticalFK.P1434Flags
import CriticalFK.P418Flag
import CriticalFK.P526Base

/-! P1434: separation of the flags of two loops in probability, and the assembly. This is the text of
`P1436Law.lean` and of the end of `P1436.lean` (P1436), repeated here under this number because
`P1436.lean` imports `P525Plan`, which does not compile with the corrected statement. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1434
open ST3 (Sphere)

/-- Two distinct loops with area in `[ε, 1-ε]`, and points of flags crossed by them, at distance
less than `δ` in the original normalization. No trunk occurs here. -/
def Close {n : ℕ} (ε δ : ℝ) (x : I01.FiniteSample n) : Prop :=
  let M := ST1.representative x.1.1
  let φ := ST4.uniformization M.1 x.1.2
  ∃ t u : ST1.Flag (ST4.size n),
    let L := (ST1.interfaceGraph M.1.val M.2).connectedComponentMk t
    let K := (ST1.interfaceGraph M.1.val M.2).connectedComponentMk u
    (L ≠ K ∧ ε ≤ S03.blueArea M L ∧ S03.blueArea M L ≤ 1 - ε ∧
      ε ≤ S03.blueArea M K ∧ S03.blueArea M K ≤ 1 - ε) ∧
    ∃ k l : ST1.Triangle,
      dist (φ (ST1.flagInclusion M.1.val t k)) (φ (ST1.flagInclusion M.1.val u l)) < δ

theorem not_close_ae (h8 : I01.P8_5) (hT : ST4.T1_1) {Ω : Type} [MeasurableSpace Ω]
    (x : I01.SpatialData Ω) (hx : I01.IsCommonExtraction x) : ∀ᵐ ω ∂x.law, ∀ ε > 0,
    ∃ c > 0, ∀ᶠ n in atTop, ¬ Close ε c (x.finite n ω) := by
  filter_upwards [flags_apart_ae h8 hT x hx] with ω hω ε hε
  obtain ⟨c, hc, h⟩ := hω ε hε
  refine ⟨c, hc, ?_⟩
  filter_upwards [h] with n h
  rintro ⟨t, u, ⟨hne, h1, h2, h3, h4⟩, k, l, hlt⟩
  exact absurd hlt (not_lt.mpr (h _ _ hne _
    (ST4.uniformization_spec_of P266.uniformizationExists _ _) h1 h2 h3 h4 t u rfl rfl k l))

theorem flagSphere_separable {n : ℕ+} (σ : ST1.Rotation n) :
    TopologicalSpace.SeparableSpace (ST1.FlagSphere σ) := by
  have : TopologicalSpace.SeparableSpace (ST1.Flag n × ST1.Triangle) := inferInstance
  exact (isQuotientMap_quotient_mk' (s := Relation.EqvGen.setoid (ST1.FlagGluing σ))).surjective.denseRange.separableSpace
    continuous_quotient_mk'

theorem close_measurable {n : ℕ} (ε δ : ℝ) :
    MeasurableSet {x : I01.FiniteSample n | Close ε δ x} := by
  have sep := fun σ : ST1.Rotation (ST4.size n) => flagSphere_separable σ
  have key : MeasurableSet {s : ST1.Sample (ST4.size n) | Close (n := n) ε δ (s, fun _ => 0)} := by
    refine measurableSet_setOfPred.mpr (P418.sigma_measurable fun c => ?_)
    refine Measurable.exists fun t => Measurable.exists fun u => ?_
    refine Measurable.and (by dsimp only; exact measurable_const) ?_
    set M := ST1.representative c
    have hcont (m : ST1.MarkTriple M.1.val) (t : ST1.Flag (ST4.size n)) :
        Continuous fun k => ST4.uniformization M.1 m (ST1.flagInclusion M.1.val t k) :=
      (ST4.uniformization M.1 m).continuous.comp (P84.inclusion_continuous _ _)
    obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense (ST1.Triangle × ST1.Triangle)
    have he : (fun m : ST1.MarkTriple M.1.val => ∃ k l : ST1.Triangle,
        dist (ST4.uniformization M.1 m (ST1.flagInclusion M.1.val t k))
          (ST4.uniformization M.1 m (ST1.flagInclusion M.1.val u l)) < δ) =
        fun m => ∃ p : D, dist (ST4.uniformization M.1 m (ST1.flagInclusion M.1.val t p.1.1))
          (ST4.uniformization M.1 m (ST1.flagInclusion M.1.val u p.1.2)) < δ := by
      funext m
      apply propext
      constructor
      · rintro ⟨k, l, h⟩
        have ho : IsOpen {p : ST1.Triangle × ST1.Triangle |
            dist (ST4.uniformization M.1 m (ST1.flagInclusion M.1.val t p.1))
              (ST4.uniformization M.1 m (ST1.flagInclusion M.1.val u p.2)) < δ} :=
          isOpen_lt (((hcont m t).comp continuous_fst).dist ((hcont m u).comp continuous_snd))
            continuous_const
        obtain ⟨p, hpD, hp⟩ := hDd.exists_mem_open ho ⟨(k, l), h⟩
        exact ⟨⟨p, hpD⟩, hp⟩
      · rintro ⟨p, h⟩
        exact ⟨_, _, h⟩
    change Measurable fun m : ST1.MarkTriple M.1.val => ∃ k l : ST1.Triangle, _
    rw [he]
    have : Countable D := hDc.to_subtype
    refine Measurable.exists fun p => ?_
    have hm (z : ST1.FlagSphere M.1.val) :
        Measurable fun m : ST1.MarkTriple M.1.val => ST4.uniformization M.1 m z :=
      (P266.uniformizationMeasurable _ M.1).comp measurable_prodMk_right
    have : SecondCountableTopology Sphere := inferInstance
    exact measurableSet_setOfPred.mp (measurableSet_lt ((hm _).dist (hm _)) measurable_const)
  exact measurable_fst key

/-- With probability near one, the flags of any two distinct loops with area in `[ε, 1-ε]` stay
at a distance `δ`, in the original normalization. -/
def Separation : Prop :=
  ∀ ε > 0, ∀ η > 0, ∃ δ > 0, ∀ᶠ n in atTop,
    I01.finiteLaw n {x | Close ε δ x} ≤ ENNReal.ofReal η

theorem Separation_of (hE : I01.CommonExtractionExists) (h8 : I01.P8_5) (hT : ST4.T1_1) :
    Separation := by
  intro ε hε η hη
  by_contra hcon
  push Not at hcon
  have hpick (m : ℕ) : ∃ n ≥ m, ENNReal.ofReal η <
      I01.finiteLaw n {x | Close ε (1 / ((m : ℝ) + 1)) x} := by
    obtain ⟨n, hn, h⟩ := frequently_atTop.mp (hcon (1 / ((m : ℝ) + 1)) (by positivity)) m
    exact ⟨n, hn, h⟩
  choose N hN hbad using hpick
  obtain ⟨Ω, _, x, s, hs, hidx, hx⟩ := hE I01.b I01.b_pos N (tendsto_atTop_mono hN tendsto_id)
  have hx : I01.IsCommonExtraction x := hx
  have := hx.1.2.1
  have hcast (j : ℕ) (K : ℕ) (hK : K = N (s j)) : ENNReal.ofReal η ≤
      I01.finiteLaw K {y | Close ε (1 / ((s j : ℝ) + 1)) y} := by
    subst hK
    exact (hbad (s j)).le
  obtain ⟨ω, hω, r, hr, hclose, -⟩ := P526.exists_sample x.law
    (F := fun j => x.finite j ⁻¹' {y | Close ε (1 / ((s j : ℝ) + 1)) y})
    (fun j => (hx.1.2.2.1 j).1 (close_measurable _ _)) (η := ENNReal.ofReal η)
    (fun j => by
      rw [← Measure.map_apply (hx.1.2.2.1 j).1 (close_measurable _ _), (hx.1.2.2.1 j).2]
      exact hcast j _ (congrFun hidx j))
    (B := fun _ _ => ∅) (θ := fun _ => 0) (fun _ => Eventually.of_forall fun _ => by simp)
    (by simpa using hη) (not_close_ae h8 hT x hx)
  obtain ⟨c, hc, hn⟩ := hω ε hε
  have hz : Tendsto (fun k => 1 / ((s (r k) : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp (hs.comp hr).tendsto_atTop
  obtain ⟨k, h1, h2⟩ := ((hr.tendsto_atTop.eventually hn).and (hz.eventually (gt_mem_nhds hc))).exists
  obtain ⟨t, u, hne, k', l, hlt⟩ := hclose k
  exact h1 ⟨t, u, hne, k', l, hlt.trans h2⟩

/-- The point is in a closed flag which the loop of the flag `t` crosses (as `P1434.Meets`), and
both sides of that loop have area at least `ε`. -/
def AreaPair {n : ℕ} (x : I01.FiniteSample n) (T : S19.Trunk) (a b ε : ℝ) : Prop :=
  let M := ST1.representative x.1.1
  let φ := ST4.uniformization M.1 x.1.2
  ∃ t u : ST1.Flag (ST4.size n),
    let L := (ST1.interfaceGraph M.1.val M.2).connectedComponentMk t
    let K := (ST1.interfaceGraph M.1.val M.2).connectedComponentMk u
    (L ≠ K ∧ ε ≤ S03.blueArea M L ∧ S03.blueArea M L ≤ 1 - ε ∧
      ε ≤ S03.blueArea M K ∧ S03.blueArea M K ≤ 1 - ε) ∧
    (∃ v ∈ Icc a b, T.curve v ∈ φ '' range (ST1.flagInclusion M.1.val t)) ∧
    ∃ w ∈ Icc a b, T.curve w ∈ φ '' range (ST1.flagInclusion M.1.val u)

theorem AreaPair.close {n : ℕ} {x : I01.FiniteSample n} {T : S19.Trunk} {a b ε δ : ℝ}
    (h : AreaPair x T a b ε) (hδ : 0 < δ)
    (hT : ∀ u ∈ Icc a b, ∀ v ∈ Icc a b, ST1.rho (T.curve u) (T.curve v) ≤ δ / 2) :
    Close ε δ x := by
  obtain ⟨t, u, hne, ⟨v, hv, _, ⟨k, rfl⟩, hk⟩, w, hw, _, ⟨l, rfl⟩, hl⟩ := h
  refine ⟨t, u, hne, k, l, ?_⟩
  rw [hk, hl]
  exact (hT v hv w hw).trans_lt (half_lt_self hδ)

/-- Area on both sides, in probability: every trunk of band at most `K` comes in every time interval of
length `h` to two distinct loops with definite areas on both sides. -/
def AreaContacts : Prop :=
  ∀ K : ℕ, ∀ h > 0, ∀ η > 0, ∃ ε > 0, ∀ᶠ n in atTop,
    I01.finiteLaw n {x | ∃ i : Fin (I01.sphereTrunks x).length, (I01.sphereTrunks x)[i].band ≤ K ∧
      ∃ a b : ℝ, 0 ≤ a ∧ a + h ≤ b ∧ b ≤ (I01.sphereTrunks x)[i].lifetime ∧
        ¬ AreaPair x (I01.sphereTrunks x)[i] a b ε} ≤ ENNReal.ofReal η

/-- Assembly for the repaired `U10_10_nonconstant`. -/
theorem nonconstant_of_contacts (hA : AreaContacts) (hS : Separation) :
    ∀ K : ℕ, ∀ h > 0, ∀ η > 0, ∃ δ > 0, ∀ᶠ n in atTop,
      I01.finiteLaw n {x | ∃ i : Fin (I01.sphereTrunks x).length,
        (I01.sphereTrunks x)[i].band ≤ K ∧
        ∃ a b : ℝ, 0 ≤ a ∧ a + h ≤ b ∧ b ≤ (I01.sphereTrunks x)[i].lifetime ∧
          ∀ u ∈ Icc a b, ∀ v ∈ Icc a b, ST1.rho ((I01.sphereTrunks x)[i].curve u)
            ((I01.sphereTrunks x)[i].curve v) ≤ δ} ≤ ENNReal.ofReal η := by
  intro K h hh η hη
  obtain ⟨ε, hε, h1⟩ := hA K h hh (η / 2) (half_pos hη)
  obtain ⟨δ, hδ, h2⟩ := hS ε hε (η / 2) (half_pos hη)
  refine ⟨δ / 2, half_pos hδ, ?_⟩
  filter_upwards [h1, h2] with n h1 h2
  calc _ ≤ I01.finiteLaw n ({x | ∃ i : Fin (I01.sphereTrunks x).length,
          (I01.sphereTrunks x)[i].band ≤ K ∧
          ∃ a b : ℝ, 0 ≤ a ∧ a + h ≤ b ∧ b ≤ (I01.sphereTrunks x)[i].lifetime ∧
            ¬ AreaPair x (I01.sphereTrunks x)[i] a b ε} ∪ {x | Close ε δ x}) := by
        apply measure_mono
        rintro x ⟨i, hi, a, b, ha, hab, hb, hc⟩
        by_cases hp : AreaPair x (I01.sphereTrunks x)[i] a b ε
        · exact Or.inr (hp.close hδ hc)
        · exact Or.inl ⟨i, hi, a, b, ha, hab, hb, hp⟩
    _ ≤ ENNReal.ofReal (η / 2) + ENNReal.ofReal (η / 2) :=
        (measure_union_le _ _).trans (add_le_add h1 h2)
    _ = ENNReal.ofReal η := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]

end CriticalFK.P1434
