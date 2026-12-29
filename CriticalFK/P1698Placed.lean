import CriticalFK.P1698Mesh
import CriticalFK.P1698Whole
import CriticalFK.P1698Readings
import CriticalFK.P660
import CriticalFK.P505

/-! P1698: one placement of the glued sphere along the WHOLE sequence of scales. (After `P660.placed`; new: no subsequence, the first disk is embedded
by the identity.) -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Classical unitInterval
namespace CriticalFK.P1698
open P191 S48 S03 P660

/-- `P660.Near` without loops and areas. -/
def LNear {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] {T : TreeSpace Ω} (Φ : FanSpace T Z) (X : Extra Z) (ε P : ℝ)
    (x : CutCode × (Bool → I01.Seeds)) (y : ℝ × (Bool → Z)) : Prop :=
  (∀ side, |((codeDisk x.1 side).1 : ℝ) / P - y.1| < ε) ∧ P494.WordNear ε x.1.2.1 ∧
    ∀ side, ∃ d : ℕ, 1 / ε ≤ d ∧ ∃ ε' : ℝ, 0 < ε' ∧ ε' ≤ ε ∧ LiteWith Φ X d ε' (codeDisk x.1 side, x.2 side) (y.2 side)

section
variable {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] {T : TreeSpace Ω}

theorem lnear_mono {Φ : FanSpace T Z} {X : Extra Z} {ε δ P : ℝ} (h0 : 0 < ε) (h : ε ≤ δ) {x : CutCode × (Bool → I01.Seeds)} {y : ℝ × (Bool → Z)}
    (hn : LNear Φ X ε P x y) : LNear Φ X δ P x y := by
  obtain ⟨h1, h2, h3⟩ := hn
  refine ⟨fun side => (h1 side).trans_le h, fun i => ⟨(h2 i).1.trans_le h, (h2 i).2.trans_le h⟩, fun side => ?_⟩
  obtain ⟨d, h4, ε', h5, h6, h7⟩ := h3 side
  exact ⟨d, (one_div_le_one_div_of_le h0 h).trans h4, ε', h5, h6.trans h, h7⟩

/-- **Pairs**: near to a limit pair, then near to all limit pairs with nearly the same readings. -/
theorem pair_stable {Φ : FanSpace T Z} {s : Z → List ℕ → ℕ → ℝ} {Y : Type} {l : Filter Y} {y₀ : ℝ × (Bool → Z)} {u : Y → ℝ × (Bool → Z)} {l' : Bool → Filter Z}
    (hr : ∀ side, Reads Φ s (y₀.2 side) (l' side)) (h1 : Tendsto (fun y => (u y).1) l (𝓝 y₀.1)) (h2 : ∀ side, Tendsto (fun y => (u y).2 side) l (l' side))
    {ε : ℝ} (hε : 0 < ε) : ∃ δ > (0 : ℝ), ∀ᶠ q in l ×ˢ l, ∀ P x, Near Φ (Large Φ s) δ P x (u q.1) →
      LNear Φ (Large Φ fun z a n => s z a n / 2) ε P x (u q.2) := by
  choose δ hδ hs using fun side => disk_stable (hr side) hε
  refine ⟨min (ε / 2) (min (δ false) (δ true)), lt_min (by positivity) (lt_min (hδ _) (hδ _)), ?_⟩
  have h3 : ∀ side, min (ε / 2) (min (δ false) (δ true)) ≤ δ side := fun side => by
    cases side
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact (min_le_right _ _).trans (min_le_right _ _)
  have h0 : 0 < min (ε / 2) (min (δ false) (δ true)) := lt_min (by positivity) (lt_min (hδ _) (hδ _))
  have h4 : ∀ side, Tendsto (fun q : Y × Y => ((u q.1).2 side, (u q.2).2 side)) (l ×ˢ l) (l' side ×ˢ l' side) := fun side => (h2 side).prodMap (h2 side)
  filter_upwards [pair_near h1 (half_pos hε), (h4 false).eventually (hs false), (h4 true).eventually (hs true)] with q a1 a2 a3 P x ⟨b1, b2, b3⟩
  have a4 : ∀ side, ∀ x : FanInput, (∃ d : ℕ, 1 / δ side ≤ d ∧ ∃ ε' : ℝ, 0 < ε' ∧ ε' ≤ δ side ∧ FullWith Φ (Large Φ s) d ε' x ((u q.1).2 side)) →
      ∃ d : ℕ, 1 / ε ≤ d ∧ ∃ ε' : ℝ, 0 < ε' ∧ ε' ≤ ε ∧ LiteWith Φ (Large Φ fun z a n => s z a n / 2) d ε' x ((u q.2).2 side) := fun side => by
    cases side; exacts [a2, a3]
  have h5 : min (ε / 2) (min (δ false) (δ true)) ≤ ε / 2 := min_le_left _ _
  refine ⟨fun side => shift_near (b1 side) a1 h5, fun i => ⟨(b2 i).1.trans_le (by linarith), (b2 i).2.trans_le (by linarith)⟩, fun side => a4 side _ ?_⟩
  obtain ⟨d, c1, ε', c2, c3, c4⟩ := b3 side
  exact ⟨d, (one_div_le_one_div_of_le h0 (h3 side)).trans c1, ε', c2, c3.trans (h3 side), c4⟩
end

variable {Ω Z : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace Z] [StandardBorelSpace Z] {T : TreeSpace Ω}

/-- **One placement along the whole sequence.** -/
theorem placed_all {Φ : FanSpace T Z} {s : Z → List ℕ → ℕ → ℝ} (hΦ : IsFan Φ) (h0 : Φ.start = none) (hs0 : ∀ z a n, 0 < s z a n)
    (hsm : ∀ a n, AEMeasurable (fun z => s z a n) Φ.law) (hF : DiskCoupled Φ (FineAt AllFine Φ s))
    {B : ℝ → ℝ → I01.PalmSample → Prop} (hBm : ∀ ε δ P x, ε ≤ δ → B ε P x → B δ P x)
    (hB : ∀ ε > (0 : ℝ), ∀ᶠ P : ℝ in atTop, I01.pairLaw P {x | ¬ B ε P x} ≤ ENNReal.ofReal ε)
    {P : ℕ → ℝ} (hP0 : ∀ j, 0 < P j) (hP : Tendsto P atTop atTop) :
    ∃ (Y : Type) (_ : MeasurableSpace Y) (_ : StandardBorelSpace Y) (law : Measure Y)
      (x : ℕ → Y → I01.PalmSample) (q : Y → ℝ × (Bool → Z)) (β : Y → Bool) (E : Y → Bool → ST3.Sphere ≃ₜ ST3.Sphere)
      (H : ∀ (y : Y) (j : ℕ), ST1.FlagSphere (ST1.representative (x j y).2.1.1.1).1.val ≃ₜ ST1.Sphere),
      IsProbabilityMeasure law ∧ (∀ j, Measurable (x j) ∧ law.map (x j) = I01.pairLaw (P j)) ∧
      Measurable q ∧ Measurable β ∧ law.map (fun y => (β y, q y)) = fairBit.prod (pairFanLaw Φ) ∧
      ∀ᵐ y ∂law, 0 < (q y).1 ∧ E y false = Homeomorph.refl _ ∧ Welded Φ (q y) (fun side => shutOf (E y side)) ∧
        (∀ᶠ j in atTop, I01.physicalDirection (x j y).2.1 (x j y).2.2 = β y) ∧
        PlacedAt Φ P (fun j => x j y) (q y) (fun side => shutOf (E y side)) (H y) ∧
        LTraced Φ (Large Φ fun z a n => s z a n / 2) B P (fun j => x j y) (q y) (E y) (H y) := by
  have hst := full_standard
  have hp := hΦ.2.2.2.1
  have hfb : IsProbabilityMeasure fairBit := P659.fairBit_probability
  obtain ⟨Q, q1, q2⟩ := full_coupled hΦ (large_coupled hF) hP0 hP
  have hQ : ∀ j, IsProbabilityMeasure (Q j) := fun j => by
    have h1 : IsProbabilityMeasure (I01.pairLaw (P j)) := P659.pairLaw_probability P505.ring_law (hP0 j)
    rw [← q1 j] at h1
    exact (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).1 h1
  have hν1 : IsProbabilityMeasure (fairBit.prod (pairFanLaw Φ)) := by
    obtain ⟨j, C, c1, -, c3, -⟩ := (q2 1 one_pos).exists
    rw [← c3]; exact (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).2 inferInstance
  have hml := mixedLength_probability hp (measure_univ (μ := fairBit.prod (pairFanLaw Φ)))
  have hpf : IsProbabilityMeasure (pairFanLaw Φ) := by unfold pairFanLaw; infer_instance
  obtain ⟨X, _, _, _, _, f, D, hf, hD, hDΦ, hDg, hDr⟩ := exists_reading hΦ hsm hs0
  let g : Bool × ℝ × (Bool → Z) → Bool × ℝ × (Bool → X) := fun y => (y.1, y.2.1, fun side => f (y.2.2 side))
  have hg : Measurable g := by
    refine measurable_fst.prodMk (measurable_snd.fst.prodMk (Measurable.of_eval fun side => hf.comp ?_))
    exact (measurable_pi_apply side).comp measurable_snd.snd
  let DF : Set (Bool × ℝ × (Bool → Z)) := {y | 0 < y.2.1 ∧ ∀ side, y.2.2 side ∈ D}
  have hDF : MeasurableSet DF := by
    refine (measurableSet_lt measurable_const measurable_snd.fst).inter ?_
    have : {y : Bool × ℝ × (Bool → Z) | ∀ side, y.2.2 side ∈ D} = ⋂ side, (fun y => y.2.2 side) ⁻¹' D := by ext y; simp
    change MeasurableSet {y : Bool × ℝ × (Bool → Z) | ∀ side, y.2.2 side ∈ D}
    rw [this]
    exact .iInter fun side => ((measurable_pi_apply side).comp measurable_snd.snd) hD
  have hDν : ∀ᵐ y ∂fairBit.prod (pairFanLaw Φ), y ∈ DF := by
    refine Measure.quasiMeasurePreserving_snd.ae (p := fun q : ℝ × (Bool → Z) => 0 < q.1 ∧ ∀ side, q.2 side ∈ D) ?_
    unfold pairFanLaw
    refine (Measure.quasiMeasurePreserving_fst.ae length_pos).and (Measure.quasiMeasurePreserving_snd.ae (p := fun zz : Bool → Z => ∀ side, zz side ∈ D) ?_)
    exact ae_all_iff.2 fun side => (measurePreserving_eval (fun _ : Bool => Φ.law) side).quasiMeasurePreserving.ae hDΦ
  let X' : Extra Z := Large Φ fun z a n => s z a n / 2
  obtain ⟨L, i1, l1, l2, l3⟩ := whole (E := Full) (F := Bool × ℝ × (Bool → Z)) (μ := Q) hQ (ν := fairBit.prod (pairFanLaw Φ)) hg hDF hDν
    (p := fun ε j v y => (((I01.physicalDirection v.1.2.1 v.1.2.2 = y.1) ∧ Near Φ (Large Φ s) ε (P j) v.2 y.2) ∧ Linked v) ∧ B ε (P j) v.1)
    (p' := fun ε j v y => (((I01.physicalDirection v.1.2.1 v.1.2.2 = y.1) ∧ LNear Φ X' ε (P j) v.2 y.2) ∧ Linked v) ∧ B ε (P j) v.1)
    (fun ε δ j v y _ h h1 => ⟨⟨⟨h1.1.1.1, near_mono h h1.1.1.2⟩, h1.1.2⟩, hBm _ _ _ _ h h1.2⟩)
    (fun ε δ j v y he h h1 => ⟨⟨⟨h1.1.1.1, lnear_mono he h h1.1.1.2⟩, h1.1.2⟩, hBm _ _ _ _ h h1.2⟩)
    (fun ε hε => by
      filter_upwards [q2 (ε / 2) (half_pos hε), hP.eventually (hB (ε / 2) (half_pos hε))] with j h1 h2
      refine CoupledUpTo.mono le_rfl ?_ (coupled_and (f := Prod.fst) measurable_fst hε h1 (B := B (ε / 2) (P j)) (by rw [q1 j]; exact h2))
      exact fun v y h => ⟨⟨⟨h.1.1.1, near_mono (half_le_self hε.le) h.1.1.2⟩, h.1.2⟩, hBm _ _ _ _ (half_le_self hε.le) h.2⟩)
    (fun ε hε y₀ hy₀ => by
      have t0 : Tendsto g (around g DF y₀) (𝓝 (g y₀)) := tendsto_comap.mono_left inf_le_left
      have t1 : ∀ᶠ y in around g DF y₀, y ∈ DF := mem_inf_of_right (mem_principal_self _)
      have t2 : ∀ᶠ y in around g DF y₀, y.1 = y₀.1 :=
        ((continuous_fst.tendsto _).comp t0).eventually ((isOpen_discrete {y₀.1}).mem_nhds rfl)
      have t3 : Tendsto (fun y : Bool × ℝ × (Bool → Z) => y.2.1) (around g DF y₀) (𝓝 y₀.2.1) := by
        have h5 : Tendsto (fun w : Bool × ℝ × (Bool → X) => w.2.1) (𝓝 (g y₀)) (𝓝 y₀.2.1) := continuous_snd.fst.tendsto (g y₀)
        exact h5.comp t0
      have t4 : ∀ side, Tendsto (fun y : Bool × ℝ × (Bool → Z) => y.2.2 side) (around g DF y₀) (around f D (y₀.2.2 side)) := fun side => by
        refine tendsto_inf.2 ⟨tendsto_comap_iff.2 ?_, tendsto_principal.2 (t1.mono fun y hy => hy.2 side)⟩
        have h5 : Tendsto (fun w : Bool × ℝ × (Bool → X) => w.2.2 side) (𝓝 (g y₀)) (𝓝 (f (y₀.2.2 side))) :=
          ((continuous_apply side).comp continuous_snd.snd).tendsto (g y₀)
        exact h5.comp t0
      obtain ⟨δ, hδ, h1⟩ := pair_stable (u := Prod.snd) (fun side => hDr _ (hy₀.2 side)) t3 t4 hε
      refine ⟨min δ ε, lt_min hδ hε, ?_⟩
      filter_upwards [h1, t2.prod_mk t2] with q h2 h3 j v h4
      exact ⟨⟨⟨h4.1.1.1.trans (h3.1.trans h3.2.symm), h2 _ _ (near_mono (min_le_left _ _) h4.1.1.2)⟩, h4.1.2⟩, hBm _ _ _ _ (min_le_right _ _) h4.2⟩)
  let Y : Type := (ℕ → Full × (Bool × ℝ × (Bool → Z))) × ((Bool × ℝ × (Bool → Z)) × I)
  let v : Y → ℕ → Full := fun y j => (y.1 j).1
  let q : Y → ℝ × (Bool → Z) := fun y => y.2.1.2
  let Good : Y → Prop := fun y => (∀ ε > 0, ∀ᶠ j in atTop, (((I01.physicalDirection (v y j).1.2.1 (v y j).1.2.2 = y.2.1.1) ∧
    LNear Φ X' ε (P j) (v y j).2 (q y)) ∧ Linked (v y j)) ∧ B ε (P j) (v y j).1) ∧ y.2.1 ∈ DF
  have key : ∀ y : Y, ∃ E : Bool → ST3.Sphere ≃ₜ ST3.Sphere, ∃ H : ∀ j, ST1.FlagSphere (ST1.representative (v y j).1.2.1.1.1).1.val ≃ₜ ST3.Sphere,
      Good y → E false = Homeomorph.refl _ ∧ Welded Φ (q y) (fun side => shutOf (E side)) ∧
        PlacedAt Φ P (fun j => (v y j).1) (q y) (fun side => shutOf (E side)) H ∧ LTraced Φ X' B P (fun j => (v y j).1) (q y) E H := by
    intro y
    by_cases hy : Good y
    · obtain ⟨h4, h2, h3'⟩ := hy
      have h3 : ∀ side, GoodFan Φ ((q y).2 side) := fun side => hDg _ (h3' side)
      have hk : ∀ side, Tendsto (fun j => ((codeDisk (v y j).2.1 side).1 : ℝ) / P j) atTop (𝓝 (q y).1) :=
        fun side => Metric.tendsto_nhds.2 fun ε hε => (h4 ε hε).mono fun j h => h.1.1.2.1 side
      obtain ⟨E, hE, he, H, hT, hH⟩ := sequence_lite (X := X') h0 h3 h2 hP (v := v y) ((h4 1 one_pos).mono fun j h => h.1.2) hk
        (fun δ hδ => (h4 δ hδ).mono fun j h i side => by
          cases side
          · exact (h.1.1.2.2.1 i).1
          · exact (h.1.1.2.2.1 i).2)
        (fun δ hδ => (h4 δ hδ).mono fun j h => h.1.1.2.2.2)
      exact ⟨E, H, fun _ => ⟨hE, he, hH, h3, fun ε hε => (h4 ε hε).mono fun j h => h.2, fun j => (v y j).2, hk, hT⟩⟩
    · exact ⟨fun _ => Homeomorph.refl _, fun j => (P266.flagSphere_sphere _).some, fun h => absurd h hy⟩
  choose E H hH using key
  have mv : ∀ j, Measurable fun y : Y => v y j := fun j => measurable_fst.comp ((measurable_pi_apply j).comp measurable_fst)
  refine ⟨Y, inferInstance, inferInstance, L, fun j y => (v y j).1, q, fun y => y.2.1.1, E, H, i1,
    fun j => ⟨(mv j).fst, ?_⟩, measurable_snd.fst.snd, measurable_snd.fst.fst, l2, ?_⟩
  · have h1 : (fun y : Y => (v y j).1) = Prod.fst ∘ fun y : Y => v y j := rfl
    change L.map (fun y : Y => (v y j).1) = _
    rw [h1, ← Measure.map_map measurable_fst (mv j), l1 j]; exact q1 j
  · have h1 : ∀ᵐ y ∂L, y.2.1 ∈ DF := ae_of_ae_map (f := fun y : Y => y.2.1) measurable_snd.fst.aemeasurable (l2.symm ▸ hDν)
    filter_upwards [l3, h1] with y h2 h3
    obtain ⟨h4, h5⟩ := hH y ⟨h2, h3⟩
    exact ⟨h3.1, h4, h5.1, (h2 1 one_pos).mono fun j h => h.1.1.1, h5.2⟩

end CriticalFK.P1698
