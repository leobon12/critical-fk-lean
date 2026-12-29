import CriticalFK.P660Pairs
import CriticalFK.P660FanGood
import CriticalFK.S48StatementsFan

/-! P660: one placement of the glued sphere (`S48.PairPlacement`), from the coupling of one disk with its fan (`S48.FanTheorem`):
all clauses but the last one, `PairSpatialEstimates` (for that see `P660Plan`). -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P660
open P191 S48 S03

variable {Ω Z : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace Z] [StandardBorelSpace Z] {T : TreeSpace Ω}

theorem length_pos : ∀ᵐ s ∂mixedLength, 0 < s := by
  unfold mixedLength S09.normalizedFinite
  refine Measure.ae_smul_measure ?_ _
  have m : Measurable fun s : ℝ => if 0 < s then ENNReal.ofReal (Real.exp (-s - 1 / s)) else 0 :=
    Measurable.ite measurableSet_Ioi (by fun_prop) measurable_const
  refine (ae_withDensity_iff m).2 (Eventually.of_forall fun s hs => ?_)
  by_contra h
  exact hs (ite_eq_right h)

omit [StandardBorelSpace Ω] [StandardBorelSpace Z] in
theorem mixedLength_probability {Φ : FanSpace T Z} (hp : IsProbabilityMeasure Φ.law) (h : (fairBit.prod (pairFanLaw Φ)) univ = 1) :
    IsProbabilityMeasure mixedLength := by
  have hb : IsProbabilityMeasure fairBit := P659.fairBit_probability
  have s1 : SFinite mixedLength := by unfold mixedLength S09.normalizedFinite; infer_instance
  have s2 : SFinite (pairFanLaw Φ) := by unfold pairFanLaw; infer_instance
  rw [← univ_prod_univ, Measure.prod_prod, pairFanLaw, ← univ_prod_univ, Measure.prod_prod, measure_univ, one_mul,
    measure_univ (μ := Measure.pi fun _ : Bool => Φ.law), mul_one] at h
  exact ⟨h⟩

/-- What the coupling gives at one sample, besides the clauses of `Placement`: codes `v` of the pairs with near perimeters, the frames of both sides
beside the placement with their extra property, and the event `B`. -/
def Traced (Φ : FanSpace T Z) (X : Extra Z) (B : ℝ → ℝ → I01.PalmSample → Prop) (P : ℕ → ℝ) (x : ℕ → I01.PalmSample) (q : ℝ × (Bool → Z))
    (E : Bool → ST3.Sphere ≃ₜ ST3.Sphere) (H : ∀ j, ST1.FlagSphere (ST1.representative (x j).2.1.1.1).1.val ≃ₜ ST3.Sphere) : Prop :=
  (∀ side, GoodFan Φ (q.2 side)) ∧ (∀ ε > 0, ∀ᶠ j in atTop, B ε (P j) (x j)) ∧ ∃ v : ℕ → P191.CutCode × (Bool → I01.Seeds),
    (∀ side, Tendsto (fun j => ((codeDisk (v j).1 side).1 : ℝ) / P j) atTop (𝓝 q.1)) ∧
    ∀ η > 0, ∀ᶠ j in atTop, Term Φ X q.2 E (x j, v j) η (H j)

/-- The clauses of `S48.PairPlacement` at one sample. -/
def PlacedAt (Φ : FanSpace T Z) (P : ℕ → ℝ) (x : ℕ → I01.PalmSample) (q : ℝ × (Bool → Z)) (e : Bool → S08.SphereClosureMap)
    (H : ∀ j, ST1.FlagSphere (ST1.representative (x j).2.1.1.1).1.val ≃ₜ ST1.Sphere) : Prop :=
  ∀ ε > 0, (∀ᶠ j in atTop, ∀ t p p', dist (H j (ST1.flagInclusion _ t p)) (H j (ST1.flagInclusion _ t p')) < ε) ∧
    ∀ (side : Bool) (a : List ℕ), ∀ᶠ j in atTop, ∃ c, I01.finiteCaller (x j) (sideAddress side a) = some c ∧
      CallerNear Φ ε (P j) (I01.pairAreaUnit (P j)) q.1 (x j).2.1 (H j) (S08.closureExtension (e side)) c (q.2 side) a True

/-- **One placement**, from the coupling of one disk with any extra property `X` of its frame, and with an event `B` of high probability. -/
theorem placed {Φ : FanSpace T Z} {X : Extra Z} (hΦ : IsFan Φ) (h0 : Φ.start = none) (hF : DiskCoupled Φ X)
    {B : ℝ → ℝ → I01.PalmSample → Prop} (hBm : ∀ ε δ P x, ε ≤ δ → B ε P x → B δ P x)
    (hB : ∀ ε > (0 : ℝ), ∀ᶠ P : ℝ in atTop, I01.pairLaw P {x | ¬ B ε P x} ≤ ENNReal.ofReal ε)
    {P : ℕ → ℝ} (hP0 : ∀ j, 0 < P j) (hP : Tendsto P atTop atTop) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ ∃ (Y : Type) (_ : MeasurableSpace Y) (_ : StandardBorelSpace Y) (law : Measure Y)
      (x : ℕ → Y → I01.PalmSample) (q : Y → ℝ × (Bool → Z)) (β : Y → Bool) (E : Y → Bool → ST3.Sphere ≃ₜ ST3.Sphere)
      (H : ∀ (y : Y) (j : ℕ), ST1.FlagSphere (ST1.representative (x j y).2.1.1.1).1.val ≃ₜ ST1.Sphere),
      IsProbabilityMeasure law ∧ (∀ j, Measurable (x j) ∧ law.map (x j) = I01.pairLaw (P (s j))) ∧
      Measurable q ∧ Measurable β ∧ law.map (fun y => (β y, q y)) = fairBit.prod (pairFanLaw Φ) ∧
      ∀ᵐ y ∂law, 0 < (q y).1 ∧ Welded Φ (q y) (fun side => shutOf (E y side)) ∧
        (∀ᶠ j in atTop, I01.physicalDirection (x j y).2.1 (x j y).2.2 = β y) ∧
        PlacedAt Φ (P ∘ s) (fun j => x j y) (q y) (fun side => shutOf (E y side)) (H y) ∧
        Traced Φ X B (P ∘ s) (fun j => x j y) (q y) (E y) (H y) := by
  have hst := full_standard
  have hp := hΦ.2.2.2.1
  have hfb : IsProbabilityMeasure fairBit := P659.fairBit_probability
  obtain ⟨Q, q1, q2⟩ := full_coupled hΦ hF hP0 hP
  obtain ⟨s, hs, L, i1, l1, l2, N, n1, n2, n3⟩ := P495.couple_sequence_indexed (E := Full) (F := Bool × ℝ × (Bool → Z)) (μ := Q)
    (ν := fairBit.prod (pairFanLaw Φ))
    (p := fun ε j v y => (((I01.physicalDirection v.1.2.1 v.1.2.2 = y.1) ∧ Near Φ X ε (P j) v.2 y.2) ∧ Linked v) ∧ B ε (P j) v.1)
    (fun ε δ j v y h h1 => ⟨⟨⟨h1.1.1.1, near_mono h h1.1.1.2⟩, h1.1.2⟩, hBm _ _ _ _ h h1.2⟩)
    (fun ε hε => by
      filter_upwards [q2 (ε / 2) (half_pos hε), hP.eventually (hB (ε / 2) (half_pos hε))] with j h1 h2
      refine CoupledUpTo.mono le_rfl ?_ (coupled_and (f := Prod.fst) measurable_fst hε h1 (B := B (ε / 2) (P j)) (by rw [q1 j]; exact h2))
      exact fun v y h => ⟨⟨⟨h.1.1.1, near_mono (half_le_self hε.le) h.1.1.2⟩, h.1.2⟩, hBm _ _ _ _ (half_le_self hε.le) h.2⟩) strictMono_id
  let Y : Type := (ℕ → Full) × (Bool × ℝ × (Bool → Z))
  let Good : Y → Prop := fun y => y ∉ N ∧ 0 < y.2.2.1 ∧ ∀ side, GoodFan Φ (y.2.2.2 side)
  have hsP : Tendsto (fun j => P (s j)) atTop atTop := hP.comp hs.tendsto_atTop
  have key : ∀ y : Y, ∃ E : Bool → ST3.Sphere ≃ₜ ST3.Sphere, ∃ H : ∀ j, ST1.FlagSphere (ST1.representative (y.1 j).1.2.1.1.1).1.val ≃ₜ ST3.Sphere,
      Good y → Welded Φ y.2.2 (fun side => shutOf (E side)) ∧
        PlacedAt Φ (P ∘ s) (fun j => (y.1 j).1) y.2.2 (fun side => shutOf (E side)) H ∧
        Traced Φ X B (P ∘ s) (fun j => (y.1 j).1) y.2.2 E H := by
    intro y
    by_cases hy : Good y
    · obtain ⟨h1, h2, h3⟩ := hy
      have h4 := n3 y h1
      have hk : ∀ side, Tendsto (fun j => ((codeDisk (y.1 j).2.1 side).1 : ℝ) / P (s j)) atTop (𝓝 y.2.2.1) :=
        fun side => Metric.tendsto_nhds.2 fun ε hε => (h4 ε hε).mono fun j h => h.1.1.2.1 side
      obtain ⟨E, he, H, hT, hH⟩ := sequence_near (X := X) h0 h3 h2 hsP (v := y.1) ((h4 1 one_pos).mono fun j h => h.1.2) hk
        (fun δ hδ => (h4 δ hδ).mono fun j h i side => by
          cases side
          · exact (h.1.1.2.2.1 i).1
          · exact (h.1.1.2.2.1 i).2)
        (fun δ hδ => (h4 δ hδ).mono fun j h => h.1.1.2.2.2)
      exact ⟨E, H, fun _ => ⟨he, hH, h3, fun ε hε => (h4 ε hε).mono fun j h => h.2, fun j => (y.1 j).2, hk, hT⟩⟩
    · exact ⟨fun _ => Homeomorph.refl _, fun j => (P266.flagSphere_sphere _).some, fun h => absurd h hy⟩
  choose E H hH using key
  have hml := mixedLength_probability hp (by rw [← l2, P494.map_mass measurable_snd, measure_univ])
  have hq : L.map (fun y => y.2.2) = pairFanLaw Φ := by
    have : (fun y : Y => y.2.2) = Prod.snd ∘ Prod.snd := rfl
    have h2 : IsProbabilityMeasure (pairFanLaw Φ) := by unfold pairFanLaw; infer_instance
    rw [this, ← Measure.map_map measurable_snd measurable_snd, l2, Measure.map_snd_prod, measure_univ, one_smul]
  have g1 : ∀ᵐ y ∂L, 0 < y.2.2.1 := by
    have h1 : ∀ᵐ q ∂L.map (fun y => y.2.2), 0 < q.1 := by
      rw [hq]
      refine ae_of_ae_map measurable_fst.aemeasurable ?_
      rw [pairFanLaw, Measure.map_fst_prod, measure_univ, one_smul]; exact length_pos
    exact ae_of_ae_map (measurable_snd.snd).aemeasurable h1
  have g2 : ∀ᵐ y ∂L, ∀ side, GoodFan Φ (y.2.2.2 side) := by
    rw [ae_all_iff]; intro side
    have h1 : ∀ᵐ q ∂L.map (fun y => y.2.2), GoodFan Φ (q.2 side) := by
      rw [hq]
      have h2 : ∀ᵐ zz ∂(Measure.pi fun _ : Bool => Φ.law), GoodFan Φ (zz side) :=
        (measurePreserving_eval (fun _ : Bool => Φ.law) side).quasiMeasurePreserving.ae (goodFan_ae hΦ)
      refine ae_of_ae_map (f := Prod.snd) measurable_snd.aemeasurable (p := fun zz : Bool → Z => GoodFan Φ (zz side)) ?_
      rw [pairFanLaw, Measure.map_snd_prod, measure_univ, one_smul]; exact h2
    exact ae_of_ae_map (measurable_snd.snd).aemeasurable h1
  have mx : ∀ j, Measurable fun y : Y => (y.1 j).1 := fun j => ((measurable_pi_apply j).comp measurable_fst).fst
  have ml : ∀ j, L.map (fun y : Y => (y.1 j).1) = I01.pairLaw (P (s j)) := fun j => by
    have h1 : (fun y : Y => (y.1 j).1) = Prod.fst ∘ fun y : Y => y.1 j := rfl
    rw [h1, ← Measure.map_map measurable_fst ((measurable_pi_apply j).comp measurable_fst), l1 j]
    exact q1 (s j)
  refine ⟨s, hs, Y, inferInstance, inferInstance, L, fun j y => (y.1 j).1, fun y => y.2.2, fun y => y.2.1, E, H, i1,
    fun j => ⟨mx j, ml j⟩, measurable_snd.snd, measurable_snd.fst, l2, ?_⟩
  filter_upwards [g1, g2, measure_eq_zero_iff_ae_notMem.1 n2] with y h1 h2 h3
  obtain ⟨h4, h5⟩ := hH y ⟨h3, h1, h2⟩
  exact ⟨h1, h4, (n3 y h3 1 one_pos).mono fun j h => h.1.1.1, h5⟩

/-- **One placement of the glued sphere**: all of `S48.PairPlacement` except its last clause `PairSpatialEstimates`. -/
def Placement : Prop :=
  ∀ (Ω Z : Type) [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace Z] [StandardBorelSpace Z] (T : TreeSpace Ω)
    (Φ : FanSpace T Z), IsFan Φ → Φ.start = none → ∀ P : ℕ → ℝ, (∀ j, 0 < P j) → Tendsto P atTop atTop →
    ∃ s : ℕ → ℕ, StrictMono s ∧ ∃ (Y : Type) (_ : MeasurableSpace Y) (_ : StandardBorelSpace Y) (law : Measure Y)
      (x : ℕ → Y → I01.PalmSample) (q : Y → ℝ × (Bool → Z)) (β : Y → Bool) (e : Y → Bool → S08.SphereClosureMap)
      (H : ∀ (y : Y) (j : ℕ), ST1.FlagSphere (ST1.representative (x j y).2.1.1.1).1.val ≃ₜ ST1.Sphere),
      IsProbabilityMeasure law ∧ (∀ j, Measurable (x j) ∧ law.map (x j) = I01.pairLaw (P (s j))) ∧
      Measurable q ∧ Measurable β ∧ law.map (fun y => (β y, q y)) = fairBit.prod (pairFanLaw Φ) ∧
      ∀ᵐ y ∂law, 0 < (q y).1 ∧ Welded Φ (q y) (e y) ∧
        (∀ᶠ j in atTop, I01.physicalDirection (x j y).2.1 (x j y).2.2 = β y) ∧ ∀ ε > 0,
        (∀ᶠ j in atTop, ∀ t p p', dist (H y j (ST1.flagInclusion _ t p)) (H y j (ST1.flagInclusion _ t p')) < ε) ∧
        ∀ (side : Bool) (a : List ℕ), ∀ᶠ j in atTop, ∃ c, I01.finiteCaller (x j y) (sideAddress side a) = some c ∧
          CallerNear Φ ε (P (s j)) (I01.pairAreaUnit (P (s j))) (q y).1 (x j y).2.1 (H y j)
            (S08.closureExtension (e y side)) c ((q y).2 side) a True

/-- **The placement of the glued sphere** (everything in `S48.PairPlacement` before `PairSpatialEstimates`) from the coupling of one disk. -/
theorem Placement_of (hF : CriticalFK.S48.FanTheorem) : Placement := by
  intro Ω Z _ _ _ _ T Φ hΦ h0 P hP0 hP
  obtain ⟨s, hs, Y, i1, i2, L, x, q, β, E, H, h1, h2, h3, h4, h5, h6⟩ := placed (X := fun _ _ _ _ _ => True) (B := fun _ _ _ => True) hΦ h0
    (fun d ε hε => (hF Ω Z T Φ hΦ h0 d ε hε).mono fun k h => CoupledUpTo.mono le_rfl (fun _ _ h => fullWith_of h) h)
    (fun _ _ _ _ _ h => h) (fun ε hε => Eventually.of_forall fun P => by simp) hP0 hP
  exact ⟨s, hs, Y, i1, i2, L, x, q, β, fun y side => shutOf (E y side), H, h1, h2, h3, h4, h5,
    h6.mono fun y h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩⟩

end CriticalFK.P660
#print axioms CriticalFK.P660.placed
#print axioms CriticalFK.P660.Placement_of
