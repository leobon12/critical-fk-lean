import CriticalFK.P534Typical
import CriticalFK.P1699

/-! P534: laws of pairs of fans with total area one. `UnitCore` lists the null sets of the law of random size which such a law keeps: those of
(length, one fan) and those of the two root disks. Everything which is known for almost every pair of random size and reads one side at a time
holds for it, too. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P534
open S48 I01 P1637 P1699

variable {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] {T : TreeSpace Ω}

/-- The law of a limit pair of total area one: sign, common length, two fans. It has no more null sets than asked here. -/
structure UnitCore (Φ : FanSpace T Z) (μ : Measure (Core Z)) : Prop where
  prob : IsProbabilityMeasure μ
  area : ∀ᵐ q ∂μ, q.2.1 ^ 2 * ((rootsOf Φ q).1.totalArea + (rootsOf Φ q).2.totalArea) = 1
  side : ∀ s, μ.map (fun q => (q.2.1, q.2.2 s)) ≪ mixedLength.prod Φ.law
  small : μ.map (rootsOf Φ) ≪ twoDisks
  large : twoDisks ≪ μ.map (rootsOf Φ)

/-- One side gets `z`, the other one `w`. -/
def putSide (s : Bool) (z w : Z) : Bool → Z := fun b => if b = s then z else w

theorem putSide_measurable (s : Bool) : Measurable fun v : Z × Z => putSide s v.1 v.2 := by
  refine measurable_pi_iff.2 fun b => ?_
  unfold putSide
  by_cases h : b = s
  · simp only [h, ite_true]; exact measurable_fst
  · simp only [h, ite_false]; exact measurable_snd

theorem putSide_law (m : Measure Z) [IsProbabilityMeasure m] (s : Bool) :
    (m.prod m).map (fun v => putSide s v.1 v.2) = Measure.pi fun _ : Bool => m := by
  refine (Measure.pi_eq fun t ht => ?_).symm
  rw [Measure.map_apply (putSide_measurable s) (MeasurableSet.univ_pi ht)]
  have e : (fun v : Z × Z => putSide s v.1 v.2) ⁻¹' (univ.pi t) = t s ×ˢ t (!s) := by
    ext v
    cases s <;> simp [putSide, and_comm]
  rw [e, Measure.prod_prod]
  cases s <;> simp [mul_comm]

/-- What holds for almost every pair of random size and reads (length, one side) holds for almost every (length, fan). No measurability. -/
theorem single_ae {Φ : FanSpace T Z} (h : IsFan Φ) (s : Bool) {p : ℝ × Z → Prop} (hp : ∀ᵐ q ∂pairFanLaw Φ, p (q.1, q.2 s)) :
    ∀ᵐ v ∂mixedLength.prod Φ.law, p v := by
  have h1 : IsProbabilityMeasure Φ.law := h.2.2.2.1
  have h2 := P1361.mixedLength_prob
  have m1 : Measurable fun u : ℝ × (Z × Z) => (u.1, putSide s u.2.1 u.2.2) := measurable_fst.prodMk ((putSide_measurable s).comp measurable_snd)
  have e1 : (mixedLength.prod (Φ.law.prod Φ.law)).map (fun u => (u.1, putSide s u.2.1 u.2.2)) = pairFanLaw Φ := by
    have := (Measure.map_prod_map mixedLength (Φ.law.prod Φ.law) measurable_id (putSide_measurable s)).symm
    rw [Measure.map_id, putSide_law] at this
    exact this
  rw [← e1] at hp
  have h3 := ae_of_ae_map m1.aemeasurable hp
  have m2 : MeasurePreserving (MeasurableEquiv.prodAssoc : (ℝ × Z) × Z ≃ᵐ ℝ × (Z × Z)) ((mixedLength.prod Φ.law).prod Φ.law)
      (mixedLength.prod (Φ.law.prod Φ.law)) := measurePreserving_prodAssoc _ _ _
  have h4 := Measure.ae_ae_of_ae_prod (m2.quasiMeasurePreserving.ae h3)
  filter_upwards [h4] with v hv
  obtain ⟨w, hw⟩ := hv.exists
  simpa [putSide, MeasurableEquiv.prodAssoc] using hw

variable {Φ : FanSpace T Z} {μ : Measure (Core Z)}

theorem UnitCore.side_measurable (s : Bool) : Measurable fun q : Core Z => (q.2.1, q.2.2 s) :=
  measurable_snd.fst.prodMk ((measurable_pi_apply s).comp measurable_snd.snd)

theorem UnitCore.pair (hμ : UnitCore Φ μ) (h : IsFan Φ) {p : ℝ × Z → Prop} (s : Bool) (hp : ∀ᵐ q ∂pairFanLaw Φ, p (q.1, q.2 s)) :
    ∀ᵐ q ∂μ, p (q.2.1, q.2.2 s) :=
  ae_of_ae_map (UnitCore.side_measurable s).aemeasurable ((hμ.side s).ae_le (single_ae h s hp))

theorem UnitCore.fan (hμ : UnitCore Φ μ) (h : IsFan Φ) {p : Z → Prop} (hp : ∀ᵐ z ∂Φ.law, p z) : ∀ᵐ q ∂μ, ∀ s, p (q.2.2 s) := by
  have h1 : IsProbabilityMeasure Φ.law := h.2.2.2.1
  exact ae_all_iff.2 fun s => ae_of_ae_map (UnitCore.side_measurable s).aemeasurable
    ((hμ.side s).ae_le (Measure.quasiMeasurePreserving_snd.ae hp))

theorem UnitCore.pos (hμ : UnitCore Φ μ) (h : IsFan Φ) : ∀ᵐ q ∂μ, 0 < q.2.1 := by
  have h1 : IsProbabilityMeasure Φ.law := h.2.2.2.1
  have h2 := P1361.mixedLength_prob
  exact ae_of_ae_map (UnitCore.side_measurable false).aemeasurable
    ((hμ.side false).ae_le (Measure.quasiMeasurePreserving_fst.ae P660.length_pos))

/-- Almost every pair of area one is typical. -/
theorem UnitCore.typical [StandardBorelSpace Ω] [StandardBorelSpace Z] (hμ : UnitCore Φ μ) (hM : CriticalFK.S48.FanMesh) (h : IsFan Φ) :
    ∀ᵐ q ∂μ, TypicalPair Φ q.2 := by
  have hlong : ∀ᵐ q ∂μ, ∀ s (κ : ℚ), 0 < κ → ∀ a n, q.2.1 * (Φ.size (q.2.2 s) a * S07.jumpSize (Φ.path (q.2.2 s) a) n) ≠ κ :=
    ae_all_iff.2 fun s => ae_all_iff.2 fun κ => by
      by_cases hκ : 0 < κ
      · exact (hμ.pair h (p := fun v => ∀ a n, v.1 * (Φ.size v.2 a * S07.jumpSize (Φ.path v.2 a) n) ≠ κ) s
          (P1376.length_avoids h s (show (0:ℝ) < κ by exact_mod_cast hκ))).mono fun q hq _ => hq
      · exact Eventually.of_forall fun q hq => absurd hq hκ
  have hunit : ∀ᵐ z ∂Φ.law, ∀ κ : ℚ, 0 < κ → ∀ a n, Φ.size z a * S07.jumpSize (Φ.path z a) n ≠ κ :=
    ae_all_iff.2 fun κ => by
      by_cases hκ : 0 < κ
      · exact (P1311.size_avoids h (show (0:ℝ) < κ by exact_mod_cast hκ)).mono fun q hq _ => hq
      · exact Eventually.of_forall fun q hq => absurd hq hκ
  filter_upwards [hlong, hμ.fan h hunit, hμ.fan h (P661.side_good P661.fanNodes h), hμ.fan h (P910.ranks_ae h), hμ.fan h (P1376.fan_clock h),
    hμ.fan h (P660.onto_ae h), hμ.fan h (hM Ω Z T Φ h), hμ.fan h (P1378.fine_ae hM h), hμ.fan h (P1479.routed_ae h),
    hμ.fan h (P661.marks_dense h)] with q a1 a2 a3 a4 a5 a6 a7 a8 a9 a10
  exact ⟨⟨⟨fun s => ⟨(a3 s).1, (a3 s).2, a4 s⟩, a5, a1, a2⟩, a6, a7⟩, a8, a9, fun s => (a3 s).1.marks, a10⟩

end CriticalFK.P534
