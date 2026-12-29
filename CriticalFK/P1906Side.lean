import CriticalFK.P534Determine
import CriticalFK.P534Primary
import CriticalFK.P534Spatial

/-! P1906: the lemmas of P534 for pairs of which only the null sets of (length, one fan) are known (`SideCore`; the law of the two root disks is not needed there).
The proofs are those of `P534Unit`, `P534Determine`, `P534Placed`, `P534Primary`, `P534Spatial`, word for word. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology Metric
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1906
open S48 I01 P1637 P1699 P534

variable {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] {T : TreeSpace Ω}

/-- Length and one fan of the pair have no more null sets than for the pair of random size. -/
structure SideCore (Φ : FanSpace T Z) (μ : Measure (Core Z)) : Prop where
  prob : IsProbabilityMeasure μ
  side : ∀ s, μ.map (fun q => (q.2.1, q.2.2 s)) ≪ mixedLength.prod Φ.law

variable {Φ : FanSpace T Z} {μ : Measure (Core Z)}

theorem SideCore.side_measurable (s : Bool) : Measurable fun q : Core Z => (q.2.1, q.2.2 s) :=
  measurable_snd.fst.prodMk ((measurable_pi_apply s).comp measurable_snd.snd)

theorem SideCore.pair (hμ : SideCore Φ μ) (h : IsFan Φ) {p : ℝ × Z → Prop} (s : Bool) (hp : ∀ᵐ q ∂pairFanLaw Φ, p (q.1, q.2 s)) :
    ∀ᵐ q ∂μ, p (q.2.1, q.2.2 s) :=
  ae_of_ae_map (SideCore.side_measurable s).aemeasurable ((hμ.side s).ae_le (single_ae h s hp))

theorem SideCore.fan (hμ : SideCore Φ μ) (h : IsFan Φ) {p : Z → Prop} (hp : ∀ᵐ z ∂Φ.law, p z) : ∀ᵐ q ∂μ, ∀ s, p (q.2.2 s) := by
  have h1 : IsProbabilityMeasure Φ.law := h.2.2.2.1
  exact ae_all_iff.2 fun s => ae_of_ae_map (SideCore.side_measurable s).aemeasurable
    ((hμ.side s).ae_le (Measure.quasiMeasurePreserving_snd.ae hp))

theorem SideCore.pos (hμ : SideCore Φ μ) (h : IsFan Φ) : ∀ᵐ q ∂μ, 0 < q.2.1 := by
  have h1 : IsProbabilityMeasure Φ.law := h.2.2.2.1
  have h2 := P1361.mixedLength_prob
  exact ae_of_ae_map (SideCore.side_measurable false).aemeasurable
    ((hμ.side false).ae_le (Measure.quasiMeasurePreserving_fst.ae P660.length_pos))

/-- Almost every pair of area one is typical. -/
theorem SideCore.typical [StandardBorelSpace Ω] [StandardBorelSpace Z] (hμ : SideCore Φ μ) (hM : CriticalFK.S48.FanMesh) (h : IsFan Φ) :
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

theorem SideCore.read [StandardBorelSpace Ω] [StandardBorelSpace Z] (hμ : SideCore Φ μ) (hM : CriticalFK.S48.FanMesh) (h : IsFan Φ) :
    ∀ᵐ q ∂μ, ReadPair Φ q := by
  filter_upwards [hμ.pos h, hμ.fan h (P1700.good_ae hM h), hμ.fan h (P913.sampleGood_ae h), hμ.fan h (hM Ω Z T Φ h)] with q a1 a2 a3 a4
  exact ⟨a1, a2, a3, a4⟩

end CriticalFK.P1906
