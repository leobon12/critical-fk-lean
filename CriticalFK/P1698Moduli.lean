import CriticalFK.P1172Final

/-! P1698: the coupling of one disk with all estimates, with moduli which are known to be measurable. (Proof of `P1172.points`, with fixed moduli.) -/
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1698
open S48 I01 S03 P660 P1172

variable {Ω Z : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace Z] [StandardBorelSpace Z] {T : TreeSpace Ω} {Φ : FanSpace T Z}

omit [StandardBorelSpace Ω] [StandardBorelSpace Z] in
theorem points_at (hcap : S48.CapSphere) {s : Z → List ℕ → ℕ → ℝ} (hD : DiskCoupled Φ (FineAt DartFine Φ s)) :
    DiskCoupled Φ (FineAt AllFine Φ fun z a n => s z a (8 * n + 8)) := by
  intro d ε hε
  set δ : ℝ := 1 / (8 / ε + 8) with hδ
  have hδ0 : 0 < δ := by positivity
  have hinv : 1 / δ = 8 / ε + 8 := by rw [hδ, one_div_one_div]
  have hle : 1 / ε ≤ 1 / δ := by
    rw [hinv]; have : 8 / ε = 8 * (1 / ε) := by ring
    have : 0 < 1 / ε := by positivity
    linarith
  have hδε : δ ≤ ε := (one_div_le_one_div hε hδ0).1 hle
  refine (hD d δ hδ0).mono fun k hk => P660.CoupledUpTo.mono hδε ?_ hk
  rintro x z ⟨F, g1, g2, g3, g4, g5⟩
  refine ⟨F, g1, P492.spatialNear_mono hδε g2, P914.areaNear_mono hδε g3, P658.callersNear_mono hδ0 hδε le_rfl g4, fun a ha hi n hn => ?_⟩
  have hn8 : ((8 * n + 8 : ℕ) : ℝ) < 1 / δ := by
    rw [hinv]; push_cast; have : 8 / ε = 8 * (1 / ε) := by ring
    linarith
  obtain ⟨c, hc, h⟩ := g5 a ha (fun i hia => (hi i hia).trans_le hle) _ hn8
  have hin : InSides (x := seeded F.cap x.2) (range F.cap.interior.dart) c.disk :=
    descend_in (x := seeded F.cap x.2) a (c := freshCaller (seeded F.cap x.2) F.cap.interior true) ⟨interior_exact F.exact, subset_rfl⟩ hc
  refine ⟨c, hc, allFine_of hcap hδ0 g2.2.1 hin h (by positivity) ?_⟩
  have h1 : δ < 1 / (8 * ((n : ℝ) + 1)) := by
    rw [lt_one_div hδ0 (by positivity)]
    push_cast at hn8; linarith
  have h2 : 1 / (((8 * n + 8 : ℕ) : ℝ) + 1) ≤ 1 / (8 * ((n : ℝ) + 1)) := one_div_le_one_div_of_le (by positivity) (by push_cast; linarith)
  have h3 : 1 / (8 * ((n : ℝ) + 1)) = 1 / ((n : ℝ) + 1) / 8 := by field_simp
  have h4 : 0 < 1 / ((n : ℝ) + 1) := by positivity
  linarith

/-- **One disk with measurable moduli.** -/
theorem fine_measurable (hM : S48.FanMesh) (hΦ : IsFan Φ) (h0 : Φ.start = none) : ∃ s : Z → List ℕ → ℕ → ℝ, (∀ z a n, 0 < s z a n) ∧
    (∀ a n, AEMeasurable (fun z => s z a n) Φ.law) ∧ DiskCoupled Φ (FineAt AllFine Φ s) :=
  ⟨fun z a n => modulus Φ z a (8 * n + 8), fun _ _ _ => mod_pos .., fun a n => P1418.Gap1_of Ω Z T Φ hΦ a _,
    points_at P481.CapSphere_of (dart_coupled P1418.Gap1_of P1419.Gap2_of P1420.Gap3_of hM hΦ h0)⟩

end CriticalFK.P1698
