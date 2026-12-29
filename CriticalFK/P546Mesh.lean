import CriticalFK.P546Near
import CriticalFK.S17StatementsChains
import CriticalFK.S17StatementsCertificates

/-! P546 (K39). The general theorems with `S17.VanishingEdgeMesh`, applied to data which have only small edges near
compacts. Each statement is the old one with `S17.LocalEdgeMesh`; the old one is a hypothesis here. -/
noncomputable section
open Set Filter MeasureTheory Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P546
open S17

variable {Ω : Type} [MeasurableSpace Ω] {O : Window} {W : ℕ → Type} {μ : Measure Ω} {E : PassageData Ω O W}
  {D : Ω → P02.Distance O} {Q : Ω → ℕ → Set O}

theorem transfer_near (hQ : Exhausts Q) {g : S15.ShellGeometry} (hg : g.Valid) {up low : ℝ → ℤ → Set Ω}
    {ξ α q a b : ℝ} (h : ShellTransfer μ E D g up low ξ α q a b) :
    ShellTransfer μ (within E Q) D g up low ξ α q a b := by
  obtain ⟨κ, hκ, h⟩ := h
  refine ⟨κ, hκ, fun I G hI K hK => ⟨fun K₀ hK₀ hH => ?_, fun k hk hH => ?_⟩⟩
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ((h I G hI K hK).1 K₀ hK₀ hH)
      (fun _ => zero_le) fun N => measure_mono fun ω hω ⟨S, h1, h2⟩ => hω ⟨S, h1, upperCover_near hQ hg h2⟩
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ((h I G hI K hK).2 k hk hH)
      (fun _ => zero_le) fun N => measure_mono fun ω hω ⟨S, h1, h2⟩ => hω ⟨S, h1, lowerCover_near h2⟩

theorem upper_near (hQ : Exhausts Q) {C : ℝ≥0} : Upper μ (within E Q) D C ↔ Upper μ E D C :=
  ⟨fun h => h.mono fun _ => upperAt_of_near, fun h => h.mono fun _ => upperAt_near hQ⟩

theorem lower_near (hQ : Exhausts Q) {c : ℝ≥0} : Lower μ (within E Q) D c ↔ Lower μ E D c :=
  ⟨fun h => h.mono fun _ => lowerAt_of_near hQ, fun h => h.mono fun _ => lowerAt_near⟩

/-- `S17.L9_2_upper` with the local edge mesh. -/
theorem upper_local (hold : L9_2_upper) {g : S15.ShellGeometry} {up low : ℝ → ℤ → Set Ω} {ξ α q a b : ℝ}
    (hμ : IsProbabilityMeasure μ) (hD : Measurable D) (hsp : Splicing E) (hpu : E.PositiveUnits) (hg : g.Valid)
    (hξ : 0 < ξ) (hα : 0 < α) (hα1 : α ≤ 1) (hq : 0 < q) (hq1 : q < 1) (ha : 0 < a) (hb : 0 < b)
    (hreg : ∀ᵐ ω ∂μ, P02.IsLocalLengthMetric (D ω) ∧ LocalEdgeMesh E ω)
    (hT : ShellTransfer μ E D g up low ξ α q a b) (I : Set ℕ) (G : ℕ → Finset ℤ) (K₀ : ℝ)
    (hI : ∀ J, ∃ N ∈ I, J ≤ N) (hK₀ : 0 < K₀) (hH : ∀ N ∈ I, HighLabels μ (up K₀) α q N (G N)) :
    Upper μ E D (Real.toNNReal (K₀ / a)) ∧ ∀ᵐ ω ∂μ, SmallCircuitsAt E ω := by
  obtain ⟨Q, hQ, hmesh⟩ := exists_near hsp.1
  obtain ⟨h1, h2⟩ := hold Ω O W μ (within E Q) D g up low ξ α q a b hμ hD (within_splicing hsp) hpu hg hξ hα hα1
    hq hq1 ha hb (hreg.mono fun ω h => ⟨h.1, hmesh ω h.2⟩) (transfer_near hQ hg hT) I G K₀ hI hK₀ hH
  exact ⟨(upper_near hQ).1 h1, h2.mono fun _ => circuits_of_near⟩

/-- `S17.L9_2_lower` with the local edge mesh. -/
theorem lower_local (hold : L9_2_lower) {g : S15.ShellGeometry} {up low : ℝ → ℤ → Set Ω} {ξ α q a b : ℝ}
    (hμ : IsProbabilityMeasure μ) (hD : Measurable D) (hsp : Splicing E) (hpu : E.PositiveUnits) (hg : g.Valid)
    (hgo : g.outer + 2 * g.clearance < g.enlargement)
    (hξ : 0 < ξ) (hα : 0 < α) (hα1 : α ≤ 1) (hq : 0 < q) (hq1 : q < 1) (ha : 0 < a) (hb : 0 < b)
    (hreg : ∀ᵐ ω ∂μ, P02.IsLocalLengthMetric (D ω) ∧ LocalEdgeMesh E ω)
    (hT : ShellTransfer μ E D g up low ξ α q a b) (I : Set ℕ) (G : ℕ → Finset ℤ) (k : ℝ)
    (hI : ∀ J, ∃ N ∈ I, J ≤ N) (hk : 0 < k) (hH : ∀ N ∈ I, HighLabels μ (low k) α q N (G N)) :
    Lower μ E D (Real.toNNReal (k / b)) := by
  obtain ⟨Q, hQ, hmesh⟩ := exists_near hsp.1
  exact (lower_near hQ).1 (hold Ω O W μ (within E Q) D g up low ξ α q a b hμ hD (within_splicing hsp) hpu hg hgo hξ
    hα hα1 hq hq1 ha hb (hreg.mono fun ω h => ⟨h.1, hmesh ω h.2⟩) (transfer_near hQ hg hT) I G k hI hk hH)

/-- `S17.U9_factor_order` with the local edge mesh. -/
theorem factor_order_local (hold : U9_factor_order) (hμ : IsProbabilityMeasure μ) (hO : Nonempty O)
    (hsp : Splicing E) (hpu : E.PositiveUnits)
    (hreg : ∀ᵐ ω ∂μ, P02.IsLocalLengthMetric (D ω) ∧ LocalEdgeMesh E ω) (C : ℝ≥0) (hC : Upper μ E D C) :
    0 ≤ S18.lowerOptimum (finiteLower μ E D) ∧ S18.lowerOptimum (finiteLower μ E D) ≤ (C : ℝ≥0∞) := by
  obtain ⟨Q, hQ, hmesh⟩ := exists_near hsp.1
  have h := hold Ω O W μ (within E Q) D hμ hO (within_splicing hsp) hpu
    (hreg.mono fun ω h => ⟨h.1, hmesh ω h.2⟩) C ((upper_near hQ).2 hC)
  have he : finiteLower μ (within E Q) D = finiteLower μ E D := funext fun a => by
    simp only [finiteLower, lower_near hQ]
  rwa [he] at h

/-- `S17.L9_4_continuity` with the local edge mesh. -/
theorem continuity_local (hold : L9_4_continuity) (hsp : Splicing E) (hpu : E.PositiveUnits) (hdiv : E.DivergingUnits)
    (hreg : ∀ᵐ ω ∂μ, P02.IsLocalLengthMetric (D ω) ∧ LocalEdgeMesh E ω ∧ SmallCircuitsAt E ω)
    (C : ℝ≥0) (hC : Upper μ E D C) : ∀ᵐ ω ∂μ, ∀ U : Set O, IsOpen U → ∀ x ∈ U,
      (∀ y ∈ connectedComponentIn U x, ∀ z ∈ connectedComponentIn U x,
        F_U E ω U y z < ∞ ∧ F_U E ω U y z = F_U E ω U z y) ∧
      ContinuousOn (fun p : O × O => F_U E ω U p.1 p.2)
        ((connectedComponentIn U x) ×ˢ (connectedComponentIn U x)) ∧
      ∀ K : Set (O × O), IsCompact K → K ⊆ (connectedComponentIn U x) ×ˢ (connectedComponentIn U x) →
        UniformContinuousOn (fun p : O × O => (F_U E ω U p.1 p.2).toReal) K := by
  obtain ⟨Q, hQ, hmesh⟩ := exists_near hsp.1
  have h := hold Ω O W μ (within E Q) D (within_splicing hsp) hpu hdiv
    (hreg.mono fun ω h => ⟨h.1, hmesh ω h.2.1, circuits_near hQ h.2.2⟩) C ((upper_near hQ).2 hC)
  simpa only [F_U_near hsp.1 hQ] using h

end CriticalFK.P546
