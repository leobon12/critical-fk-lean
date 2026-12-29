import CriticalFK.H20Assembly
import CriticalFK.P567Plan

/-! H20: the plan of Lemma 9.6 with the repaired gaps 5, 6, 8 (`H20Defs`: caps at scale t). Gaps 1, 2, 3, 4, 7 are the texts of P567. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.H20
open I01 P567

/-- Mass inside a wall at a small place: `H20.SmallWalls`. Choose R with a whole wall around closedBall 10 5 inside ball 10 R up to
probability p/4 (`I01.WholeWallExhaustion`), t of the order 1/R, and draw the marks 0 and 1 anew far away. -/
def Gap5 : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] [StandardBorelSpace Ω] (x : OrdinaryExtractions Ω) (ξ : ℝ), SmallWalls x.val ξ

/-- Shortcuts with one local success law at all mark-free places, caps at the scale t of `SmallWalls`. -/
def Gap6 : Prop :=
  ∀ (ξ : Ioi (0:ℝ)) (D : ST2.DGMetric), ST2.IsCriticalDG ξ D →
    ∀ (Ω : Type) [MeasurableSpace Ω] [StandardBorelSpace Ω] (x : OrdinaryExtractions Ω), SmallWalls x.val ξ.val →
    ∀ (c₁ : ℝ≥0) (d δ p : ℝ), 0 < d → 0 < δ → d + δ < (shellGeometry.outer - shellGeometry.inner) / 100 → 0 < p → p < 1 →
    ∃ a A : ℝ, 0 < a ∧ a < A ∧ ∀ e : ℝ, 0 < e → ∃ (r : CapShape) (p₂ : ℝ), r.Geometry ∧ 0 < p₂ ∧
      ∀ l : ℤ, ENNReal.ofReal p ≤ x.val.law (ordinaryShortcutEvent x.val ξ D d δ c₁ l) → Able x.val ξ D c₁ r a A e p₂ l

/-- The metric effect of the recipes, caps in `band r.scale` (contained in the ball of radius 4). -/
def Gap8 : Prop :=
  ∀ (ξ : Ioi (0:ℝ)) (D : ST2.DGMetric), ST2.IsCriticalDG ξ D →
    ∀ (Ω : Type) [MeasurableSpace Ω] [StandardBorelSpace Ω] (x : OrdinaryExtractions Ω) (a A e η : ℝ) (r : CapShape)
      (M : ℕ) (z : Fin M → ℂ) (s : ℝ), 0 < a → a < A → 0 < e → e ≤ a/16 → 0 < η → r.Geometry → Packed z s →
    ∃ (m : ℕ) (B a' dm : ℝ), 0 < B ∧ 0 < a' ∧ 0 < dm ∧ ∀ H : Finset ℚ,
      ∃ (L : P567.Layout) (comp : Fin (L.count+1) → Fin M) (bin : Fin (L.count+1) → Fin r.bins)
        (Reg : Set (S15.LocalPair shellWindow)) (M₀ : ℝ), L.Admissible ∧ (∀ α, L.slot α = comp α) ∧
        (∀ α, L.region α = (fun w => z (comp α) + s * w) '' r.V (bin α)) ∧ MeasurableSet Reg ∧
        fieldLaw x.val {F | S15.zoomPair shellWindow 10 1 0 F.1 F.2 ∉ Reg} ≤ ENNReal.ofReal η ∧
        Works x.val ξ D r a A e z s m B a' dm H L comp bin Reg M₀

theorem L9_6_shells_actual_plan (h1 : CriticalFK.P567.Gap1) (h2 : CriticalFK.P567.Gap2) (h3 : CriticalFK.P567.Gap3)
    (h4 : CriticalFK.P567.Gap4) (h5 : CriticalFK.H20.Gap5) (h6 : CriticalFK.H20.Gap6) (h7 : CriticalFK.P567.Gap7)
    (h8 : CriticalFK.H20.Gap8) (hdens : CriticalFK.I01.L9_5_density_actual)
    (hin : CriticalFK.I01.OrdinaryShortcutInput) (hreal : CriticalFK.I01.OrdinaryProposalRealization_repaired) :
    CriticalFK.I01.L9_6_shells_actual := by
  intro ξ D hD Ω _ _ x hu h0 hfin hgap
  refine ⟨1/4, by norm_num, fun q hq => ?_⟩
  have hx := x.property.1
  obtain ⟨c₁, d, δ, p, -, hcC, hd, hδ, hsize, hp, hp1, hlab⟩ := shortcut_labels_of hdens ξ D hD Ω x hu h0 hfin hgap
  obtain ⟨hE, hpos, hreg⟩ := P570.regular_ae (P570.coverInput_of hin) hD x hfin
  obtain ⟨a, A, ha, haA, hcap⟩ := h6 ξ D hD Ω x (h5 Ω x ξ.val) c₁ d δ p hd hδ hsize hp hp1
  set C : ℝ≥0 := ((x.val.comparison ξ D).C 0).toNNReal with hCdef
  have hc : c₁ < C := by
    rw [← ENNReal.coe_lt_coe, hCdef, ENNReal.coe_toNNReal hfin.ne]; exact hcC
  have hc' : (0:ℝ) < C - c₁ := sub_pos.2 (by exact_mod_cast hc)
  have hC0 : (0:ℝ) < C := lt_of_le_of_lt c₁.coe_nonneg (by exact_mod_cast hc)
  obtain ⟨e, he, he'⟩ := exists_between (lt_min (show 0 < a/16 by positivity) (show 0 < ((C:ℝ) - c₁) * a / (16 * C) by positivity))
  obtain ⟨r, p₂, hr, hp₂, hable⟩ := hcap e he
  obtain ⟨M, z, s, hz, hamp⟩ := h7 Ω x p₂ q hp₂ hq
  obtain ⟨m, B, a', dm, hB, ha', hdm, hH⟩ := h8 ξ D hD Ω x a A e (q/2) r M z s ha haA he
    (he'.le.trans (min_le_left _ _)) (by positivity) hr hz
  obtain ⟨H, hampH⟩ := hamp m
  obtain ⟨L, comp, bin, Reg, M₀, hL, hslot, hregion, hRm, hR, hW⟩ := hH H
  exact shells hx hreal hc hE hpos hreg hr ha he (he'.trans_le (min_le_right _ _)) hB ha' hdm hq hz.2.1
    (fun j v hv => by
      obtain ⟨a1, a2⟩ := hz.2.2.1 j hv
      exact ⟨by linarith, by linarith⟩)
    hampH ((hlab m).mono fun N ⟨G, g1, g2⟩ => ⟨G, g1, fun i hi => hable _ (g2 i hi)⟩) hL hslot hregion hRm hR hW
    (transport_of h1 hx (h3 Ω x.val hx (h2 Ω x.val hx)) (h4 Ω x ξ.val) hL)

end CriticalFK.H20

