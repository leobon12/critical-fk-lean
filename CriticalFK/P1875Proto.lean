import CriticalFK.P1875Lib
import CriticalFK.P1875Meas
import CriticalFK.P1467Select
import CriticalFK.P566Core
import CriticalFK.P565Fields
import CriticalFK.P701Zoom
import CriticalFK.P701Area

/-! P1875: with positive probability the prototype ring has a good shortcut, read from the near fields and the profiles; Borel choice. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1875
open I01 P567 P1465 S17 P373

theorem mem_plc₂ {r : CapShape} (h : r.Geometry) {z : ℂ} {ρ t : ℝ} (hρ : 0 < ρ) (ht : 0 < t) (i : Piece r.bins) {p : ℂ} :
    p ∈ (plc z ρ (plc 10 t (cellWin r i)) : Set ℂ) ↔ ∃ w ∈ cell r i, mv z ρ (mv 10 t w) = p := by
  rw [mem_plc_iff hρ]
  constructor
  · rintro ⟨_, hw, rfl⟩
    obtain ⟨w, hw', rfl⟩ := (mem_plc_iff ht).1 hw
    rw [cellWin_eq h] at hw'
    exact ⟨w, hw', rfl⟩
  · rintro ⟨w, hw, rfl⟩
    rw [← cellWin_eq h] at hw
    exact ⟨_, (mem_plc ht).2 hw, rfl⟩

/-- Distances in the pieces of a shape, seen at the place (10,t) of a place (z,ρ). -/
theorem cell_metric {ξ : Ioi (0:ℝ)} {D : ST2.DGMetric} (hD : ST2.IsCriticalDG ξ D) {Ω : Type} [MeasurableSpace Ω]
    {x : OrdinaryData Ω} (hx : IsOrdinaryExtraction x) {r : CapShape} (h : r.Geometry) (z : ℂ) {ρ t : ℝ} (hρ : 0 < ρ) (ht : 0 < t)
    (τ : ℝ) (hO : ∀ i, ∀ w ∈ cell r i, mv z ρ (mv 10 t w) ∈ (prototypeChart.1 : Set ℂ)) :
    ∀ᵐ ω ∂x.law, ∀ i, ∀ (J : S10.AuxiliaryField) (u v : ℂ) (p q : prototypeChart.1), p.1 = mv z ρ (mv 10 t u) →
      q.1 = mv z ρ (mv 10 t v) →
      P02.internalDistance (x.metric ξ D ω) {p | ∃ w ∈ cell r i, mv z ρ (mv 10 t w) = p.1} p q =
        ENNReal.ofReal (Real.exp (-(ξ.val * τ))) *
          ld ξ D (plc 10 t (cellWin r i)) (zoomFields z ρ τ (x.field ω, J)).1 (mv 10 t u) (mv 10 t v) := by
  rw [ae_all_iff]
  intro i
  have hO' : (plc z ρ (plc 10 t (cellWin r i)) : Set ℂ) ⊆ prototypeChart.1 := fun p hp => by
    obtain ⟨w, hw, rfl⟩ := (mem_plc₂ h hρ ht i).1 hp
    exact hO i w hw
  have hset : {p : prototypeChart.1 | p.1 ∈ (plc z ρ (plc 10 t (cellWin r i)) : Set ℂ)} =
      {p | ∃ w ∈ cell r i, mv z ρ (mv 10 t w) = p.1} := by
    ext p; exact mem_plc₂ h hρ ht i
  filter_upwards [place_ld hD hx z hρ τ (plc 10 t (cellWin r i)) hO'] with ω h J u v p q hp hq
  rw [← hset]
  exact h J _ _ p q hp hq

theorem mem_at10 {X : Set ℂ} {p : prototypeChart.1} : p ∈ at10 X ↔ p.1 - 10 ∈ X := Iff.rfl

/-- A countable dense set of tests in the ball of the tip. -/
def net (r : CapShape) (k : Fin r.bins) (j : Fin 2) : Set ℂ :=
  Metric.ball (r.tip k j) r.rad ∩ (TopologicalSpace.exists_countable_dense ℂ).choose

theorem net_countable (r : CapShape) (k : Fin r.bins) (j : Fin 2) : (net r k j).Countable :=
  (TopologicalSpace.exists_countable_dense ℂ).choose_spec.1.mono inter_subset_right

theorem net_dense (r : CapShape) (k : Fin r.bins) (j : Fin 2) : Metric.ball (r.tip k j) r.rad ⊆ closure (net r k j) :=
  (TopologicalSpace.exists_countable_dense ℂ).choose_spec.2.open_subset_closure_inter Metric.isOpen_ball

/-- The window of the near read. -/
def near : Window := ⟨Metric.ball 10 5, Metric.isOpen_ball⟩

theorem mv_band {t : ℝ} (ht : 0 < t) {w : ℂ} (hw : w ∈ H20.band 1) : dist (mv 10 t w) 10 < 4 * t := by
  have : ‖w‖ < 4 := by simpa using hw.2
  rw [dist_eq_norm, mv, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.le]
  nlinarith

theorem plc_le {r : CapShape} (h : r.Geometry) (h1 : r.scale = 1) {t R : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (hR : 4 ≤ R)
    (i : Piece r.bins) : plc 10 t (cellWin r i) ≤ ⟨Metric.ball 10 R, Metric.isOpen_ball⟩ := by
  intro p hp
  obtain ⟨w, hw, rfl⟩ := (mem_plc_iff ht).1 hp
  rw [cellWin_eq h] at hw
  have := mv_band ht (cell_band h h1 i hw)
  change dist _ _ < R
  linarith

theorem mv_one (w : ℂ) : mv 10 1 w = w + 10 := by simp [mv, add_comm]

theorem mem_buffer_iff {p : prototypeChart.1} : p ∈ P1464.buffer ↔ p.1 - 10 ∈ H20.band 1 := by
  rw [← band_iff]
  exact ⟨fun h => ⟨p, h, rfl⟩, P1464.mem_buffer⟩

variable {Ω : Type} [MeasurableSpace Ω]

/-- One robust shortcut and one bin which serves its rectangle: a good datum. -/
theorem good_of_serves {x : OrdinaryData Ω} {ξ : Ioi (0:ℝ)} {D : ST2.DGMetric} {r : CapShape} (hr : r.Geometry) (hr1 : r.scale = 1)
    {C : Fin r.bins → Set ℂ} (hC : ∀ k, IsCompact (C k) ∧ C k ⊆ r.V k) {c₁ : ℝ≥0} {a A e d δ : ℝ} {l : ℤ}
    {ω : OrdinaryFieldSample Ω}
    (hm : ∀ i, ∀ (J : S10.AuxiliaryField) (u v : ℂ) (p q : prototypeChart.1), p.1 = mv 0 1 (mv 10 1 u) → q.1 = mv 0 1 (mv 10 1 v) →
      P02.internalDistance (x.metric ξ D ω.1) {p | ∃ w ∈ cell r i, mv 0 1 (mv 10 1 w) = p.1} p q =
        ENNReal.ofReal (Real.exp (-(ξ.val * 0))) *
          ld ξ D (plc 10 1 (cellWin r i)) (zoomFields 0 1 0 (x.field ω.1, J)).1 (mv 10 1 u) (mv 10 1 v))
    {v : OrdinaryShortcutDatum} (hv : v.Valid x ξ D d δ c₁ l ω.1)
    (ha : ENNReal.ofReal a ≤ P02.internalDistance (x.metric ξ D ω.1) P1464.buffer v.source v.target)
    (hA : P02.internalDistance (x.metric ξ D ω.1) P1464.buffer v.source v.target ≤ ENNReal.ofReal A) {k : Fin r.bins}
    (hs : Serves r C e (x.metric ξ D ω.1) v.rectangle v.source v.target k) :
    Good ξ D r C (net r) c₁ a A e 1 (nearRead x ξ.val l ω).1.1 (nearRead x ξ.val l ω).2.2
      (k, v.source.1 - 10, v.target.1 - 10, v.budget) := by
  obtain ⟨-, h1, h2, h3, h4⟩ := hv
  obtain ⟨g1, g2, g3, g4⟩ := hs
  have hz : zoomFields 0 1 0 (x.field ω.1, ω.2.1) = (x.field ω.1, ω.2.1) := by
    rw [P701.zoom_id]; refine Prod.ext ?_ rfl
    change shift _ _ = _
    rw [P701.shift_zero']
  have key (i : Piece r.bins) (p q : prototypeChart.1) :
      ld ξ D (plc 10 1 (cellWin r i)) (nearRead x ξ.val l ω).1.1 (mv 10 1 (p.1 - 10)) (mv 10 1 (q.1 - 10)) =
        P02.internalDistance (x.metric ξ D ω.1) (at10 (cell r i)) p q := by
    have e1 (p : prototypeChart.1) : p.1 = mv 0 1 (mv 10 1 (p.1 - 10)) := by simp [mv]
    have e2 : at10 (cell r i) = {p | ∃ w ∈ cell r i, mv 0 1 (mv 10 1 w) = p.1} := by
      ext p
      constructor
      · exact fun h => ⟨_, h, (e1 p).symm⟩
      · rintro ⟨w, hw, he⟩
        have : p.1 - 10 = w := by rw [← he]; simp [mv]
        rw [mem_at10, this]; exact hw
    rw [e2, hm i ω.2.1 _ _ p q (e1 p) (e1 q), hz, mul_zero, neg_zero, Real.exp_zero, ENNReal.ofReal_one, one_mul]
    exact ld_restrict ξ D (plc_le hr hr1 one_pos le_rfl (by norm_num) i) _ _ _
  have eb : at10 (cell r (.inl ())) = P1464.buffer := by
    ext p; exact mem_buffer_iff.symm
  refine ⟨⟨g2, ⟨g1 _ h1.1, g1 _ h2.1⟩, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · exact ha.trans_eq (by rw [← eb]; exact (key _ _ _).symm)
  · exact Eq.trans_le (by rw [← eb]; exact key _ _ _) hA
  · exact (key (.inr (.inl k)) _ _).trans_le g3
  · intro j w hw
    have hwb : w ∈ Metric.ball (r.tip k j) r.rad := hw.1
    have hch : w + 10 ∈ (prototypeChart.1 : Set ℂ) := P1464.band_subset_chart (band_iff.2 (by
      rw [add_sub_cancel_right]
      exact cell_band hr hr1 (.inr (.inr (k, j))) (Metric.ball_subset_ball hr.2.2.1.2 hwb)))
    have h5 := key (.inr (.inr (k, j))) ⟨w + 10, hch⟩ (![v.source, v.target] j)
    have h6 : ![v.source.1 - 10, v.target.1 - 10] j = (![v.source, v.target] j).1 - 10 := by fin_cases j <;> rfl
    simp only [add_sub_cancel_right] at h5
    change ld _ _ _ _ _ (mv 10 1 (![v.source.1 - 10, v.target.1 - 10] j)) ≤ _
    rw [h6]
    refine h5.trans_le (g4 j _ ?_)
    rw [mem_at10]
    change w + 10 - 10 ∈ _
    rwa [add_sub_cancel_right]
  · refine h4.trans_eq ?_
    congr 1
    rw [← show at10 (cell r (.inl ())) = S17.buffer shellGeometry prototypeShell from eb]
    exact (key _ _ _).symm
  · intro c hc h5 h6 h7
    have e0 : (nearRead x ξ.val l ω).2.2 (endTest c) = (ordinaryProfiles x ξ.val l ω.1).2 (endTest c) := by
      change (ordinaryProfiles x ξ.val l ω.1).2 (supportCoordinate _ _) = _
      rw [supportCoordinate_exact]
      refine hc.trans ?_
      rintro _ ⟨w, hw, rfl⟩
      have := mv_band one_pos hw
      rw [Metric.mem_closedBall]; linarith
    rw [e0]
    have e3 (z : ℂ) : mv 10 1 (z - 10) = z := by rw [mv_one, sub_add_cancel]
    rw [e3] at h5 h6
    refine profile_le ((certificate_iff _ _ _ _ _ _).1 h3).2.2.2 ⟨h5, h6, ?_⟩
    rintro _ ⟨p, hp, rfl⟩
    have := h7 _ (g1 _ hp)
    rw [e3] at this
    exact this

end CriticalFK.P1875
