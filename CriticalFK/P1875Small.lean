import CriticalFK.P1875Pick
import CriticalFK.P1875Local

/-! P1875: the good shortcut at the small place (10,t), read from the fields in the ball `big` and from the profiles of the tests
in `closedBall 10 (5 t)`; Borel sets, one for each bin. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1875
open I01 P567 P1465

theorem chart_of_ne {p : ℂ} (h0 : p ≠ 0) (h1 : p ≠ 1) : p ∈ (prototypeChart.1 : Set ℂ) := by
  have e : (S01.sampledPlaneWindow : Set ℂ) = ({0, 1} : Set ℂ)ᶜ :=
    (Set.toFinite ({0, 1} : Set ℂ)).isClosed.isOpen_compl.interior_eq
  change p ∈ (S01.sampledPlaneWindow : Set ℂ)
  rw [e]; simp [h0, h1]

theorem small_eq (t : ℝ) (w : ℂ) : mv (10 - 10 * t) t (mv 10 1 w) = mv 10 t w := by unfold mv; push_cast; ring

theorem small_chart {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) {w : ℂ} (hw : w ∈ H20.band 1) : mv 10 t w ∈ (prototypeChart.1 : Set ℂ) := by
  have h := mv_band ht hw
  refine chart_of_ne ?_ ?_ <;> rintro h1 <;> rw [h1] at h <;> norm_num [dist_eq_norm] at h <;> linarith

/-- The metric seen at the small place is the metric at the place (10,t). -/
theorem small_ld {ξ : Ioi (0:ℝ)} {D : ST2.DGMetric} (hD : ST2.IsCriticalDG ξ D) {Ω : Type} [MeasurableSpace Ω]
    {x : OrdinaryData Ω} (hx : IsOrdinaryExtraction x) {r : CapShape} (hr : r.Geometry) (hr1 : r.scale = 1) {t : ℝ} (ht : 0 < t)
    (ht1 : t ≤ 1) : ∀ᵐ ω ∂x.law, ∀ i, ∀ (J : S10.AuxiliaryField), ∀ u ∈ H20.band 1, ∀ v ∈ H20.band 1,
      ld ξ D (plc 10 1 (cellWin r i)) (zoomFields (10 - 10 * t) t 0 (x.field ω, J)).1 (mv 10 1 u) (mv 10 1 v) =
        ld ξ D (plc 10 t (cellWin r i)) (x.field ω) (mv 10 t u) (mv 10 t v) := by
  have e1 (w : ℂ) : mv 0 1 (mv 10 t w) = mv 10 t w := by simp [mv]
  filter_upwards [cell_metric hD hx hr (10 - 10 * t) ht one_pos 0
      (fun i w hw => by rw [small_eq]; exact small_chart ht ht1 (cell_band hr hr1 i hw)),
    cell_metric hD hx hr 0 one_pos ht 0
      (fun i w hw => by rw [e1]; exact small_chart ht ht1 (cell_band hr hr1 i hw))] with ω h1 h2 i J u hu v hv
  have h3 := h1 i J u v ⟨_, small_chart ht ht1 hu⟩ ⟨_, small_chart ht ht1 hv⟩ (small_eq t u).symm (small_eq t v).symm
  have h4 := h2 i J u v ⟨_, small_chart ht ht1 hu⟩ ⟨_, small_chart ht ht1 hv⟩ (e1 u).symm (e1 v).symm
  have hz : (zoomFields 0 ((1:ℝ):ℂ) 0 (x.field ω, J)).1 = x.field ω := by rw [Complex.ofReal_one, P701.zoom_id]; exact P701.shift_zero' _
  rw [hz] at h4
  simp only [mul_zero, neg_zero, Real.exp_zero, ENNReal.ofReal_one, one_mul, e1, small_eq] at h3 h4
  exact h3.symm.trans h4

theorem Fits.congr {r : CapShape} (hr : r.Geometry) (hr1 : r.scale = 1) {C : Fin r.bins → Set ℂ} (hC : ∀ k, C k ⊆ r.V k)
    {c₁ : ℝ≥0} {a A e : ℝ} {δ δ' : Piece r.bins → ℂ → ℂ → ℝ≥0∞}
    (h : ∀ i, ∀ u ∈ H20.band 1, ∀ v ∈ H20.band 1, δ i u v = δ' i u v) {k : Fin r.bins} {P Q : ℂ} {T : ℝ≥0}
    (hf : Fits r C (net r) c₁ a A e δ k P Q T) : Fits r C (net r) c₁ a A e δ' k P Q T := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hf
  have hV := cell_band hr hr1 (.inr (.inl k))
  have hP := hV (hC k h2.1)
  have hQ := hV (hC k h2.2)
  rw [h _ _ hP _ hQ] at h3 h4 h5 h7
  refine ⟨h1, h2, h3, h4, h5, fun j w hw => ?_, h7⟩
  rw [← h _ _ (cell_band hr hr1 (.inr (.inr (k, j))) (Metric.ball_subset_ball hr.2.2.1.2 hw.1)) _ (by fin_cases j <;> assumption)]
  exact h6 j w hw

theorem support_place {t R : ℝ} (ht : 0 < t) (hR : 4 * t ≤ R) {q : ℕ} (hq : testSupport q ⊆ mv 10 t '' H20.band 1) :
    supportCoordinate (Metric.closedBall 10 R) q = q := by
  refine supportCoordinate_exact _ _ (hq.trans ?_)
  rintro _ ⟨w, hw, rfl⟩
  have := mv_band ht hw
  rw [Metric.mem_closedBall]; linarith

variable {Ω : Type} [MeasurableSpace Ω]

/-- The read of the small place: fields in `big`, profiles in `closedBall 10 (5 t)`. -/
def tinyRead (x : OrdinaryData Ω) (ξ : ℝ) (l : ℤ) (t : ℝ) (ω : OrdinaryFieldSample Ω) : S15.LocalPair big × PassageProfiles :=
  (S16.localFields big (ordinaryFields x ω), P705.readTests (Metric.closedBall 10 (5 * t)) (ordinaryProfiles x ξ l ω.1))

theorem tinyRead_measurable {x : OrdinaryData Ω} (hx : IsOrdinaryExtraction x) (ξ : ℝ) (l : ℤ) (t : ℝ) :
    Measurable (tinyRead x ξ l t) :=
  ((P589.localFields_measurable _).comp (P545.ordinaryFields_measurable hx)).prodMk
    ((P705.readTests_measurable _).comp ((P545.ordinaryProfiles_measurable hx ξ l).comp measurable_fst))

theorem tiny_of_small {x : OrdinaryData Ω} {ξ : Ioi (0:ℝ)} {D : ST2.DGMetric} {r : CapShape} (hr : r.Geometry) (hr1 : r.scale = 1)
    {C : Fin r.bins → Set ℂ} (hC : ∀ k, IsCompact (C k) ∧ C k ⊆ r.V k) {c₁ : ℝ≥0} {a A e t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) {l : ℤ}
    {ω : OrdinaryFieldSample Ω}
    (hm : ∀ i, ∀ (J : S10.AuxiliaryField), ∀ u ∈ H20.band 1, ∀ v ∈ H20.band 1,
      ld ξ D (plc 10 1 (cellWin r i)) (zoomFields (10 - 10 * t) t 0 (x.field ω.1, J)).1 (mv 10 1 u) (mv 10 1 v) =
        ld ξ D (plc 10 t (cellWin r i)) (x.field ω.1) (mv 10 t u) (mv 10 t v)) {v : Datum r.bins}
    (h : Good ξ D r C (net r) c₁ a A e 1 (H20.smallRead x ξ.val l t ω).1.1 (H20.smallRead x ξ.val l t ω).2.2 v) :
    Good ξ D r C (net r) c₁ a A e t (tinyRead x ξ.val l t ω).1.1 (tinyRead x ξ.val l t ω).2.2 v := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨h1.congr hr hr1 (fun k => (hC k).2) fun i u hu v hv => ?_, ?_⟩
  · have e1 := ld_restrict ξ D (plc_le hr hr1 one_pos le_rfl (by norm_num : (4:ℝ) ≤ 5) i)
      (zoomFields (10 - 10 * t) t 0 (x.field ω.1, ω.2.1)).1 (mv 10 1 u) (mv 10 1 v)
    have e2 := ld_restrict ξ D (plc_le hr hr1 ht ht1 (by norm_num : (4:ℝ) ≤ 8) i) (x.field ω.1) (mv 10 t u) (mv 10 t v)
    exact e1.trans ((hm i ω.2.1 u hu v hv).trans e2.symm)
  · have h3 : Cert 10 1 (movedTest (10 - 10 * t) t (ordinaryProfiles x ξ.val l ω.1).2) (C v.1) v.2.1 v.2.2.1 v.2.2.2 :=
      h2.congr fun q hq => by
        change _ = movedTest _ _ _ (supportCoordinate _ _)
        rw [support_place one_pos (by norm_num) hq]
    have hV := cell_band hr hr1 (.inr (.inl v.1))
    have h4 := h3.move (hC _).1 ((hC _).2.trans hV) h1.2.1.1 h1.2.1.2 one_pos
    have e : mv (10 - 10 * t) t 10 = 10 := by unfold mv; ring
    rw [e, mul_one] at h4
    refine h4.congr fun q hq => ?_
    change (ordinaryProfiles x ξ.val l ω.1).2 (supportCoordinate _ _) = _
    rw [support_place ht (by linarith) hq]

end CriticalFK.P1875
