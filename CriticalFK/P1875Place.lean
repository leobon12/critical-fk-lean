import CriticalFK.P1875Small

/-! P1875: a good datum at the small place, read through the zoom of a place s, is a shortcut of the shell s for the shrunk shape. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical Pointwise
namespace CriticalFK.P1875
open I01 P567 P1465

theorem place_mv (c : ℂ) (ρ t : ℝ) (w : ℂ) : mv (c - 10 * ρ) ρ (mv 10 t w) = mv c (ρ * t) w := by unfold mv; push_cast; ring

theorem placed_eq (s : S15.Shell) (t : ℝ) (X : Set ℂ) :
    placed s (t • X) = {p : Chart | ∃ w ∈ X, mv (s.center - 10 * s.radius) s.radius (mv 10 t w) = p.1} := by
  rw [placed_smul]; simp only [place_mv]; rfl

theorem weight_exp (ξ : ℝ) (l : ℤ) : Real.exp (-(ξ * (l * Real.log 2))) = S18.weight ξ l := by
  rw [Real.exp_neg]; exact (eq_inv_of_mul_eq_one_left (P1746.weight_eq ξ l)).symm

theorem place_chart {c : ℂ} {ρ : ℝ} (hρ : 0 < ρ) (hM : MarkFree (Metric.closedBall c (8 * ρ))) {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1)
    {w : ℂ} (hw : w ∈ H20.band 1) : mv (c - 10 * ρ) ρ (mv 10 t w) ∈ (prototypeChart.1 : Set ℂ) := by
  have h : mv (c - 10 * ρ) ρ (mv 10 t w) ∈ Metric.closedBall c (8 * ρ) := by
    have h4 : ‖w‖ < 4 := by simpa using hw.2
    rw [place_mv, Metric.mem_closedBall, dist_eq_norm, mv, add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
    have : t * ‖w‖ ≤ 1 * 4 := mul_le_mul ht1 h4.le (norm_nonneg _) one_pos.le
    nlinarith
  exact chart_of_ne (fun h0 => hM.2.1 (h0 ▸ h)) (fun h1 => hM.2.2 (h1 ▸ h))

variable {Ω : Type} [MeasurableSpace Ω]

theorem placed_of_good {x : OrdinaryData Ω} (hu : ∀ j, 0 < x.unit j) {ξ : Ioi (0:ℝ)} {D : ST2.DGMetric} {r : CapShape}
    (hr : r.Geometry) (hr1 : r.scale = 1) {C : Fin r.bins → Set ℂ} (hC : ∀ k, IsCompact (C k) ∧ C k ⊆ r.V k) {c₁ : ℝ≥0}
    {a A e t R : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (hR : 4 * t ≤ R) {s : S15.Shell} (hs : 0 < s.radius)
    (hM : MarkFree (Metric.closedBall s.center (8 * s.radius))) {ω : OrdinaryFieldSample Ω} (hn : x.NormalizedComparison 0 ω.1)
    (hm : ∀ i, ∀ (J : S10.AuxiliaryField) (u v : ℂ) (p q : prototypeChart.1),
      p.1 = mv (s.center - 10 * s.radius) s.radius (mv 10 t u) → q.1 = mv (s.center - 10 * s.radius) s.radius (mv 10 t v) →
      P02.internalDistance (x.metric ξ D ω.1) {p | ∃ w ∈ cell r i, mv (s.center - 10 * s.radius) s.radius (mv 10 t w) = p.1} p q =
        ENNReal.ofReal (Real.exp (-(ξ.val * (s.label * Real.log 2)))) * ld ξ D (plc 10 t (cellWin r i))
          (zoomFields (s.center - 10 * s.radius) s.radius (s.label * Real.log 2) (x.field ω.1, J)).1 (mv 10 t u) (mv 10 t v))
    {v : Datum r.bins}
    (h : Good ξ D r C (net r) c₁ a A e t
      (S16.localFields big (zoomFields (s.center - 10 * s.radius) s.radius (s.label * Real.log 2) (ordinaryFields x ω))).1
      (P705.readMoved (s.center - 10 * s.radius) s.radius (Metric.closedBall 10 R) (ENNReal.ofReal (S18.weight ξ.val s.label))
        (ordinaryProfiles x ξ.val 0 ω.1)).2 v) :
    PlacedShortcut x ξ D c₁ (shrink r t) a A e s v.1 ω := by
  obtain ⟨k, P, Q, T⟩ := v
  obtain ⟨⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5, h6, h7, h8, h9⟩, h10⟩ := h
  dsimp only at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 ⊢
  set u := S18.weight ξ.val s.label
  have hu0 : 0 < u := P1746.weight_pos _ _
  have hV := cell_band hr hr1 (.inr (.inl k))
  have hch {w : ℂ} (hw : w ∈ H20.band 1) := place_chart hs hM ht ht1 hw
  have hP := hV ((hC k).2 h3)
  have hQ := hV ((hC k).2 h4)
  set z := s.center - 10 * s.radius with hz
  set f := (S16.localFields big (zoomFields z s.radius (s.label * Real.log 2) (ordinaryFields x ω))).1
  -- distances in the place
  have key (i : Piece r.bins) {w w' : ℂ} (hw : w ∈ H20.band 1) (hw' : w' ∈ H20.band 1) :
      P02.internalDistance (P569.fieldMetric ξ D (x.field ω.1)) (placed s (t • cell r i)) ⟨_, hch hw⟩ ⟨_, hch hw'⟩ =
        ENNReal.ofReal u * ld ξ D (plc 10 t (cellWin r i)) f (mv 10 t w) (mv 10 t w') := by
    rw [placed_eq]
    refine (hm i ω.2.1 w w' ⟨_, hch hw⟩ ⟨_, hch hw'⟩ rfl rfl).trans ?_
    rw [weight_exp]
    congr 1
    exact (ld_restrict ξ D (plc_le hr hr1 ht ht1 (by norm_num) i) _ _ _).symm
  have scale {b : ℝ} : ENNReal.ofReal (b * u) = ENNReal.ofReal u * ENNReal.ofReal b := by
    rw [mul_comm b, ENNReal.ofReal_mul hu0.le]
  have eball (j : Fin 2) (R' : ℝ) : Metric.ball ((shrink r t).tip k j) (t * R') = t • Metric.ball (r.tip k j) R' :=
    (ball_smul ht _ _).symm
  have eband : H20.band (shrink r t).scale = t • cell r (.inl ()) := (band_smul ht).symm
  have inside {X : Set ℂ} {w : ℂ} (hw : w ∈ X) (hwb : w ∈ H20.band 1) : (⟨_, hch hwb⟩ : Chart) ∈ placed s (t • X) := by
    rw [placed_eq]; exact ⟨w, hw, rfl⟩
  refine ⟨⟨_, hch hP⟩, ⟨_, hch hQ⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, Subtype.val ⁻¹' (mv s.center (s.radius * t) '' C k), T * u.toNNReal,
    ?_, ?_, ?_⟩
  · change _ ∈ placed s (Metric.ball ((shrink r t).tip k 0) (t * r.rad))
    rw [eball]; exact inside h1 hP
  · change _ ∈ placed s (Metric.ball ((shrink r t).tip k 1) (t * r.rad))
    rw [eball]; exact inside h2 hQ
  · rw [eband, key _ hP hQ, scale]; gcongr
  · rw [eband, key _ hP hQ, scale]; gcongr
  · change P02.internalDistance _ (placed s (t • cell r (.inr (.inl k)))) _ _ ≤ ENNReal.ofReal (r.corridor * u)
    rw [key _ hP hQ, scale]; gcongr
  · intro j y hy
    change y ∈ placed s (Metric.ball ((shrink r t).tip k j) (t * r.rad)) at hy
    change P02.internalDistance _ (placed s (Metric.ball ((shrink r t).tip k j) (t * r.wide))) _ _ ≤ _
    rw [eball] at hy ⊢
    rw [placed_eq] at hy
    obtain ⟨w, hw, hwy⟩ := hy
    have hsub := Metric.ball_subset_ball (x := r.tip k j) hr.2.2.1.2
    have hcb := cell_band hr hr1 (.inr (.inr (k, j)))
    have hwb : w ∈ H20.band 1 := hcb (hsub hw)
    obtain rfl : y = ⟨_, hch hwb⟩ := Subtype.ext hwy.symm
    have hend : ![P, Q] j ∈ Metric.ball (r.tip k j) r.rad := by fin_cases j <;> assumption
    have hendb : ![P, Q] j ∈ H20.band 1 := by fin_cases j <;> assumption
    have he : (![(⟨_, hch hP⟩ : Chart), ⟨_, hch hQ⟩] j) = ⟨_, hch hendb⟩ := by fin_cases j <;> rfl
    rw [he]
    refine (key (.inr (.inr (k, j))) hwb hendb).trans_le ?_
    rw [scale]
    gcongr
    have mem {w' : ℂ} (hw' : w' ∈ Metric.ball (r.tip k j) r.rad) :
        mv 10 t w' ∈ (plc 10 t (cellWin r (.inr (.inr (k, j)))) : Set ℂ) :=
      (mem_plc ht).2 (by rw [cellWin_eq hr]; exact hsub hw')
    refine ld_dense ξ D f (mem hend) (T := mv 10 t '' Metric.ball (r.tip k j) r.rad) (N := mv 10 t '' net r k j) ?_ ?_ ?_ _
      ⟨w, hw, rfl⟩
    · rintro _ ⟨w', hw', rfl⟩; exact mem hw'
    · exact (image_mono (net_dense r k j)).trans (image_closure_subset_closure_image (mv_continuous 10 t))
    · rintro _ ⟨w', hw', rfl⟩; exact h8 j w' hw'
  · rintro y ⟨w, hw, hwy⟩
    change y ∈ placed s (t • r.V k)
    rw [placed_eq]
    exact ⟨w, (hC k).2 hw, by rw [place_mv]; exact hwy⟩
  · have hKO : mv s.center (s.radius * t) '' C k ⊆ (prototypeChart.1 : Set ℂ) := by
      rintro _ ⟨w, hw, rfl⟩
      have := hch (hV ((hC k).2 hw))
      rwa [place_mv] at this
    have hK : IsCompact (Subtype.val ⁻¹' (mv s.center (s.radius * t) '' C k) : Set Chart) :=
      (Topology.IsInducing.subtypeVal.isCompact_preimage_iff (by rw [Subtype.range_coe]; exact hKO)).2
        ((hC k).1.image (mv_continuous _ _))
    have hBo : IsOpen (placed s (t • H20.band 1)) := by
      rw [placed_eq]
      have h := (plc z s.radius (plc 10 t (cellWin r (.inl ())))).isOpen.preimage
        (continuous_subtype_val (p := fun p => p ∈ (prototypeChart.1 : Set ℂ)))
      have e : {p : Chart | ∃ w ∈ H20.band 1, mv z s.radius (mv 10 t w) = p.1} =
          Subtype.val ⁻¹' (plc z s.radius (plc 10 t (cellWin r (.inl ()))) : Set ℂ) := by
        ext y; exact (mem_plc₂ hr hs ht (.inl ())).symm
      rw [e]; exact h
    have hKB : Subtype.val ⁻¹' (mv s.center (s.radius * t) '' C k) ⊆ placed s (t • H20.band 1) := by
      rintro y ⟨w, hw, hwy⟩
      rw [placed_eq]
      exact ⟨w, hV ((hC k).2 hw), by rw [place_mv]; exact hwy⟩
    refine (certificate_iff_profiles hu hn hBo hK hKB ⟨P, h3, (place_mv _ _ _ _).symm⟩ ⟨Q, h4, (place_mv _ _ _ _).symm⟩ _).2 ?_
    have c1 : Cert 10 t (fun q => movedTest z s.radius (ordinaryProfiles x ξ.val 0 ω.1).2 q / (u.toNNReal : ℝ≥0∞)) (C k) P Q T :=
      h10.congr fun q hq => by
        change _ = movedTest _ _ _ (supportCoordinate _ _) / _
        rw [support_place ht hR hq]; rfl
    have c2 := (c1.unit (Real.toNNReal_pos.2 hu0).ne').move (hC k).1 ((hC k).2.trans hV) h3 h4 ht
    have hz' : mv z s.radius 10 = s.center := by rw [hz]; unfold mv; ring
    rw [hz'] at c2
    intro c hc hA
    refine c2 c ?_ ?_ ?_ fun w hw => ?_
    · refine hc.trans ?_
      rintro _ ⟨y, hy, rfl⟩
      rw [placed_eq] at hy
      obtain ⟨w, hw, hwy⟩ := hy
      exact ⟨w, hw, by rw [← place_mv]; exact hwy⟩
    · have := hA.1; rw [← place_mv]; exact this
    · have := hA.2.1; rw [← place_mv]; exact this
    · exact hA.2.2 ⟨⟨_, hKO ⟨w, hw, rfl⟩⟩, ⟨w, hw, rfl⟩, rfl⟩
  · rw [eband, key _ hP hQ, ENNReal.coe_mul]
    change (T:ℝ≥0∞) * ENNReal.ofReal u ≤ _
    calc (T:ℝ≥0∞) * ENNReal.ofReal u ≤ (c₁ * _) * ENNReal.ofReal u := by gcongr
      _ = _ := by ring

end CriticalFK.P1875
