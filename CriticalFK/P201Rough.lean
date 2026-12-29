import CriticalFK.P201Small
import CriticalFK.P201Area

/-! P201: from the disc to an arbitrary conformal image with a finite area: if the points which see a large
cell have a finite hyperbolic area, and only finitely many cells are large in the disc, then only finitely
many cells are large in the image. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace IGBlueprint
open scoped ENNReal Classical Uniformity
namespace CriticalFK.P201
open CriticalFK.P25 hiding Typed

/-- Points which are close in the disc are close in the half-plane, if one of them is bounded. -/
theorem cay_close {u u' : ℂ} (hu : u ∈ H) (hu' : u' ∈ H) {R δ : ℝ} (hR : ‖u + Complex.I‖ ≤ R) (hδ : 0 ≤ δ)
    (hδR : δ * R ≤ 1) (h : ‖F0 u - F0 u'‖ < δ) : ‖u - u'‖ ≤ δ * R ^ 2 := by
  have h0 : ∀ {z : ℂ}, z ∈ H → z + Complex.I ≠ 0 := fun {z} hz h => by
    have h1 : 0 < z.im := hz
    have := congrArg Complex.im h
    simp at this; linarith
  have e : F0 u - F0 u' = 2 * Complex.I * (u - u') / ((u + Complex.I) * (u' + Complex.I)) := by
    show (u - Complex.I) / (u + Complex.I) - (u' - Complex.I) / (u' + Complex.I) = _
    have := h0 hu; have := h0 hu'
    field_simp; ring
  have p1 : 0 < ‖u + Complex.I‖ := norm_pos_iff.2 (h0 hu)
  have p2 : 0 < ‖u' + Complex.I‖ := norm_pos_iff.2 (h0 hu')
  have hs : ‖u' + Complex.I‖ ≤ ‖u - u'‖ + R := by
    have := norm_sub_le (u + Complex.I) (u - u')
    rw [show u + Complex.I - (u - u') = u' + Complex.I by ring] at this
    linarith
  have hR0 : 0 ≤ R := p1.le.trans hR
  rw [e, norm_div, norm_mul, norm_mul, norm_mul, Complex.norm_two, Complex.norm_I, mul_one,
    div_lt_iff₀ (by positivity)] at h
  have h3 : δ * (‖u + Complex.I‖ * ‖u' + Complex.I‖) ≤ δ * (R * (‖u - u'‖ + R)) := by gcongr
  have h4 : δ * (R * (‖u - u'‖ + R)) ≤ ‖u - u'‖ + δ * R ^ 2 := by
    have : δ * R * ‖u - u'‖ ≤ 1 * ‖u - u'‖ := by gcongr
    nlinarith
  linarith

/-- **Finitely many large cells.** -/
theorem fin_rough {D : Set ℂ} {φ : ℂ → ℂ} (hd : DifferentiableOn ℂ φ H) (hi : InjOn φ H) {θ r : ℝ}
    (h0 : 0 < θ) (h1 : θ ≤ 1) (hr : 0 < r) (hDH : D ⊆ H) (hbad : hyp {z | Bad D φ θ r z} < ∞)
    {ι : Type} {S : Set ι} {u u' : ι → ℂ} (hu : ∀ ν ∈ S, u ν ∈ D ∧ u' ν ∈ connectedComponentIn D (u ν) ∧
      r ≤ ‖φ (u ν) - φ (u' ν)‖) (hfin : ∀ δ : ℝ, 0 < δ → {ν ∈ S | δ ≤ ‖F0 (u ν) - F0 (u' ν)‖}.Finite) : S.Finite := by
  by_contra hinf
  let f := Set.Infinite.natEmbedding S hinf
  have hn : ∀ z ∈ H, deriv φ z ≠ 0 := fun z hz =>
    QuantumZipper.CA.Koebe.deriv_ne_zero_of_injOn QuantumZipper.isOpen_H hd hi hz
  have huH : ∀ ν ∈ S, u ν ∈ H ∧ u' ν ∈ H := fun ν hν =>
    ⟨hDH (hu ν hν).1, hDH (connectedComponentIn_subset _ _ (hu ν hν).2.1)⟩
  have hbig := fun n => big_cell_above hd hi hn h0 h1 hr (huH _ (f n).2).1 (huH _ (f n).2).2
    (hu _ (f n).2).2.2
  choose z hzH hz using hbig
  choose v hv1 hv2 hv3 hv4 using fun n => (hz n).1
  have hsee := fun n => (hz n).2
  set A : ℕ → Set ℂ := fun N => ⋃ n, ⋃ _ : N ≤ n, closedBall (z n) ((z n).im / 2) with hA
  have hAm : ∀ N, MeasurableSet (A N) := fun N => MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun _ =>
    measurableSet_closedBall
  have hAE : ∀ N, A N ⊆ {z | Bad D φ θ r z} := fun N => iUnion_subset fun n => iUnion_subset fun _ x hx =>
    bad_of_sees (hu _ (f n).2).1 (hu _ (f n).2).2.1 (hsee n x hx)
  have hanti : Antitone A := fun M N hMN x hx => by
    obtain ⟨n, hn⟩ := mem_iUnion.1 hx
    obtain ⟨h1, h2⟩ := mem_iUnion.1 hn
    exact mem_iUnion.2 ⟨n, mem_iUnion.2 ⟨hMN.trans h1, h2⟩⟩
  have hlim := tendsto_measure_iInter_atTop (μ := hyp) (s := A) (fun N => (hAm N).nullMeasurableSet) hanti
    ⟨0, ((measure_mono (hAE 0)).trans_lt hbad).ne⟩
  have hge : ENNReal.ofReal (1 / 9) ≤ hyp (⋂ N, A N) := ge_of_tendsto' hlim fun N =>
    (hyp_ball (hzH N)).trans (measure_mono fun x hx => mem_iUnion.2 ⟨N, mem_iUnion.2 ⟨le_rfl, hx⟩⟩)
  have hne : (⋂ N, A N).Nonempty := by
    by_contra h2
    rw [not_nonempty_iff_eq_empty.1 h2, measure_empty] at hge
    exact absurd hge (not_le.2 (ENNReal.ofReal_pos.2 (by norm_num)))
  obtain ⟨x, hx⟩ := hne
  have hfreq : ∀ N, ∃ n, N ≤ n ∧ dist x (z n) ≤ (z n).im / 2 := fun N => by
    obtain ⟨n, hn⟩ := mem_iUnion.1 (mem_iInter.1 hx N)
    obtain ⟨h1, h2⟩ := mem_iUnion.1 hn
    exact ⟨n, h1, mem_closedBall.1 h2⟩
  -- the heights are comparable
  have hcmp : ∀ n, dist x (z n) ≤ (z n).im / 2 → 0 < x.im ∧ 2 / 3 * x.im ≤ (z n).im ∧ (z n).im ≤ 2 * x.im ∧
      |x.re - (z n).re| ≤ (z n).im / 2 := fun n hn' => by
    have hz0 : 0 < (z n).im := hzH n
    rw [dist_eq_norm] at hn'
    have a1 := (Complex.abs_im_le_norm (x - z n)).trans hn'
    have a2 := (Complex.abs_re_le_norm (x - z n)).trans hn'
    rw [Complex.sub_im, abs_le] at a1
    rw [Complex.sub_re] at a2
    exact ⟨by linarith [a1.1], by linarith [a1.2], by linarith [a1.1], a2⟩
  obtain ⟨n₀, -, hn₀⟩ := hfreq 0
  have hx0 := (hcmp n₀ hn₀).1
  set K : Set ℂ := closedBall x (4 * x.im) ∩ {w | 2 / 3 * x.im ≤ w.im} with hK
  have hKc : IsCompact K := (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const Complex.continuous_im)
  have hKH : K ⊆ H := fun w hw => by
    have : 2 / 3 * x.im ≤ w.im := hw.2
    show 0 < w.im
    linarith
  have huc := hKc.uniformContinuousAt_of_continuousAt φ (fun w hw =>
    (hd.continuousOn.continuousAt (QuantumZipper.isOpen_H.mem_nhds (hKH hw)))) (Metric.dist_mem_uniformity hr)
  obtain ⟨η, hη, hun⟩ := Metric.mem_uniformity_dist.1 huc
  set R := 4 * x.im + ‖x‖ + 1 with hR
  have hR1 : 1 ≤ R := by have := norm_nonneg x; linarith
  set c := min (η / 2) (x.im / 6) with hc
  have hc0 : 0 < c := lt_min (by linarith) (by linarith)
  set δ := min (1 / R) (c / R ^ 2) with hδ
  have hδ0 : 0 < δ := lt_min (by positivity) (by positivity)
  obtain ⟨N, hN⟩ : ∃ N, ∀ n, N ≤ n → ‖F0 (u (f n)) - F0 (u' (f n))‖ < δ := by
    have h3 : {n : ℕ | δ ≤ ‖F0 (u (f n)) - F0 (u' (f n))‖}.Finite := by
      refine Set.Finite.of_finite_image (f := fun n => ((f n : S) : ι)) ((hfin δ hδ0).subset ?_) ?_
      · rintro _ ⟨n, hn, rfl⟩; exact ⟨(f n).2, hn⟩
      · exact fun a _ b _ e => f.injective (Subtype.ext e)
    obtain ⟨N, hN⟩ := h3.bddAbove
    exact ⟨N + 1, fun n hn => not_le.1 fun h => by have := hN h; omega⟩
  obtain ⟨n, hn1, hn2⟩ := hfreq N
  obtain ⟨-, c1, c2, c3⟩ := hcmp n hn2
  have hδR : δ * R ≤ 1 := by
    calc δ * R ≤ 1 / R * R := by gcongr; exact min_le_left _ _
      _ = 1 := by field_simp
  have hδR2 : δ * R ^ 2 ≤ c := by
    calc δ * R ^ 2 ≤ c / R ^ 2 * R ^ 2 := by gcongr; exact min_le_right _ _
      _ = c := by field_simp
  -- the point `v` is near to `x`
  have hvx : dist (v n) x ≤ 4 * x.im := by
    rw [dist_eq_norm]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    have hvi : 0 < (v n).im := by
      rcases hv1 n with e | e <;> rw [e]
      · exact (huH _ (f n).2).1
      · exact (huH _ (f n).2).2
    have b1 : |(v n - x).re| ≤ x.im := by
      rw [Complex.sub_re, ← hv2 n, abs_sub_comm]; linarith
    have b2 : |(v n - x).im| ≤ 2 * x.im := by
      rw [Complex.sub_im, abs_le]; constructor <;> linarith [hv3 n]
    linarith
  have hvR : ‖v n + Complex.I‖ ≤ R := by
    have h5 := norm_add_le (v n - x) (x + Complex.I)
    have h6 := norm_add_le x Complex.I
    rw [show v n - x + (x + Complex.I) = v n + Complex.I by ring, ← dist_eq_norm] at h5
    rw [Complex.norm_I] at h6
    linarith
  have hclose : dist (u (f n)) (u' (f n)) ≤ c := by
    rcases hv1 n with e | e
    · rw [dist_eq_norm]
      exact (cay_close (huH _ (f n).2).1 (huH _ (f n).2).2 (e ▸ hvR) hδ0.le hδR (hN n hn1)).trans hδR2
    · rw [dist_comm, dist_eq_norm]
      exact (cay_close (huH _ (f n).2).2 (huH _ (f n).2).1 (e ▸ hvR) hδ0.le hδR
        (by rw [norm_sub_rev]; exact hN n hn1)).trans hδR2
  have hcx : c ≤ x.im / 6 := min_le_right _ _
  have hcη : c ≤ η / 2 := min_le_left _ _
  have hvK : v n ∈ K := by
    refine ⟨mem_closedBall.2 hvx, ?_⟩
    show 2 / 3 * x.im ≤ (v n).im
    rcases le_max_iff.1 (hv4 n) with h5 | h5 <;> linarith
  have hlast := (hu _ (f n).2).2.2
  rcases hv1 n with e | e
  · have h7 := hun (a := u (f n)) (b := u' (f n)) (by linarith) (e ▸ hvK)
    have h7 : dist (φ (u (f n))) (φ (u' (f n))) < r := h7
    rw [dist_eq_norm] at h7; linarith
  · have h7 := hun (a := u' (f n)) (b := u (f n)) (by rw [dist_comm]; linarith) (e ▸ hvK)
    have h7 : dist (φ (u' (f n))) (φ (u (f n))) < r := h7
    rw [dist_comm, dist_eq_norm] at h7; linarith

end CriticalFK.P201
