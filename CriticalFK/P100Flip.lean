import CriticalFK.P100Region

noncomputable section
open Set Filter Topology MeasureTheory MoT
open IGBlueprint hiding H
open scoped ENNReal NNReal
namespace CriticalFK.P100
open CriticalFK.S05
open QuantumZipper (H fwdMap fwdMapInv fwdHull)
open S04 (DiskAut autMap)
open P106 (d0 Gen dom drv)

/-! ## The side -/

/-- the parent chart is the explicit Moebius map -/
theorem parent_pt (hd : P112.Marks d) {w : ℂ} (hw : 0 ≤ w.im) :
    parentChart d (pt w) = pt (P110.Mo d.1.2 (P101.mid d.1.2 d.2) w) := by
  have hx := hd.1
  have hm := P101.mid_im hd.1 hd.2.1 hd.2.2
  have hm1 := P101.mid_norm d.1.2 d.2
  have hs := P101.mid_sq hd.1 hd.2.1
  have hg := P110.moS_chart (x := d.1.2) hx hm1 hm
  rw [hs] at hg
  have h1 : P110.MoS d.1.2 (P101.mid d.1.2 d.2) (realPt 1) = pt (d.1.2 * P101.mid d.1.2 d.2) := by
    rw [realPt, P110.moS_pt]
    congr 1
    have : (1 : ℂ) + P101.mid d.1.2 d.2 ≠ 0 := P110.mo_den hm (by simp)
    rw [P110.Mo, Complex.ofReal_one]
    field_simp
    ring
  have H : ∃ f : SphereMap, ChordChart f disc (pt d.1.2) (pt d.2) ∧
      f (realPt 1) = pt (S04.circleFrom d.1.2 (S04.turn d.1.2 d.2 / 2)) := ⟨_, hg, by rw [h1, P101.circleFrom_mid]⟩
  have hp : parentChart d = H.choose := dite_eq_left H
  have hc := H.choose_spec
  have hc1 : ChordChart H.choose disc (pt d.1.2) (pt (d.1.2 * P101.mid d.1.2 d.2 ^ 2)) := hs.symm ▸ hc.1
  have hc2 : H.choose (realPt 1) = pt (d.1.2 * P101.mid d.1.2 d.2) := hc.2.trans (congrArg pt (P101.circleFrom_mid _ _))
  have he := P110.chart_eq hx hm1 hm hc1 hc2 (IGBlueprint.Lib.N11_4Tfc.pt_cl.2 hw : pt w ∈ closure half)
  rw [hp, he]; rfl

theorem inverse_pt (hd : P112.Marks d) {w : ℂ} (hw : 0 < w.im) :
    value (IGBlueprint.InverseOn (parentChart d) half (pt (P110.Mo d.1.2 (P101.mid d.1.2 d.2) w))) = w := by
  have hm := P101.mid_im hd.1 hd.2.1 hd.2.2
  have hex : ∃ x, x ∈ half ∧ parentChart d x = pt (P110.Mo d.1.2 (P101.mid d.1.2 d.2) w) :=
    ⟨pt w, mem_image_of_mem _ hw, parent_pt hd hw.le⟩
  obtain ⟨⟨z, hz, e⟩, h2⟩ := Classical.epsilon_spec hex
  have hz' : 0 < z.im := hz
  unfold IGBlueprint.InverseOn
  rw [← e] at h2 ⊢
  rw [parent_pt hd hz'.le] at h2
  exact P110.mo_inj hd.1 (P101.mid_norm _ _) hm hz'.le hw.le (P103.pt_emb.injective h2)

/-- The branch: a chain with its trace, whose excursions are determined by their ends. -/
structure Fine2 (g : Geometry) : Prop where
  gen : Gen g
  uniq : ∀ n n' a a' s, g.excursion n = some (a, s) → g.excursion n' = some (a', s) → a = a'

theorem Fine2.fair (h : Fine2 g) : Fair g := ⟨h.gen.tame, h.gen.full0⟩

theorem side_exc (hu : Fine2 g) {a : ℝ≥0} {n : ℕ} (h : g.excursion n = some (a, (birthTime d g q).toNNReal)) :
    birthSide d g q = decide (g.driver ((a + (birthTime d g q).toNNReal) / 2) - g.force ((a + (birthTime d g q).toNNReal) / 2) < 0) := by
  have hx : ∃ n a, g.excursion n = some (a, (birthTime d g q).toNNReal) := ⟨n, a, h⟩
  unfold birthSide
  simp only
  rw [dite_eq_left hx]
  have e : S05.startOf g hx = a := hu.uniq _ _ _ _ _ (S05.startOf_spec g hx) h
  unfold S05.startOf at e
  rw [e]

open scoped Classical in
theorem side_free (h : ¬ ∃ n a, g.excursion n = some (a, (birthTime d g q).toNNReal)) :
    birthSide d g q = true ↔ ∀ᶠ u : ℝ in 𝓝[<] ((birthTime d g q).toNNReal : ℝ), (fwdMap (drv g) u
      (value (IGBlueprint.InverseOn (parentChart d) half (pt q)))).re < 0 := by
  unfold birthSide
  simp only
  rw [dite_eq_right h, decide_eq_true_eq]
  rfl

/-- late times correspond under a dilation -/
theorem late_scale {c σ : ℝ} (hc : 0 < c) (hσ : 0 < σ) {P P' : ℝ → Prop} (h : ∀ u : ℝ, 0 ≤ u → (P' u ↔ P (c * u))) :
    (∀ᶠ u in 𝓝[<] (c * σ), P u) ↔ ∀ᶠ u in 𝓝[<] σ, P' u := by
  have hn : ∀ᶠ u in 𝓝[<] σ, 0 ≤ u := mem_of_superset (Ioo_mem_nhdsLT hσ) fun u hu => hu.1.le
  constructor
  · intro k
    have t : Tendsto (fun u => c * u) (𝓝[<] σ) (𝓝[<] (c * σ)) :=
      tendsto_nhdsWithin_iff.2 ⟨((continuous_const.mul continuous_id).tendsto σ).mono_left nhdsWithin_le_nhds,
        eventually_mem_nhdsWithin.mono fun u hu => mul_lt_mul_of_pos_left hu hc⟩
    filter_upwards [t.eventually k, hn] with u h1 h2 using (h u h2).2 h1
  · intro k
    have t : Tendsto (fun u => c⁻¹ * u) (𝓝[<] (c * σ)) (𝓝[<] σ) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_mem_nhdsWithin.mono fun u hu => ?_⟩
      · have h0 : Continuous fun u : ℝ => c⁻¹ * u := by fun_prop
        have : Tendsto (fun u : ℝ => c⁻¹ * u) (𝓝[<] (c * σ)) (𝓝 (c⁻¹ * (c * σ))) := (h0.tendsto (c * σ)).mono_left nhdsWithin_le_nhds
        rwa [inv_mul_cancel_left₀ hc.ne'] at this
      · exact (inv_mul_lt_iff₀ hc).2 hu
    filter_upwards [t.eventually k, t.eventually hn] with u h1 h2
    have := (h _ h2).1 h1
    rwa [mul_inv_cancel_left₀ hc.ne'] at this

theorem Cov.side (k : Cov γ A c d d') (s : Scaled c g g') (h : Fine2 g) (h' : Fine2 g') (hq : q ∈ IGBlueprint.D)
    (hpos : 0 < (birthTime d' g' q).toNNReal) : birthSide d g (autMap A q) = birthSide d' g' q := by
  have ha := sqrt_pos' s.pos
  have hsq : Real.sqrt c ^ 2 = c := sqrt_sq' c
  have e1 : (birthTime d g (autMap A q)).toNNReal = c * (birthTime d' g' q).toNNReal := by
    rw [k.birth s h.fair hq, ENNReal.toNNReal_mul, ENNReal.toNNReal_coe]
  set σ := (birthTime d' g' q).toNNReal with hσ
  by_cases hx : ∃ n a, g'.excursion n = some (a, σ)
  · obtain ⟨n, a, hn⟩ := hx
    obtain ⟨m, hm⟩ := (s.exc a σ).1 ⟨n, hn⟩
    rw [side_exc h' hn, side_exc h (a := c * a) (n := m) (by rw [e1]; exact hm), e1, ← hσ, s.driver, s.force]
    have e2 : c * ((a + σ) / 2) = (c * a + c * σ) / 2 := by rw [← mul_add, mul_div_assoc]
    rw [e2, ← sub_div]
    congr 1
    exact propext (by rw [div_lt_iff₀ ha, zero_mul])
  · have hx' : ¬ ∃ n a, g.excursion n = some (a, (birthTime d g (autMap A q)).toNNReal) := by
      rintro ⟨n, a, hn⟩
      rw [e1] at hn
      have e3 : c * (c⁻¹ * a) = a := mul_inv_cancel_left₀ s.pos.ne' _
      obtain ⟨m, hm⟩ := (s.exc (c⁻¹ * a) σ).2 ⟨n, by rw [e3]; exact hn⟩
      exact hx ⟨m, _, hm⟩
    refine Bool.eq_iff_iff.2 ?_
    rw [side_free hx', side_free hx, e1, ← hσ]
    -- the point in the half-plane
    have hm' := P101.mid_im k.marks'.1 k.marks'.2.1 k.marks'.2.2
    obtain ⟨w, hw, ew⟩ := (P110.mo_bij k.marks'.1 (P101.mid_norm _ _) hm').surjOn hq
    have hw' : 0 < w.im := hw
    have hw2 : 0 < ((Real.sqrt c : ℂ) * w).im := by
      rw [Complex.im_ofReal_mul]; exact mul_pos ha hw'
    rw [← ew, inverse_pt k.marks' hw', k.chart w hw'.le, inverse_pt k.marks hw2]
    have hdrv : drv g' = fun u => drv g (Real.sqrt c ^ 2 * u) / Real.sqrt c := by
      funext u
      unfold P106.drv
      rw [s.driver, hsq, Real.toNNReal_mul (NNReal.coe_nonneg c), Real.toNNReal_coe]
    have hscale : ∀ u : ℝ, 0 ≤ u → ((fwdMap (drv g') u w).re < 0 ↔ (fwdMap (drv g) (c * u) ((Real.sqrt c : ℂ) * w)).re < 0) := by
      intro u hu
      rw [hdrv, QuantumZipper.B3d.fwdMap_scale_of (drv g) ha hu w, hsq, Complex.div_ofReal_re, div_lt_iff₀ ha, zero_mul]
    have hc : (0 : ℝ) < c := by exact_mod_cast s.pos
    rw [NNReal.coe_mul]
    exact late_scale hc (NNReal.coe_pos.2 hpos) hscale

/-- **The side does not depend on the probe** (strip marks). -/
theorem side_same (hG : Fine2 g) {h : S04.StripField} (hq : Cuts (fieldParent h) g q) (hp : p ∈ bornRegion (fieldParent h) g q) :
    birthSide (fieldParent h) g p = birthSide (fieldParent h) g q := by
  have hm : P112.Marks (fieldParent h) := marks0
  have hf := hG.fair
  have eb := hq.birth_eq hm hf hp
  by_cases hx : ∃ n a, g.excursion n = some (a, (birthTime (fieldParent h) g q).toNNReal)
  · obtain ⟨n, a, hn⟩ := hx
    rw [side_exc hG hn, side_exc hG (q := p) (n := n) (a := a) (by rw [eb]; exact hn), eb]
  · refine Bool.eq_iff_iff.2 ?_
    rw [side_free hx, side_free (by rw [eb]; exact hx), eb]
    have cut := P112.birth_cut hm hf.1 hf.2 hq.1 hq.2.2.1 hq.2.2.2
    set σ := (birthTime (fieldParent h) g q).toNNReal
    set U := bornRegion (fieldParent h) g q with hU
    have hF : P112.Cht U (componentChart U) := by
      refine P112.comp_chart (P103.pathTo (fieldParent h) hf.1 σ) ?_ (by rw [P103.range_pathTo]; exact cut.hU)
      show ‖parentTrace (fieldParent h) g (0 * σ)‖ = 1
      rw [zero_mul]; exact P112.trace_zero hm hf.1 hf.2
    have r : Reg g σ U (componentChart U) := ⟨hG.gen, cut, hF, fun u hu => hq.early hm hf hu⟩
    obtain ⟨w₁, h₁, e₁⟩ := hF.bij.surjOn hp
    obtain ⟨w₂, h₂, e₂⟩ := hF.bij.surjOn hq.2.2.1
    obtain ⟨m, hms, hsame⟩ := r.same (mem_ball_zero_iff.1 h₁) (mem_ball_zero_iff.1 h₂)
    have hv : ∀ v ∈ IGBlueprint.D, value (IGBlueprint.InverseOn (parentChart (fieldParent h)) half (pt v)) = S04.uncayley v := by
      intro v hv
      have h1 := P106.uncayley_mem hv
      have h2 := inverse_pt hm (w := S04.uncayley v) h1
      have h3 : P110.Mo (fieldParent h).1.2 (P101.mid (fieldParent h).1.2 (fieldParent h).2) (S04.uncayley v) = v := by
        rw [show P101.mid (fieldParent h).1.2 (fieldParent h).2 = Complex.I from P106.mid_strip]
        exact (P106.cayley_mo (le_of_lt h1)).trans (P106.cayley_uncayley hv)
      rwa [h3] at h2
    have key : ∀ᶠ u : ℝ in 𝓝[<] (σ : ℝ), ((fwdMap (drv g) u (value (IGBlueprint.InverseOn (parentChart (fieldParent h)) half (pt p)))).re < 0 ↔
        (fwdMap (drv g) u (value (IGBlueprint.InverseOn (parentChart (fieldParent h)) half (pt q)))).re < 0) := by
      refine mem_of_superset (Ioo_mem_nhdsLT (NNReal.coe_lt_coe.2 hms)) fun u hu => ?_
      have hu0 : 0 ≤ u := (NNReal.coe_nonneg _).trans hu.1.le
      have := hsame ⟨u, hu0⟩ ⟨hu.1, hu.2⟩
      unfold seen at this
      rw [e₁, e₂] at this
      show (fwdMap (drv g) u _).re < 0 ↔ (fwdMap (drv g) u _).re < 0
      rw [hv p (hq.sub hp), hv q hq.1]
      exact this
    exact ⟨fun a => (a.and key).mono fun u hu => hu.2.1 hu.1, fun a => (a.and key).mono fun u hu => hu.2.2 hu.1⟩

end CriticalFK.P100
#print axioms CriticalFK.P100.Cov.side
#print axioms CriticalFK.P100.side_same
