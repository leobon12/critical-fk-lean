import CriticalFK.P114Restart
import CriticalFK.P114Collar
import CriticalFK.P114Protect

/-! P114: **a region cut off from the old boundary.** After a state at the real time `s` the trace swallows at the time
`s + ρ` the points `sg i * w`, `w₀ ≤ w ≤ Y`, of one side, and `Y` is the last one. The region which is cut off at this
time contains a one-sided neighbourhood of these points (`w < Y`); the root has one preimage in the chart of the region,
and this preimage is the incoming access. -/
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint MoT
open scoped ENNReal NNReal
namespace CriticalFK.P114
open CriticalFK.S05
open P112 (Cht Marks)
open P106 (Gen drv dom)
open QuantumZipper (fwdMap fwdMapInv fwdHull)
open QuantumZipper.RS (shiftDrive)
open InteractingSLE (RealSwallowAt)

variable {γ : ℝ} {d : MarkedD} {g : Geometry}

/-- A chart of a smaller domain read in the chart of a larger one. -/
theorem rel_gen {U V : Set ℂ} {A B : ℂ → ℂ} (hUc : IsConnected U) (hA : Cht U A) (hB : Cht V B) (hVU : V ⊆ U) :
    ContinuousOn (radialExtension (inverseChart A ∘ B)) (Metric.closedBall 0 1) ∧
    (∀ z ∈ Metric.ball (0 : ℂ) 1, radialExtension (inverseChart A ∘ B) z ∈ Metric.ball (0 : ℂ) 1) ∧
    (∀ x, ‖x‖ ≤ 1 → B x = A (radialExtension (inverseChart A ∘ B) x)) ∧ Conf (radialExtension (inverseChart A ∘ B)) dWin dWin := by
  set φ := radialExtension (inverseChart A ∘ B) with hφ
  have hc : ContinuousOn φ (Metric.closedBall 0 1) :=
    P103.relative_closure hA.uo hUc (isChart hA) hA.cont (isChart hB) hB.cont hVU
  have hin : ∀ z ∈ Metric.ball (0 : ℂ) 1, φ z = inverseChart A (B z) := fun z hz => P112.radial_ball _ hz
  have hsp : ∀ z ∈ Metric.ball (0 : ℂ) 1, φ z ∈ Metric.ball (0 : ℂ) 1 ∧ A (φ z) = B z := fun z hz => by
    rw [hin z hz]; exact P112.inv_spec (isChart hA) (hVU (hB.bij.mapsTo hz))
  have hmap : MapsTo φ (Metric.closedBall 0 1) (Metric.closedBall 0 1) := by
    have h1 : MapsTo φ (Metric.ball 0 1) (Metric.closedBall 0 1) := fun z hz => Metric.ball_subset_closedBall (hsp z hz).1
    have h2 := h1.closure_of_continuousOn (by rwa [closure_ball (0 : ℂ) one_ne_zero])
    rwa [closure_ball (0 : ℂ) one_ne_zero, Metric.isClosed_closedBall.closure_eq] at h2
  refine ⟨hc, fun z hz => (hsp z hz).1, fun x hx => ?_, ⟨?_, ?_, ?_⟩⟩
  · have he : EqOn B (A ∘ φ) (Metric.closedBall 0 1) := by
      have h1 : EqOn B (A ∘ φ) (Metric.ball 0 1) := fun z hz => (hsp z hz).2.symm
      exact h1.of_subset_closure hB.cont (hA.cont.comp hc hmap) Metric.ball_subset_closedBall (by rw [closure_ball (0 : ℂ) one_ne_zero])
    exact he (mem_closedBall_zero_iff.2 hx)
  · rw [ball_disk]
    refine ((inv_diff hA).comp hB.diff fun z hz => hVU (hB.bij.mapsTo hz)).congr hin
  · rw [ball_disk]; intro x hx y hy hxy
    exact hB.bij.injOn hx hy (by rw [← (hsp x hx).2, ← (hsp y hy).2, hxy])
  · rw [ball_disk]; exact fun z hz => (hsp z hz).1

/-- The situation. -/
structure Pocket (γ : ℝ) (d : MarkedD) (g : Geometry) (s ρ : ℝ≥0) (i : Bool) (w₀ Y : ℝ) (n : ℕ) (x : PinchDisk S05.D) : Prop where
  marks : Marks d
  gen : Gen g
  w0 : 0 < w₀
  wY : w₀ < Y
  live : ∀ T : ℝ≥0, T < ρ → Alv (shiftDrive (drv g) s) (sg i * w₀) T
  sw : RealSwallowAt (shiftDrive (drv g) s) (sg i * Y) ρ
  last : ∀ y > Y, Alv (shiftDrive (drv g) s) (sg i * y) ρ
  raw : rawCut γ d g n = some x
  time : x.time = s + ρ
  uniq : ∀ m y, rawCut γ d g m = some y → y.time = s + ρ → m = n

/-- The region. -/
def reg (d : MarkedD) (g : Geometry) (n : ℕ) : Set ℂ := bornRegion d g (rationalPoint n)

/-- The chart of the region read in the chart of the state. -/
def pk (d : MarkedD) (g : Geometry) (s : ℝ≥0) (n : ℕ) : ℂ → ℂ :=
  radialExtension (inverseChart (tch d g s) ∘ componentChart (reg d g n))

/-- The point of the circle with the coordinate `w` on the side `i`. -/
def xw (d : MarkedD) (g : Geometry) (s : ℝ≥0) (a b : ℝ) (i : Bool) (w : ℝ) : ℂ := pp (tgt d g s) (a * (sg i * w) + b)

variable {s ρ : ℝ≥0} {i : Bool} {w₀ Y : ℝ} {n : ℕ} {x : PinchDisk S05.D} {a b : ℝ} {g' : Geometry}

namespace Pocket

theorem fair (P : Pocket γ d g s ρ i w₀ Y n x) : P100.Fair g := ⟨P.gen.tame, P.gen.full0⟩

theorem pos (P : Pocket γ d g s ρ i w₀ Y n x) : 0 < ρ := by exact_mod_cast P.sw.1

theorem cuts (P : Pocket γ d g s ρ i w₀ Y n x) : P100.Cuts d g (rationalPoint n) := (P100.raw_iff.1 P.raw).1

theorem birth (P : Pocket γ d g s ρ i w₀ Y n x) : (birthTime d g (rationalPoint n)).toNNReal = s + ρ := by
  rw [← P.time, (P100.raw_iff.1 P.raw).2.2]; rfl

theorem sub (P : Pocket γ d g s ρ i w₀ Y n x) : reg d g n ⊆ targetComponent d g s :=
  P.cuts.early P.marks P.fair (by rw [P.birth]; exact lt_add_of_pos_right s P.pos)

theorem comp (P : Pocket γ d g s ρ i w₀ Y n x) : IsComp (complementAt d g (s + ρ)) (reg d g n) := by
  have := P.cuts.comp
  rw [P.birth] at this; exact this

theorem facts (P : Pocket γ d g s ρ i w₀ Y n x) : ContinuousOn (pk d g s n) (Metric.closedBall 0 1) ∧
    (∀ z ∈ Metric.ball (0 : ℂ) 1, pk d g s n z ∈ Metric.ball (0 : ℂ) 1) ∧
    (∀ z, ‖z‖ ≤ 1 → componentChart (reg d g n) z = tch d g s (pk d g s n z)) ∧ Conf (pk d g s n) dWin dWin :=
  rel_gen (P103.comp_facts (trk P.gen.tame s) (P112.target_spec P.marks P.gen.tame s).1).2.1
    (tch_cht P.marks P.gen.tame P.gen.full0 s) (P.cuts.chart P.marks P.fair) P.sub

theorem live_ge (P : Pocket γ d g s ρ i w₀ Y n x) {w : ℝ} (hw : w₀ ≤ w) {T : ℝ≥0} (hT : T < ρ) :
    Alv (shiftDrive (drv g) s) (sg i * w) T :=
  alv_mono (QuantumZipper.RS.continuous_shiftDrive P.gen.drv_cont s) (by simp [shiftDrive]) i T.coe_nonneg P.w0 hw (P.live T hT)

theorem dead_le (P : Pocket γ d g s ρ i w₀ Y n x) {w : ℝ} (h0 : 0 < w) (hw : w ≤ Y) : ¬ Alv (shiftDrive (drv g) s) (sg i * w) ρ := fun k =>
  P.sw.2.2 (alv_mono (QuantumZipper.RS.continuous_shiftDrive P.gen.drv_cont s) (by simp [shiftDrive]) i ρ.coe_nonneg h0 hw k)

/-- The restarted trace meets the swallowed interval at the last point only. -/
theorem visit (P : Pocket γ d g s ρ i w₀ Y n x) (hg' : Gen g') (hs : ∀ t, 0 ≤ t → shiftDrive (drv g) s t = drv g' t) {t : ℝ≥0} (ht : t ≤ ρ) {w : ℝ}
    (hw : w₀ ≤ w) (e : g'.full t = ((sg i * w : ℝ) : ℂ)) : t = ρ ∧ w = Y := by
  have conv : ∀ y t : ℝ, Alv (shiftDrive (drv g) s) y t ↔ Alv (drv g') y t := fun y t =>
    exists_congr fun v => InteractingSLE.isForwardSol_congr_drive hs
  have hw0 : 0 < w := P.w0.trans_le hw
  rcases ht.eq_or_lt with rfl | k
  · have h1 := last_visit hg' i (P.w0.trans P.wY) (ρ := t) ⟨P.sw.1, fun r hr => (conv _ _).1 (P.sw.2.1 r hr), fun k => P.sw.2.2 ((conv _ _).2 k)⟩
      fun y hy => (conv _ _).1 (P.last y hy)
    rw [e] at h1
    exact ⟨rfl, sg_inj i (Complex.ofReal_injective h1)⟩
  · exfalso
    rcases eq_or_ne t 0 with rfl | h0
    · rw [hg'.full0] at e
      exact sgy_ne i hw0 (Complex.ofReal_eq_zero.1 e.symm)
    · have h1 := (alv_iff hg'.drv_cont hg'.drv_zero (sgy_ne i hw0) t.coe_nonneg).1 ((conv _ _).1 (P.live_ge hw k))
      rw [← e] at h1
      exact h1 (visit_closure hg' (pos_iff_ne_zero.2 h0))

theorem xw_norm (P : Pocket γ d g s ρ i w₀ Y n x) (w : ℝ) : ‖xw d g s a b i w‖ = 1 :=
  pp_norm (tgt_spec P.marks P.gen.tame P.gen.full0 s).1 _

/-- The curve meets the arc at the last point only. -/
theorem meet (P : Pocket γ d g s ρ i w₀ Y n x) (hA : Aff d g s a b) (hg' : Gen g') (hs : ∀ t, 0 ≤ t → shiftDrive (drv g) s t = drv g' t) {t : ℝ≥0}
    (ht : t ≤ ρ) {w : ℝ} (hw : w₀ ≤ w) (e : cv d g g' s a b t = xw d g s a b i w) : t = ρ ∧ w = Y := by
  rcases real_or hg' t with h | ⟨y, h⟩
  · have h1 := mem_ball_zero_iff.1 (cv_ball P.marks P.gen hA h)
    rw [e, P.xw_norm] at h1; exact absurd h1 (lt_irrefl _)
  · rw [cv_real h] at e
    have h2 := pp_inj (tgt_spec P.marks P.gen.tame P.gen.full0 s).1 e
    have h3 : y = sg i * w := mul_left_cancel₀ hA.pos.ne' (add_right_cancel h2)
    exact P.visit hg' hs ht hw (by rw [h, h3])

theorem xw_cont : Continuous (xw d g s a b i) := (pp_cont _).comp (by fun_prop)

/-- A point near the arc, in the half-plane. -/
theorem half_mem (P : Pocket γ d g s ρ i w₀ Y n x) (hA : Aff d g s a b) {ζ : ℂ} (h : ζ ∈ QuantumZipper.H) :
    tgt d g s * S04.cayley (a * ζ + b) ∈ Metric.ball (0 : ℂ) 1 := by
  have h3 := P106.cayley_bij.mapsTo (show (a : ℂ) * ζ + b ∈ QuantumZipper.H by
    show 0 < ((a : ℂ) * ζ + b).im
    rw [Complex.add_im, Complex.im_ofReal_mul, Complex.ofReal_im, add_zero]; exact mul_pos hA.pos h)
  rw [mem_ball_zero_iff] at h3 ⊢
  rw [norm_mul, (tgt_spec P.marks P.gen.tame P.gen.full0 s).1, one_mul]; exact h3

theorem half_target (P : Pocket γ d g s ρ i w₀ Y n x) (hA : Aff d g s a b) {ζ : ℂ} (h : ζ ∈ QuantumZipper.H) (T : ℝ≥0) :
    tch d g s (tgt d g s * S04.cayley (a * ζ + b)) ∈ targetComponent d g (s + T) ↔ ζ ∉ fwdHull (shiftDrive (drv g) s) T := by
  rw [hA.map ζ h, mem_dom_iff P.marks P.gen _ (P106.inv_mem P.gen s h).1, NNReal.coe_add,
    InteractingSLE.ZhanGT4.A2ImgEnd.mem_fwdHull_add_iff P.gen.drv_cont P.gen.drv_zero s.coe_nonneg T.coe_nonneg h]

/-- **The collar.** -/
theorem collar (P : Pocket γ d g s ρ i w₀ Y n x) (hA : Aff d g s a b) {w₁ w₂ : ℝ} (h1 : w₀ ≤ w₁) (h12 : w₁ ≤ w₂) (h2 : w₂ < Y) :
    ∃ O, IsOpen O ∧ xw d g s a b i '' Icc w₁ w₂ ⊆ O ∧ O ∩ Metric.ball 0 1 ⊆ pk d g s n '' Metric.ball 0 1 := by
  have hd := P.marks
  have hg := P.gen
  obtain ⟨g', hg', hs, hF⟩ := restart hg s
  have hch := tch_cht hd hg.tame hg.full0 s
  set C := xw d g s a b i '' Icc w₁ w₂ with hC
  have hCc : IsCompact C := isCompact_Icc.image xw_cont
  have hKc : IsCompact (cv d g g' s a b '' Icc 0 ρ) := isCompact_Icc.image (cv_cont hg' hA)
  have hdis : Disjoint C (cv d g g' s a b '' Icc 0 ρ) := by
    rw [disjoint_left]
    rintro _ ⟨w, hw, rfl⟩ ⟨t, ht, e⟩
    exact (hw.2.trans_lt h2).ne (P.meet hA hg' hs ht.2 (h1.trans hw.1) e).2
  obtain ⟨δ', hδ', hsep⟩ := hdis.exists_thickenings hCc hKc.isClosed
  set δ := min δ' 1 with hδdef
  have hδ : 0 < δ := lt_min hδ' one_pos
  have hCO : C ⊆ Metric.thickening δ C := Metric.self_subset_thickening hδ C
  have hOo : IsOpen (Metric.thickening δ C) := Metric.isOpen_thickening
  refine ⟨_, hOo, hCO, ?_⟩
  set N0 := Metric.thickening δ C ∩ Metric.ball 0 1 with hN0
  have hN0c : IsPreconnected N0 := collar_conn (isPreconnected_Icc.image _ xw_cont.continuousOn)
    (by rintro _ ⟨w, -, rfl⟩; exact P.xw_norm w) hδ (min_le_right _ _)
  have hN0o : IsOpen N0 := hOo.inter Metric.isOpen_ball
  have hNc : IsPreconnected (tch d g s '' N0) := hN0c.image _ (hch.diff.continuousOn.mono inter_subset_right)
  have hNo : IsOpen (tch d g s '' N0) :=
    QuantumZipper.CA.isOpen_image_of_injOn Metric.isOpen_ball hch.diff hch.bij.injOn hN0o inter_subset_right
  have hcompl : tch d g s '' N0 ⊆ complementAt d g (s + ρ) := by
    rintro _ ⟨z, hz, rfl⟩
    have k1 := P112.comp_sub (P112.target_spec hd hg.tame s).1 (hch.bij.mapsTo hz.2)
    refine ⟨k1.1, ?_⟩
    rintro ⟨u, hu, e⟩
    rcases le_or_gt u s with k | k
    · exact k1.2 ⟨u, ⟨hu.1, k⟩, e⟩
    · obtain ⟨t, ht, -, e'⟩ := pre_curve hd hg hA hg' hF hz.2 ⟨u, ⟨k, hu.2⟩, e⟩
      refine disjoint_left.1 hsep (Metric.thickening_mono (min_le_left _ _) C hz.1) ?_
      exact Metric.self_subset_thickening hδ' _ ⟨t, ht, e'⟩
  -- near the first point of the arc
  have hw1 : 0 < w₁ := P.w0.trans_le h1
  have hS := QuantumZipper.RS.continuous_shiftDrive hg.drv_cont s
  have hS0 : shiftDrive (drv g) s 0 = 0 := by simp [shiftDrive]
  have hnear : ∀ᶠ ζ in 𝓝 ((sg i * w₁ : ℝ) : ℂ), tgt d g s * S04.cayley (a * ζ + b) ∈ Metric.thickening δ C :=
    (hA.lim (tendsto_id (x := 𝓝 ((sg i * w₁ : ℝ) : ℂ)))) (hOo.mem_nhds (hCO ⟨w₁, ⟨le_rfl, h12⟩, rfl⟩))
  have hHne : (𝓝[QuantumZipper.H] ((sg i * w₁ : ℝ) : ℂ)).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.1 (InteractingSLE.closure_H ▸ (show (0 : ℝ) ≤ ((sg i * w₁ : ℝ) : ℂ).im by simp))
  have hearly : ∀ u < s + ρ, tch d g s '' N0 ⊆ targetComponent d g u := by
    intro u hu
    rcases le_total u s with k | k
    · rintro _ ⟨z, hz, rfl⟩
      exact P103.target_antitone d g k (hch.bij.mapsTo hz.2)
    · obtain ⟨T, rfl⟩ := exists_add_of_le k
      have hT : T < ρ := lt_of_add_lt_add_left hu
      have h3 := (alv_iff hS hS0 (sgy_ne i hw1) T.coe_nonneg).1 (P.live_ge h1 hT)
      obtain ⟨ζ, ⟨hζ1, hζ2⟩, hζ3⟩ := (((hnear.filter_mono nhdsWithin_le_nhds).and
        (mem_nhdsWithin_of_mem_nhds (isClosed_closure.isOpen_compl.mem_nhds h3))).and
        (show ∀ᶠ ζ in 𝓝[QuantumZipper.H] ((sg i * w₁ : ℝ) : ℂ), ζ ∈ QuantumZipper.H from self_mem_nhdsWithin)).exists
      refine P112.comp_max (P112.target_spec hd hg.tame (s + T)).1 hNc (fun z hz => ?_)
        (mem_image_of_mem _ ⟨hζ1, P.half_mem hA hζ3⟩) ((P.half_target hA hζ3 T).2 fun k => hζ2 (subset_closure k))
      have h4 := hcompl hz
      exact ⟨h4.1, fun k => h4.2 (image_mono (Icc_subset_Icc_right (by gcongr)) k)⟩
  have hlate : Disjoint (tch d g s '' N0) (targetComponent d g (s + ρ)) := by
    rw [disjoint_iff_inter_eq_empty, ← not_nonempty_iff_eq_empty]
    rintro ⟨z, hz, hzT⟩
    have hsub := P112.comp_max (P112.target_spec hd hg.tame (s + ρ)).1 hNc hcompl hz hzT
    have h3 : ((sg i * w₁ : ℝ) : ℂ) ∈ closure (fwdHull (shiftDrive (drv g) s) ρ) := by
      by_contra k
      exact P.dead_le hw1 (h12.trans h2.le) ((alv_iff hS hS0 (sgy_ne i hw1) ρ.coe_nonneg).2 k)
    obtain ⟨ζ, hζ1, hζ2⟩ := ((mem_closure_iff_frequently.1 h3).and_eventually hnear).exists
    have hζH := QuantumZipper.fwdHull_mono.2 _ hζ1
    exact (P.half_target hA hζH ρ).1 (hsub (mem_image_of_mem _ ⟨hζ2, P.half_mem hA hζH⟩)) hζ1
  obtain ⟨ζ, hζ1, hζ3⟩ := ((hnear.filter_mono (nhdsWithin_le_nhds (s := QuantumZipper.H))).and
    (show ∀ᶠ ζ in 𝓝[QuantumZipper.H] ((sg i * w₁ : ℝ) : ℂ), ζ ∈ QuantumZipper.H from self_mem_nhdsWithin)).exists
  obtain ⟨m, y, k1, k2, k3⟩ := region_of hd hg γ hNo (Nonempty.image _ ⟨_, hζ1, P.half_mem hA hζ3⟩) hNc hearly hlate hcompl
  obtain rfl := P.uniq m y k1 k2
  obtain ⟨-, r2, r3, -⟩ := P.facts
  intro z hz
  obtain ⟨w, hw, e⟩ := (P.cuts.chart hd P.fair).bij.surjOn (k3 (mem_image_of_mem _ hz))
  refine ⟨w, hw, hch.bij.injOn (r2 w hw) hz.2 ?_⟩
  rw [← r3 w (mem_ball_zero_iff.1 hw).le]; exact e

/-- **The relative chart with its collar.** -/
theorem rel (P : Pocket γ d g s ρ i w₀ Y n x) (hA : Aff d g s a b) {w₁ w₂ : ℝ} (h1 : w₀ ≤ w₁) (h12 : w₁ ≤ w₂) (h2 : w₂ < Y) {w : ℝ}
    (hw : w ∈ Icc w₁ w₂) : ∃ O q, xw d g s a b i '' Icc w₁ w₂ ⊆ O ∧ Rel (pk d g s n) O (xw d g s a b i w) q := by
  obtain ⟨O, hO, hCO, hsub⟩ := P.collar hA h1 h12 h2
  obtain ⟨r1, r2, r3, r4⟩ := P.facts
  have hm : xw d g s a b i w ∈ O := hCO ⟨w, hw, rfl⟩
  have hcl : xw d g s a b i w ∈ pk d g s n '' Metric.closedBall 0 1 := by
    have hK : IsClosed (pk d g s n '' Metric.closedBall 0 1) := ((isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn r1).isClosed
    refine closure_minimal (hsub.trans (image_mono Metric.ball_subset_closedBall)) hK ?_
    have h3 : xw d g s a b i w ∈ closure (Metric.ball (0 : ℂ) 1) := by
      rw [closure_ball (0 : ℂ) one_ne_zero]; exact mem_closedBall_zero_iff.2 (P.xw_norm w).le
    exact hO.inter_closure ⟨hm, h3⟩
  obtain ⟨q, hq, e⟩ := hcl
  have hq1 : ‖q‖ = 1 := by
    refine le_antisymm (mem_closedBall_zero_iff.1 hq) (not_lt.1 fun k => ?_)
    have := mem_ball_zero_iff.1 (r2 q (mem_ball_zero_iff.2 k))
    rw [e, P.xw_norm] at this; exact lt_irrefl _ this
  exact ⟨O, q, hCO, r4, r1, hO, hsub, P.xw_norm w, hq1, e, hm⟩

/-- **The root has one access from the region.** -/
theorem one_root (P : Pocket γ d g s ρ i w₀ Y n x) (hA : Aff d g s a b) {p q : ℂ} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1)
    (e1 : pk d g s n p = xw d g s a b i Y) (e2 : pk d g s n q = xw d g s a b i Y) : p = q := by
  have hd := P.marks
  have hg := P.gen
  obtain ⟨g', hg', hs, hF⟩ := restart hg s
  have hch := tch_cht hd hg.tame hg.full0 s
  obtain ⟨r1, r2, r3, r4⟩ := P.facts
  obtain ⟨O, q0, -, hR⟩ := P.rel hA le_rfl le_rfl P.wY (w := w₀) ⟨le_rfl, le_rfl⟩
  have hBch := P.cuts.chart hd P.fair
  set K := cv d g g' s a b '' Icc 0 ρ with hK
  have hKc : IsCompact K := isCompact_Icc.image (cv_cont hg' hA)
  -- the image of the disk is the part of the disk which the chart sends to the region
  have hV : ∀ z ∈ Metric.ball (0 : ℂ) 1, z ∈ pk d g s n '' Metric.ball 0 1 ↔ tch d g s z ∈ reg d g n := fun z hz => by
    constructor
    · rintro ⟨w, hw, rfl⟩
      rw [← r3 w (mem_ball_zero_iff.1 hw).le]; exact hBch.bij.mapsTo hw
    · intro k
      obtain ⟨w, hw, e⟩ := hBch.bij.surjOn k
      exact ⟨w, hw, hch.bij.injOn (r2 w hw) hz (by rw [← r3 w (mem_ball_zero_iff.1 hw).le]; exact e)⟩
  have hVc : IsPreconnected (pk d g s n '' Metric.ball 0 1) :=
    (convex_ball (0 : ℂ) 1).isPreconnected.image _ (r1.mono Metric.ball_subset_closedBall)
  have hVK : pk d g s n '' Metric.ball 0 1 ⊆ IGBlueprint.D \ K := by
    rintro _ ⟨w, hw, rfl⟩
    refine ⟨r2 w hw, ?_⟩
    rintro ⟨t, ht, e⟩
    have k1 := (hV _ (r2 w hw)).1 ⟨w, hw, rfl⟩
    rw [← e, cv_trace hd hg hA hg' hF] at k1
    exact (P112.comp_sub P.comp k1).2 ⟨s + t, ⟨zero_le, by gcongr; exact ht.2⟩, rfl⟩
  have hcomp : IsComp (IGBlueprint.D \ K) (pk d g s n '' Metric.ball 0 1) := by
    have h0 : pk d g s n 0 ∈ pk d g s n '' Metric.ball 0 1 := ⟨0, by simp, rfl⟩
    refine ⟨_, hVK h0, Subset.antisymm (hVc.subset_connectedComponentIn h0 hVK) fun z hz => ?_⟩
    have hCs : connectedComponentIn (IGBlueprint.D \ K) (pk d g s n 0) ⊆ IGBlueprint.D \ K := connectedComponentIn_subset _ _
    refine (hV z (hCs hz).1).2 ?_
    refine P112.comp_max P.comp (isPreconnected_connectedComponentIn.image (tch d g s) (hch.diff.continuousOn.mono fun z hz => (hCs hz).1))
      ?_ (mem_image_of_mem _ (mem_connectedComponentIn (hVK h0))) ((hV _ (hVK h0).1).1 h0) (mem_image_of_mem _ hz)
    rintro _ ⟨v, hv, rfl⟩
    have k1 := P112.comp_sub (P112.target_spec hd hg.tame s).1 (hch.bij.mapsTo (hCs hv).1)
    refine ⟨k1.1, ?_⟩
    rintro ⟨u, hu, e⟩
    rcases le_or_gt u s with k | k
    · exact k1.2 ⟨u, ⟨hu.1, k⟩, e⟩
    · obtain ⟨t, ht, -, e'⟩ := pre_curve hd hg hA hg' hF (hCs hv).1 ⟨u, ⟨k, hu.2⟩, e⟩
      exact (hCs hv).2 ⟨t, ht, e'⟩
  have conv : ∀ y t : ℝ, Alv (shiftDrive (drv g) s) y t ↔ Alv (drv g') y t := fun y t =>
    exists_congr fun v => InteractingSLE.isForwardSol_congr_drive hs
  have hend : cv d g g' s a b ρ = xw d g s a b i Y := cv_real (last_visit hg' i (P.w0.trans P.wY)
    ⟨P.sw.1, fun r hr => (conv _ _).1 (P.sw.2.1 r hr), fun k => P.sw.2.2 ((conv _ _).2 k)⟩ fun y hy => (conv _ _).1 (P.last y hy))
  have hne : ∀ t < ρ, cv d g g' s a b t ≠ xw d g s a b i Y := fun t ht e => ht.ne (P.meet hA hg' hs ht.le P.wY.le e).1
  have hPn := P.xw_norm (a := a) (b := b) Y
  refine hR.cht.one hKc hcomp (P := xw d g s a b i Y) ?_ hp hq e1 e2
  have e : P112.rim K \ {xw d g s a b i Y} = range (pp (xw d g s a b i Y)) ∪ cv d g g' s a b '' Ico 0 ρ := by
    ext z; constructor
    · rintro ⟨h3 | ⟨t, ht, rfl⟩, h4⟩
      · obtain ⟨y, hy⟩ := pp_surj hPn (mem_sphere_zero_iff_norm.1 h3) h4
        exact Or.inl ⟨y, hy⟩
      · exact Or.inr ⟨t, ⟨ht.1, lt_of_le_of_ne ht.2 fun k => h4 (by rw [k, hend]; rfl)⟩, rfl⟩
    · rintro (⟨y, rfl⟩ | ⟨t, ht, rfl⟩)
      · exact ⟨Or.inl (mem_sphere_zero_iff_norm.2 (pp_norm hPn y)), pp_ne hPn y⟩
      · exact ⟨Or.inr ⟨t, ⟨ht.1, ht.2.le⟩, rfl⟩, hne t ht.2⟩
  rw [e]
  have h0 : cv d g g' s a b 0 = pp (tgt d g s) (a * (0 : ℝ) + b) := cv_real (by rw [hg'.full0]; simp)
  obtain ⟨y, hy⟩ := pp_surj hPn (z := cv d g g' s a b 0)
    (by rw [h0]; exact pp_norm (tgt_spec hd hg.tame hg.full0 s).1 _) (hne 0 P.pos)
  exact IsPreconnected.union (cv d g g' s a b 0) ⟨y, hy⟩ ⟨0, ⟨le_rfl, P.pos⟩, rfl⟩ (isPreconnected_range (pp_cont _))
    (isPreconnected_Ico.image _ (cv_cont hg' hA).continuousOn)

/-- **The incoming access goes to the root.** -/
theorem incoming (P : Pocket γ d g s ρ i w₀ Y n x) (hA : Aff d g s a b) (h1 : (𝓝[incomingTimes d g x] x.time).NeBot)
    (h2 : Tendsto (fun u => primePreimage x.chart (parentTrace d g u)) (𝓝[incomingTimes d g x] x.time) (𝓝 (incomingPrime d g x)))
    (h3 : incomingPrime d g x ∈ S04.boundaryCircle) : pk d g s n (incomingPrime d g x) = xw d g s a b i Y := by
  have hd := P.marks
  have hg := P.gen
  obtain ⟨g', hg', hs, hF⟩ := restart hg s
  have hch := tch_cht hd hg.tame hg.full0 s
  obtain ⟨r1, r2, r3, r4⟩ := P.facts
  have hBch := P.cuts.chart hd P.fair
  have hxc : x.chart = componentChart (reg d g n) := by rw [(P100.raw_iff.1 P.raw).2.2]; rfl
  have conv : ∀ y t : ℝ, Alv (shiftDrive (drv g) s) y t ↔ Alv (drv g') y t := fun y t =>
    exists_congr fun v => InteractingSLE.isForwardSol_congr_drive hs
  have hend' : g'.full ρ = ((sg i * Y : ℝ) : ℂ) := last_visit hg' i (P.w0.trans P.wY)
    ⟨P.sw.1, fun r hr => (conv _ _).1 (P.sw.2.1 r hr), fun k => P.sw.2.2 ((conv _ _).2 k)⟩ fun y hy => (conv _ _).1 (P.last y hy)
  have hend : cv d g g' s a b ρ = xw d g s a b i Y := cv_real hend'
  rw [P.time] at h1 h2
  have hsubc : Tendsto (fun u : ℝ≥0 => u - s) (𝓝[incomingTimes d g x] (s + ρ)) (𝓝 ρ) := by
    have : Tendsto (fun u : ℝ≥0 => u - s) (𝓝 (s + ρ)) (𝓝 (s + ρ - s)) := (continuous_id.sub continuous_const).tendsto _
    rw [add_tsub_cancel_left] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hnear : ∀ᶠ u in 𝓝[incomingTimes d g x] (s + ρ), dist (g'.full (u - s)) ((sg i * Y : ℝ) : ℂ) < Y - w₀ := by
    have := (hg'.tame.1.tendsto ρ).comp hsubc
    rw [hend'] at this
    exact this (Metric.ball_mem_nhds _ (sub_pos.2 P.wY))
  have hlate : ∀ᶠ u in 𝓝[incomingTimes d g x] (s + ρ), s < u :=
    (lt_mem_nhds (lt_add_of_pos_right s P.pos)).filter_mono nhdsWithin_le_nhds
  have key : ∀ᶠ u in 𝓝[incomingTimes d g x] (s + ρ), ‖primePreimage x.chart (parentTrace d g u)‖ = 1 ∧
      pk d g s n (primePreimage x.chart (parentTrace d g u)) = cv d g g' s a b (u - s) := by
    filter_upwards [hnear, hlate, self_mem_nhdsWithin] with u k1 k2 k3
    obtain ⟨m1, -, q, ⟨hq1, hq2⟩, -⟩ := k3
    rw [P.time] at m1
    obtain ⟨t, rfl⟩ := exists_add_of_le k2.le
    rw [add_tsub_cancel_left] at k1 ⊢
    have ht : t < ρ := lt_of_add_lt_add_left m1
    have hH : g'.full t ∈ QuantumZipper.H := by
      refine (real_or hg' t).resolve_right ?_
      rintro ⟨y, hy⟩
      have hyw : y = sg i * (sg i * y) := by cases i <;> simp [sg]
      rw [hy, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at k1
      have hw : |sg i * y - Y| < Y - w₀ := by
        have : |y - sg i * Y| = |sg i * y - Y| := by
          cases i
          · simp [sg]
          · simp only [sg, ↓reduceIte, neg_mul, one_mul]; rw [← abs_neg]; congr 1; ring
        rwa [this] at k1
      have h5 := (abs_lt.1 hw).1
      exact ht.ne (P.visit hg' hs ht.le (w := sg i * y) (by linarith) (by rw [hy, ← hyw])).1
    have hsp : ‖primePreimage x.chart (parentTrace d g (s + t))‖ = 1 ∧
        x.chart (primePreimage x.chart (parentTrace d g (s + t))) = parentTrace d g (s + t) := by
      rw [hxc] at hq2 ⊢
      exact P112.prime_spec hBch ⟨q, hq1, hq2⟩
    refine ⟨hsp.1, ?_⟩
    have e1 : tch d g s (pk d g s n (primePreimage x.chart (parentTrace d g (s + t)))) = tch d g s (cv d g g' s a b t) := by
      rw [← r3 _ hsp.1.le, cv_trace hd hg hA hg' hF t, ← hxc]; exact hsp.2
    have hb := cv_ball hd hg hA hH
    have hT := hch.bij.mapsTo hb
    have hle : ‖pk d g s n (primePreimage x.chart (parentTrace d g (s + t)))‖ ≤ 1 := by
      have h6 : MapsTo (pk d g s n) (Metric.ball 0 1) (Metric.closedBall 0 1) := fun z hz => Metric.ball_subset_closedBall (r2 z hz)
      have h7 := h6.closure_of_continuousOn (by rwa [closure_ball (0 : ℂ) one_ne_zero])
      rw [closure_ball (0 : ℂ) one_ne_zero, Metric.isClosed_closedBall.closure_eq] at h7
      exact mem_closedBall_zero_iff.1 (h7 (mem_closedBall_zero_iff.2 hsp.1.le))
    refine hch.bij.injOn (mem_ball_zero_iff.2 (lt_of_le_of_ne hle fun k => hch.off k ?_)) hb e1
    rw [e1]; exact hT
  have L1 : Tendsto (fun u => pk d g s n (primePreimage x.chart (parentTrace d g u))) (𝓝[incomingTimes d g x] (s + ρ))
      (𝓝 (pk d g s n (incomingPrime d g x))) :=
    (r1 _ (mem_closedBall_zero_iff.2 (show ‖incomingPrime d g x‖ = 1 from h3).le)).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨h2, key.mono fun u hu => mem_closedBall_zero_iff.2 hu.1.le⟩)
  have L2 : Tendsto (fun u => cv d g g' s a b (u - s)) (𝓝[incomingTimes d g x] (s + ρ)) (𝓝 (xw d g s a b i Y)) := by
    rw [← hend]; exact ((cv_cont hg' hA).tendsto ρ).comp hsubc
  exact tendsto_nhds_unique L1 (L2.congr' (key.mono fun u hu => hu.2.symm))

end Pocket

end CriticalFK.P114
