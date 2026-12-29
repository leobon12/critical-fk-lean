import CriticalFK.P114Side
import CriticalFK.P114Dicho
import CriticalFK.P114Coord
import CriticalFK.P100Flip
import CriticalFK.P149ChildSeparation

/-! P114: if all restarts of a branch have strictly increasing swallowing times on one side, no negative cut is on that side. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal
namespace CriticalFK.P114
open CriticalFK.S05
open IGBlueprint (value half pt)
open P112 (Marks)
open P106 (Gen drv dom)
open P105 (CutOff)
open QuantumZipper (H fwdMap fwdMapInv fwdHull)
open QuantumZipper.RS (shiftDrive)
open MoT.S15A1 (aft)

variable {d : MarkedD} {g : Geometry} {q : ℂ}

/-- The trace on the line. -/
def tl (g : Geometry) : ℝ → ℂ := fun t => g.full t.toNNReal

theorem tl_img (g : Geometry) (a b : ℝ≥0) : tl g '' Icc (a : ℝ) b = g.full '' Icc a b := by
  ext z
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨t.toNNReal, ⟨NNReal.le_toNNReal_of_coe_le ht.1, Real.toNNReal_le_iff_le_coe.2 ht.2⟩, rfl⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨t, ⟨ht.1, ht.2⟩, by simp [tl]⟩

theorem tl_trace (hg : Gen g) : InteractingSLE.IsLoewnerTrace (drv g) (tl g) := InteractingSLE.isLoewnerTrace_of_isGeneratingTrace hg.gen

/-- The region in the half-plane. -/
def Hu (d : MarkedD) (U : Set ℂ) : Set ℂ := H ∩ Ma d ⁻¹' U

/-- The probe `q` is in a region which is cut off. -/
structure Off (d : MarkedD) (g : Geometry) (q : ℂ) : Prop where
  mem : q ∈ bornRegion d g q
  ne : bornRegion d g q ≠ targetComponent d g (birthTime d g q).toNNReal

section Aux
variable (hd : Marks d) (hg : Gen g) (k : Off d g q)
include hd hg k

omit hd hg in
theorem Off.disk : bornRegion d g q ⊆ Metric.ball 0 1 := (P112.comp_sub (P149.bornRegion_component k.mem)).trans sdiff_subset

omit k in
theorem mem_dom_iff (s : ℝ≥0) {w : ℂ} (hw : w ∈ H) : Ma d w ∈ targetComponent d g s ↔ w ∉ fwdHull (drv g) s := by
  rw [target_ma hd hg]
  constructor
  · rintro ⟨v, hv, e⟩
    rw [← ma_inj hd (show 0 ≤ v.im from le_of_lt hv.1) (show 0 ≤ w.im from le_of_lt hw) e]; exact hv.2
  · exact fun h => ⟨w, ⟨hw, h⟩, rfl⟩

/-- **A born region is cut off by the trace in the half-plane.** -/
theorem Off.cutOff : CutOff (drv g) (tl g) (birthTime d g q).toNNReal (Hu d (bornRegion d g q)) := by
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = (birthTime d g q).toNNReal := ⟨_, rfl⟩
  obtain ⟨U, hU⟩ : ∃ U, U = bornRegion d g q := ⟨_, rfl⟩
  have hc := P149.bornRegion_component k.mem
  have hUD := k.disk
  have hbef := fun s => P149.bornRegion_before (s := s) k.mem
  have hoff := P149.bornRegion_off_target k.mem k.ne
  have hqU := k.mem
  rw [← hU, ← hτ] at hoff hc
  rw [← hU] at hUD hbef hqU
  rw [← hτ] at hbef
  rw [← hτ, ← hU]
  have hcont : ContinuousOn (Ma d) H := fun w hw => (ma_diff hd (le_of_lt hw)).continuousAt.continuousWithinAt
  have hd' : DifferentiableOn ℂ (Ma d) H := fun w hw => (ma_diff hd (le_of_lt hw)).differentiableWithinAt
  obtain ⟨i1, i2, i3, i4⟩ := P110.inv_facts QuantumZipper.isOpen_H hd' (ma_bij hd)
  have hUo : IsOpen U := P112.comp_open (isCompact_Icc.image (P103.parentTrace_continuous d hg.tame)).isClosed hc
  have himg : Hu d U = Function.invFunOn (Ma d) H '' U := by
    ext z
    constructor
    · exact fun hz => ⟨_, hz.2, i3 z hz.1⟩
    · rintro ⟨w, hw, rfl⟩
      exact ⟨i2.mapsTo (hUD hw), by show Ma d _ ∈ U; rwa [i4 w (hUD hw)]⟩
  have hcp : complementAt d g τ = Ma d '' (H \ g.full '' Icc 0 τ) := compl_ma hd hg.tame τ
  have him : tl g '' Icc 0 (τ : ℝ) = g.full '' Icc 0 τ := by have := tl_img g 0 τ; rwa [NNReal.coe_zero] at this
  have hoffT : ∀ z ∈ Hu d U, z ∉ g.full '' Icc 0 τ := fun z hz hn => by
    have h1 := P112.comp_sub hc hz.2
    rw [show IGBlueprint.D \ _ = complementAt d g τ from rfl, hcp] at h1
    obtain ⟨v, hv, e⟩ := h1
    rw [ma_inj hd (show 0 ≤ v.im from le_of_lt hv.1) (show 0 ≤ z.im from le_of_lt hz.1) e] at hv
    exact hv.2 hn
  refine ⟨?_, hcont.isOpen_inter_preimage QuantumZipper.isOpen_H hUo, inter_subset_left, fun z hz hzH hzn => ?_, ?_, ?_, ?_⟩
  · rw [himg]; exact (P112.comp_conn hc).image _ (i1.continuousOn.mono hUD)
  · rw [him] at hzn
    have h1 : Ma d z ∈ complementAt d g τ := by rw [hcp]; exact mem_image_of_mem _ ⟨hzH, hzn⟩
    have h2 : Ma d z ∈ closure U := by
      refine closure_mono ?_ (((hcont z hzH).mono (inter_subset_left : Hu d U ⊆ H)).mem_closure_image hz)
      rintro _ ⟨x, hx, rfl⟩; exact hx.2
    have h3 : IsPreconnected (insert (Ma d z) U) := (P112.comp_conn hc).subset_closure (subset_insert _ _)
      (insert_subset h2 subset_closure)
    exact ⟨hzH, P112.comp_max hc h3 (insert_subset h1 (P112.comp_sub hc)) (mem_insert_of_mem _ hqU) hqU (mem_insert _ _)⟩
  · intro z hz; rw [him]; exact hoffT z hz
  · intro z hz
    by_contra hn
    exact disjoint_left.1 hoff hz.2 ((mem_dom_iff hd hg _ hz.1).2 hn)
  · intro u hu hus
    lift u to ℝ≥0 using hu
    exact disjoint_left.2 fun z hz hn => (mem_dom_iff hd hg u hz.1).1 (hbef u (by exact_mod_cast hus) hz.2) hn

omit hg in
/-- The probe in the half-plane. -/
theorem Off.probe : ∃ w ∈ Hu d (bornRegion d g q), Ma d w = q ∧
    value (IGBlueprint.InverseOn (parentChart d) half (pt q)) = w := by
  obtain ⟨w, hw, e⟩ := (ma_bij hd).surjOn (k.disk k.mem)
  refine ⟨w, ⟨hw, by rw [mem_preimage, e]; exact k.mem⟩, e, ?_⟩
  rw [← e]; exact P100.inverse_pt hd hw

theorem Off.pos : 0 < (birthTime d g q).toNNReal := by
  refine pos_iff_ne_zero.2 fun h0 => ?_
  obtain ⟨w, hw, e, -⟩ := k.probe hd
  have h1 := disjoint_left.1 (P149.bornRegion_off_target k.mem k.ne) k.mem
  rw [h0, ← e, mem_dom_iff hd hg _ hw.1, NNReal.coe_zero, MoT.S22G10.fwdHull_zero hg.drv_cont] at h1
  exact h1 (notMem_empty _)

omit hd hg k in
/-- An interval which is swallowed at one time spoils strictly increasing swallowing times. -/
theorem no_strict {i : Bool} (hn : ∀ t, (pr i g).1 t = sg i * g.driver t) {ζ : ℝ≥0} (hS : aft ζ (pr i g).1 ∈ AllS)
    {q q' r : ℝ} (hq : 0 < q) (hqq : q < q') (h : InteractingSLE.RealSwallowAt (shiftDrive (drv g) ζ) (sg i * q) r) (h' : InteractingSLE.RealSwallowAt (shiftDrive (drv g) ζ) (sg i * q') r) : False := by
  have h0 : aft ζ (pr i g).1 0 = 0 := by rw [MoT.S15A1.aft_apply, add_zero, sub_self]
  obtain ⟨n, hn1⟩ := exists_nat_gt q'
  obtain ⟨t, ht, t1, t2⟩ := (strQ_iff h0 le_rfl).1 (mem_iInter.1 hS n) q q' hq hqq hn1
  have e : ∀ s, 0 ≤ s → ln (aft ζ (pr i g).1) s = sg i * shiftDrive (drv g) ζ s := fun s hs => by
    show (pr i g).1 (ζ + s.toNNReal) - (pr i g).1 ζ = sg i * (g.driver ((ζ : ℝ) + s).toNNReal - g.driver (ζ : ℝ).toNNReal)
    rw [hn, hn, Real.toNNReal_add ζ.coe_nonneg hs, Real.toNNReal_coe, mul_sub]
  have key : ∀ y t, Alv (ln (aft ζ (pr i g).1)) y t ↔ Alv (shiftDrive (drv g) ζ) (sg i * y) t := fun y t => by
    refine (exists_congr fun v => InteractingSLE.isForwardSol_congr_drive e).trans ?_
    cases i
    · simp only [sg, Bool.false_eq_true, ↓reduceIte, one_mul]; exact Iff.rfl
    · have := alv_neg (W := shiftDrive (drv g) ζ) (x := -y) (t := t)
      rw [neg_neg] at this
      simp only [sg, ↓reduceIte, neg_one_mul]; exact this
  rw [key] at t1 t2
  have hr : r ≤ t := not_lt.1 fun h1 => t2 (h.2.1 t ⟨ht, h1⟩)
  obtain ⟨v, hv⟩ := t1
  exact h'.2.2 ⟨v, hv.1.mono (Icc_subset_Icc_right hr), fun s hs => hv.2 s ⟨hs.1, hs.2.trans hr⟩⟩

end Aux

/-- **No negative cut lies on a side on which all restarts have strictly increasing swallowing times.** -/
theorem no_negative_cut (hd : Marks d) (hg : Nice g) (k : Off d g q) (hnp : ¬ isPositiveBirth g (birthTime d g q).toNNReal)
    (h0 : (pr (birthSide d g q) g).1 ∈ AllS)
    (h : ∀ m, aft (zt (birthSide d g q) g (rationalTime m)) (pr (birthSide d g q) g).1 ∈ AllS) : False := by
  obtain ⟨i, hi⟩ : ∃ i, i = birthSide d g q := ⟨_, rfl⟩
  rw [← hi] at h0 h
  have hG := hg.gen
  have c := k.cutOff hd hG
  have hpos := k.pos hd hG
  obtain ⟨w, hw, -, hwv⟩ := k.probe hd
  -- the side of the cut
  have hside : birthSide d g q = true ↔ ∀ᶠ u : ℝ in 𝓝[<] ((birthTime d g q).toNNReal : ℝ), (fwdMap (drv g) u w).re < 0 := by
    have := P100.side_free (d := d) (g := g) (q := q) fun ⟨n, a, hn⟩ => hnp ⟨n, a, _, hn, rfl⟩
    rwa [hwv] at this
  rw [← hi] at hside
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = (birthTime d g q).toNNReal := ⟨_, rfl⟩
  rw [← hτ] at c hpos hside hnp
  obtain ⟨U, hU⟩ : ∃ U, U = Hu d (bornRegion d g q) := ⟨_, rfl⟩
  rw [← hU] at c hw
  have hη := tl_trace hG
  have hWc := hG.drv_cont
  have hW0 := hG.drv_zero
  -- the start and the restarts before the cut
  let Z : Set ℝ≥0 := {ζ | ζ < τ ∧ ζ ∈ Zg g ∧ aft ζ (pr i g).1 ∈ AllS}
  have hZ0 : (0 : ℝ≥0) ∈ Z := ⟨hpos, hg.zero, by
    have : aft 0 (pr i g).1 = (pr i g).1 := ContinuousMap.ext fun t => by
      rw [MoT.S15A1.aft_apply, zero_add, hg.pr0 i, sub_zero]
    rw [this]; exact h0⟩
  have hfr : ∀ ζ ∈ Z, frontier U ⊆ tl g '' Icc (ζ : ℝ) τ := fun ζ hζ => by
    have hus : (ζ : ℝ) < τ := by exact_mod_cast hζ.1
    refine (free_or_arc hη hWc hW0 c ζ.coe_nonneg hus).resolve_left ?_
    rintro ⟨x, hx, hf⟩
    have hs := free_sign hη hWc hW0 c ζ.coe_nonneg hus hx hf hw
    have hsx : 0 < sg i * x := by
      cases i
      · simp only [sg, Bool.false_eq_true, ↓reduceIte, one_mul]
        rcases lt_or_gt_of_ne hx with h1 | h1
        · exact absurd (hside.2 (hs.1 h1)) (by simp)
        · exact h1
      · simp only [sg, ↓reduceIte, neg_one_mul]
        rcases lt_or_gt_of_ne hx with h1 | h1
        · exact neg_pos.2 h1
        · have h2 := hside.1 rfl
          have hne : (𝓝[<] (τ : ℝ)).NeBot := inferInstance
          obtain ⟨u, h3, h4⟩ := (h2.and (hs.2 h1)).exists
          exact absurd h3 (not_lt.2 h4.le)
    obtain ⟨ε, hε, hf⟩ := hf
    -- two points of the interval
    have hsw : ∀ y : ℝ, y ≠ 0 → |y - x| < ε → InteractingSLE.RealSwallowAt (shiftDrive (drv g) ζ) y (τ - ζ) := fun y hy hyx => by
      have hyb : (y : ℂ) ∈ Metric.ball (x : ℂ) ε := by
        rwa [Metric.mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real]
      refine CutOff.swallow hη hWc hW0 c ζ.coe_nonneg hus hy ⟨ε - dist (y : ℂ) x, sub_pos.2 hyb,
        (inter_subset_inter_left _ (Metric.ball_subset_ball' (by rw [sub_add_cancel]))).trans hf⟩
    have hsg : ∀ z : ℝ, |sg i * (sg i * x + z) - x| = |z| := fun z => by
      rw [mul_add, sg_sq, add_sub_cancel_left, abs_mul]
      cases i <;> simp [sg]
    refine no_strict (i := i) (fun t => (hg.pr i t).1) hζ.2.2 (q := sg i * x) (q' := sg i * x + ε / 2) hsx (by linarith)
      (hsw _ (mul_ne_zero (sg_ne i) hsx.ne') (by rw [sg_sq, sub_self, abs_zero]; exact hε))
      (hsw _ (mul_ne_zero (sg_ne i) (by linarith)) (by rw [hsg, abs_of_pos (half_pos hε)]; linarith))
  -- the last restart
  have hbd : BddAbove Z := ⟨τ, fun ζ hζ => hζ.1.le⟩
  obtain ⟨G, hGd⟩ : ∃ G, G = sSup Z := ⟨_, rfl⟩
  have hGle : G ≤ τ := hGd ▸ csSup_le ⟨0, hZ0⟩ fun ζ hζ => hζ.1.le
  have hGz : G ∈ Zg g := by
    have h1 := csSup_mem_closure ⟨0, hZ0⟩ hbd
    rw [← hGd] at h1
    exact hg.closed.closure_subset_iff.2 (fun ζ hζ => hζ.2.1) h1
  have hη' : Continuous (tl g) := hG.tame.1.comp continuous_real_toNNReal
  have hfrG : frontier U ⊆ tl g '' Icc (G : ℝ) τ := fun p hp => by
    have hcp : IsCompact (Icc (0 : ℝ) τ ∩ tl g ⁻¹' {p}) := isCompact_Icc.inter_right (isClosed_singleton.preimage hη')
    have hne : (Icc (0 : ℝ) τ ∩ tl g ⁻¹' {p}).Nonempty := by
      obtain ⟨t, ht, e⟩ := hfr 0 hZ0 hp
      exact ⟨t, by rwa [NNReal.coe_zero] at ht, e⟩
    have hm := hcp.sSup_mem hne
    refine ⟨_, ⟨?_, hm.1.2⟩, hm.2⟩
    have h0 : 0 ≤ sSup (Icc (0 : ℝ) τ ∩ tl g ⁻¹' {p}) := hm.1.1
    have : G ≤ (sSup (Icc (0 : ℝ) τ ∩ tl g ⁻¹' {p})).toNNReal := hGd ▸ csSup_le ⟨0, hZ0⟩ fun ζ hζ => by
      obtain ⟨t, ht, e⟩ := hfr ζ hζ hp
      exact NNReal.le_toNNReal_of_coe_le (ht.1.trans (le_csSup hcp.bddAbove ⟨⟨ζ.coe_nonneg.trans ht.1, ht.2⟩, e⟩))
    exact (NNReal.coe_le_coe.2 this).trans (Real.coe_toNNReal _ h0).le
  have hoff : ∀ z ∈ U, z ∉ tl g '' Icc (G : ℝ) τ := fun z hz hn => c.off z hz (image_mono (Icc_subset_Icc_left G.coe_nonneg) hn)
  have hUb : Bornology.IsBounded U := (InteractingSLE.isBounded_fwdHull hWc τ).subset c.dead
  rcases hGle.eq_or_lt with e | hlt
  · rw [e, Icc_self, image_singleton] at hfrG hoff
    exact no_region' isCompact_singleton (isConnected_compl_singleton_of_one_lt_rank (by simp) _).isPreconnected ⟨w, hw⟩ hUb hoff hfrG
  -- there is no zero after it
  have hno : ∀ t, G < t → t < τ → t ∉ Zg g := fun t h1 h2 h3 => by
    obtain ⟨m, hm⟩ := P105.rational_dense.exists_mem_open isOpen_Ioo (nonempty_Ioo.2 h1)
    obtain ⟨z1, z2, z3⟩ := hg.zt i (rationalTime m)
    have : zt i g (rationalTime m) ≤ G := hGd ▸ le_csSup hbd ⟨(z3 t h3 hm.2.le).trans_lt h2, z1, h m⟩
    exact absurd (hm.1.trans_le (z2.trans this)) (lt_irrefl _)
  obtain ⟨u, hu1, hu2⟩ := exists_between hlt
  obtain ⟨n, a, b, hn, ha, hb⟩ := hg.cover u (hno u hu1 hu2)
  obtain ⟨⟨-, l1, l2⟩, l3, l4⟩ := hg.loop n a b hn
  have haG : a = G := by
    rcases lt_trichotomy a G with h1 | h1 | h1
    · exact absurd hGz (l3 G ⟨h1, hu1.trans hb⟩)
    · exact h1
    · exact absurd l1 (hno a h1 (ha.trans hu2))
  have hbτ : τ < b := by
    rcases lt_trichotomy b τ with h1 | h1 | h1
    · exact absurd l2 (hno b (hu1.trans hb) h1)
    · exact absurd ⟨n, a, b, hn, h1.symm⟩ hnp
    · exact h1
  refine arc_no_region (show (G : ℝ) < τ by exact_mod_cast hlt) hη'.continuousOn (fun s hs t ht e => ?_) ⟨w, hw⟩ hUb hoff hfrG
  have hs0 := G.coe_nonneg.trans hs.1
  have ht0 := G.coe_nonneg.trans ht.1
  lift s to ℝ≥0 using hs0
  lift t to ℝ≥0 using ht0
  have e' : g.full s = g.full t := by simpa [tl] using e
  have ms : s ∈ Ico a b := ⟨by rw [haG]; exact_mod_cast hs.1, lt_of_le_of_lt (by exact_mod_cast hs.2) hbτ⟩
  have mt : t ∈ Ico a b := ⟨by rw [haG]; exact_mod_cast ht.1, lt_of_le_of_lt (by exact_mod_cast ht.2) hbτ⟩
  rcases lt_trichotomy s t with h1 | h1 | h1
  · exact absurd e' (l4 s ms t mt h1)
  · rw [h1]
  · exact absurd e'.symm (l4 t mt s ms h1)

end CriticalFK.P114
