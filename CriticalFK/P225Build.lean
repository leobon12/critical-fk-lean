import CriticalFK.P225True
import CriticalFK.P226Restart

/-!
# P225: the data after the cut

`tail_zero`: the cut at the start, for a code without an incoming marker. `cut_geo`: a cut at a positive time, for a code with an incoming
marker. `CutGeo.tail`: with the restarted stage this gives `Tail`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace CriticalFK.P225

open IGBlueprint IGBlueprint.Lib S11
open IGBlueprint.Lib.N42_1Fin (Reg)
open IGBlueprint.Lib.N59_1Fin (Param Clk map_param)
open IGBlueprint.Lib.N62_8Fin (later)
open IGBlueprint.Lib.N72_8Fin.Tsn (StS)
open IGBlueprint.Lib.N62_4 (openingWord)
open IGBlueprint.Lib.N27_4Fin (zipMap)
open QuantumZipper (Hbar)

abbrev adj : Word := Word.adjacent (-1) (-1)

variable {E : Set StS} {V U : Window} {f f₀ : SphereMap} {T : ProtectionCode} {p : DirectedPortion} {σ : ℝ} {Q : Set Sph} {O O' : Set ℂ}
  {x y : Sph} {X Y : Stage} {g : HField}

theorem adj_ord : adj.ordered := P226.ordinaryWord_legal.1

theorem word_none (h : T.incoming = none) : T.word = adj := by unfold ProtectionCode.word; rw [h]
theorem word_some (h : T.incoming ≠ none) : T.word = fw T.flankWidth := by
  unfold ProtectionCode.word
  rcases hi : T.incoming with _ | a
  · exact absurd hi h
  · rfl

/-- **The cut at the start.** -/
theorem tail_zero (hU : S10.IsJordanWindow U) (hcf : ChordChart f (onSphere U) x y) (hc₀ : StripChart f₀ (onSphere U) x y)
    (hX : Reg adj X) (hl : X.life = ⊤) (hE : (adj, (X, g)) ∈ E) (hp : p = X.path.map f₀) (hf : T.Fits V U f p σ) (hinc : T.incoming = none) :
    σ = 0 ∧ Tail E V U f T p σ f₀ (onSphere U) X adj g ∧ ∀ x ∈ adj.marks, x ≠ 0 → f₀ (realPt x) ∈ p.run '' Icc 0 σ := by
  have hσ : σ = 0 := by
    have h := hf.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    rw [hinc] at h; exact h
  subst hσ
  obtain ⟨hf₀, hi⟩ := hc₀
  obtain ⟨x0, x1, xh, xs, -⟩ := hX.path_facts (hl ▸ ENNReal.zero_lt_top) hl
  obtain ⟨ϖ, hϖ⟩ := map_param hf.2.2.1 le_rfl one_pos le_rfl (hf₀.1.2.mono xh) (hi.mono xh) xs (hp.symm.trans (N1_1.part_zero_one p).symm)
  have hroot : f₀ (pt 0) = p.run 0 := by
    have h := hϖ.run 0 ⟨le_rfl, zero_le_one⟩
    rw [hϖ.zero] at h
    rw [h]; show f₀ (pt 0) = f₀ (X.path.run 0); rw [show X.path.run 0 = pt 0 from x0]
  have hcl0 : pt 0 ∈ closure half := by simpa [realPt] using N9_8.realPt_mem_closure_half 0
  have hn0 : p.run 0 ∉ onSphere U := by
    rw [← hroot]; intro h
    exact real_not_half 0 (by simpa [realPt] using MoT.Items.Sup.half_of hf₀.1 hcl0 h)
  have hcl : p.run 0 ∈ closure (onSphere U) := by
    rw [← hroot, ← hf₀.1.1.2.2.1.image_eq]; exact hf₀.1.2.image_closure ⟨_, hcl0, rfl⟩
  refine ⟨rfl, ⟨side_zero hU hcf hf₀ (by rw [part_self, disjoint_singleton_left]; exact hn0), pole_notMem_onSphere U, hX, hl, adj_ord, hE, ⟨ϖ, hϖ⟩, hroot,
    jordan_locConn hU.1 hcl, by rw [word_none hinc], ?_⟩, fun x hx hx0 => absurd hx (zero_data hx0).1⟩
  intro W J C hJV a b hab hs h0 hne hm
  refine ⟨(a + b) / 2, ⟨by linarith, by linarith⟩, ?_⟩
  have h1 : (a + b) / 2 ∈ Ioo a b := ⟨by linarith, by linarith⟩
  have h2 : (a + b) / 2 ≠ 0 := fun h => h0 (h ▸ h1)
  obtain ⟨a1, a2⟩ := zero_data h2
  obtain ⟨b1, b2⟩ := zero_data (hne _ h1).2
  rw [word_none hinc]
  exact ⟨a1, b1, a2.trans b2.symm⟩

/-- Pieces of the ride in the time of the stage. -/
theorem clk_image {κ : ℝ → ℝ≥0} (k : Clk p f₀ X 0 1 κ) (hl : X.life = ⊤) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b < 1) :
    (fun r : ℝ => f₀ (pt (X.η r.toNNReal))) '' Icc (κ a) (κ b) = p.run '' Icc a b := by
  have hmono : ∀ s t : ℝ, 0 ≤ s → s < t → t < 1 → κ s < κ t := fun s t h1 h2 h3 =>
    k.mono s ⟨h1, (h2.trans h3).le⟩ t ⟨h1.trans h2.le, h3.le⟩ h2 h3
  ext q
  constructor
  · rintro ⟨r, hr, rfl⟩
    have hr0 : 0 ≤ r := (κ a).2.trans hr.1
    obtain ⟨t, ht, e⟩ := k.surj r.toNNReal (hl ▸ ENNReal.coe_lt_top)
    have e' : (κ t : ℝ) = r := by rw [e, Real.coe_toNNReal _ hr0]
    refine ⟨t, ⟨?_, ?_⟩, ?_⟩
    · by_contra h
      have := NNReal.coe_lt_coe.2 (hmono t a ht.1 (not_le.1 h) (hab.trans_lt hb)); linarith [hr.1]
    · by_contra h
      have := NNReal.coe_lt_coe.2 (hmono b t (ha.trans hab) (not_le.1 h) ht.2); linarith [hr.2]
    · show p.run t = f₀ (pt (X.η r.toNNReal)); rw [← e]; exact k.run t ⟨ht.1, ht.2.le⟩ ht.2
  · rintro ⟨t, ht, rfl⟩
    have ht0 := ha.trans ht.1
    have ht1 := ht.2.trans_lt hb
    refine ⟨κ t, ⟨?_, ?_⟩, ?_⟩
    · rcases ht.1.eq_or_lt with h | h
      · rw [h]
      · exact NNReal.coe_le_coe.2 (hmono a t ha h ht1).le
    · rcases ht.2.eq_or_lt with h | h
      · rw [h]
      · exact NNReal.coe_le_coe.2 (hmono t b ht0 h hb).le
    · show f₀ (pt (X.η (κ t : ℝ).toNNReal)) = p.run t
      rw [Real.toNNReal_coe]; exact (k.run t ⟨ht0, ht1.le⟩ ht1).symm

theorem fw_cum {l r : ℝ} (hl : l ≠ 0) (hr : r ≠ 0) : openingWord ⟨[(l, -1)], [(r, -1)]⟩ = Word.adjacent 0 0 := by
  unfold openingWord Word.cum Word.atSide
  congr 1 <;> simp [Side.select, hl, hr]

/-- What is used of a cut, without the restarted stage. -/
structure CutGeo (V U : Window) (f : SphereMap) (T : ProtectionCode) (p : DirectedPortion) (σ : ℝ) (ψ : SphereMap) (R : Region) (u : Word) : Prop where
  side : TrueSide U f ψ (p.part 0 σ).trace R
  poleR : pole ∉ R
  root : ψ (pt 0) = p.run σ
  loc : LocConn R (p.run σ)
  head : openingWord T.word = openingWord u
  dm : ∀ W J, Chg T.chart ψ (onSphere T.domain) R W J → (∀ x ∈ J, T.chart (realPt x) ∈ onSphere V) → Chg.DM T.chart ψ W J T.word u
  past : ∀ x ∈ u.marks, x ≠ 0 → ψ (realPt x) ∈ p.run '' Icc 0 σ

/-- **A cut at a positive time.** -/
theorem cut_geo (hU : S10.IsJordanWindow U) (hcf : ChordChart f (onSphere U) x y) (hc₀ : StripChart f₀ (onSphere U) x y)
    (hX : Reg adj X) (hl : X.life = ⊤) {κ : ℝ → ℝ≥0} (k : Clk p f₀ X 0 1 κ) (hleave : ∀ s t : ℝ≥0, s < t → ∃ u : ℝ≥0, s < u ∧ u < t ∧ X.η u ∈ H)
    (hf : T.Fits V U f p σ) (hinc : T.incoming ≠ none) (hσ0 : 0 < σ) (C : CutAt adj X (κ σ)) (H2 : Reg2 T.chart V Q O O') :
    CutGeo V U f T p σ (f₀ ∘ X.zipChart (κ σ)) (f₀ '' C.im) (X.reword adj (κ σ)) := by
  obtain ⟨hf₀, hi⟩ := hc₀
  have hσ1 := hf.2.1
  have hκ0 : κ 0 = 0 := k.zero
  have him := fun a (ha : 0 ≤ a) (hab : a ≤ σ) => clk_image k hl ha hab hσ1
  have hpast : (p.part 0 σ).trace = f₀ '' (X.segment (κ σ)).trace := by
    rw [trace_part p hσ0.le, ← him 0 le_rfl hσ0.le, hκ0]
    ext q
    constructor
    · rintro ⟨r, hr, rfl⟩
      exact ⟨_, C.mem_past.2 ⟨r.toNNReal, by rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hr.1]; exact hr.2, rfl⟩, rfl⟩
    · rintro ⟨q', hq', rfl⟩
      obtain ⟨t, ht, rfl⟩ := C.mem_past.1 hq'
      exact ⟨t, ⟨t.2, NNReal.coe_le_coe.2 ht⟩, by show f₀ (pt (X.η (t : ℝ).toNNReal)) = _; rw [Real.toNNReal_coe]⟩
  have hside : TrueSide U f (f₀ ∘ X.zipChart (κ σ)) (p.part 0 σ).trace (f₀ '' C.im) := by rw [hpast]; exact side_cut hU hcf hf₀ hi C
  have hsub : f₀ '' C.im ⊆ onSphere U := by
    rintro _ ⟨q, hq, rfl⟩; exact hf₀.1.1.2.2.1.mapsTo (C.im_sub hq).1
  have hpR : pole ∉ f₀ '' C.im := fun h => pole_notMem_onSphere U (hsub h)
  have hrun : p.run σ = f₀ (pt (X.η (κ σ))) := k.run σ ⟨hσ0.le, hσ1.le⟩ hσ1
  have hroot : (f₀ ∘ X.zipChart (κ σ)) (pt 0) = p.run σ := by
    show f₀ (X.zipChart (κ σ) (pt 0)) = _
    rw [C.zip_tip, hrun]
  have hTc : T.chart (pt 0) = p.run σ := hf.2.2.2.2.1.2.1.trans hf.2.2.2.1
  have hσV : p.run σ ∈ onSphere V := by rw [← hTc]; exact H2.inV 0 H2.zero' (by simp)
  have hloc := side_loc rfl hside hf hσV (dom_loc hf hinc (by obtain ⟨z, -, e⟩ := hσV; exact ⟨z, e.symm⟩))
  -- the marker on the flanks
  obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.1 hinc
  have hI := hf.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  rw [ha] at hI
  obtain ⟨-, ⟨u₀, hu0, huσ, hua⟩, hflank, hlast⟩ := hI
  have hAe : a.trace = p.run '' Icc u₀ σ := by rw [← hua, trace_part p huσ.le]
  have hcl : ∀ r : ℝ≥0, pt (X.η r) ∈ closure half := fun r => N4_1.trace_path_subset hX.gen (N42_1Fin.mem_path hX.gen _)
  have hηc : Continuous fun r : ℝ => pt (X.η r.toNNReal) := OnePoint.continuous_coe.comp (hX.cont.comp continuous_real_toNNReal)
  have hw := hf.2.2.2.2.2.2.1
  have hread : ∀ s : Side, (fun x : ℝ => T.chart (realPt (s.sign * x))) '' Icc 0 (T.flankWidth s) =
      (fun r : ℝ => f₀ (pt (X.η r.toNNReal))) '' Icc (κ u₀) (κ σ) := fun s => by
    rw [him u₀ hu0 huσ.le, ← hAe, ← hflank s, image_image]
    ext q
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨s.sign * x, ?_, rfl⟩
      cases s
      · show -1 * x ∈ Icc (-T.flankWidth .left) 0; constructor <;> linarith [hx.1, hx.2]
      · show 1 * x ∈ Icc 0 (T.flankWidth .right); rw [one_mul]; exact hx
    · rintro ⟨x, hx, rfl⟩
      refine ⟨s.sign * x, ?_, by simp only [sign_mul]⟩
      cases s
      · have hx' : x ∈ Icc (-T.flankWidth .left) 0 := hx
        show -1 * x ∈ Icc 0 (T.flankWidth .left); constructor <;> linarith [hx'.1, hx'.2]
      · show 1 * x ∈ Icc 0 (T.flankWidth .right); rw [one_mul]; exact hx
  have hA := hf.2.2.2.2.1.1
  have hF : Flanks T.chart (onSphere T.domain) (fun r : ℝ => f₀ (pt (X.η r.toNNReal))) (κ u₀) (κ σ) T.flankWidth := by
    refine ⟨hA, pole_notMem_onSphere _, NNReal.coe_lt_coe.2 (k.mono u₀ ⟨hu0, (huσ.trans hσ1).le⟩ σ ⟨hσ0.le, hσ1.le⟩ huσ hσ1), ?_, ?_, ?_, ?_, ?_, hw, hread⟩
    · exact hf₀.1.2.comp hηc.continuousOn fun r _ => hcl _
    · intro r hr r' hr' h
      have h1 := OnePoint.coe_injective (hi (hcl _) (hcl _) h)
      have h2 := C.eta_inj (a := r.toNNReal) (b := r'.toNNReal) (Real.toNNReal_le_iff_le_coe.2 hr.2) (Real.toNNReal_le_iff_le_coe.2 hr'.2) h1
      rw [← Real.coe_toNNReal r ((κ u₀).2.trans hr.1), h2, Real.coe_toNNReal r' ((κ u₀).2.trans hr'.1)]
    · intro r hr h
      obtain ⟨x', -, h1⟩ := (hread .left).symm.subset ⟨r, hr, rfl⟩
      have h2 : T.chart (realPt (Side.left.sign * x')) = f₀ (pt (X.η r.toNNReal)) := h1
      have h : f₀ (pt (X.η r.toNNReal)) ∈ onSphere T.domain := h
      rw [← h2] at h
      exact real_not_half _ (MoT.Items.Sup.half_of hA (N9_8.realPt_mem_closure_half _) h)
    · intro r hr h
      have h1 : f₀ (pt (X.η r.toNNReal)) ∈ closure (onSphere U) := by
        rw [← hf₀.1.1.2.2.1.image_eq]; exact hf₀.1.2.image_closure ⟨_, hcl _, rfl⟩
      obtain ⟨M, hM⟩ := hU.2.subset_closedBall (0 : ℂ)
      have h2 := closure_minimal (image_mono hM) ((isCompact_closedBall (0 : ℂ) M).image OnePoint.continuous_coe).isClosed h1
      obtain ⟨z, -, h3⟩ := h2
      exact OnePoint.coe_ne_infty z (h3.trans h)
    · show T.chart (pt 0) = f₀ (pt (X.η (κ σ : ℝ).toNNReal)); rw [Real.toNNReal_coe, hTc, hrun]
  have hdm : ∀ W J, Chg T.chart (f₀ ∘ X.zipChart (κ σ)) (onSphere T.domain) (f₀ '' C.im) W J → (∀ x ∈ J, T.chart (realPt x) ∈ onSphere V) →
      Chg.DM T.chart (f₀ ∘ X.zipChart (κ σ)) W J T.word (X.reword adj (κ σ)) := by
    intro W J D hJV a₁ b₁ hab hs h0 hne hm
    have hcont : ContinuousOn (fun t : ℝ => (mv T.chart (f₀ ∘ X.zipChart (κ σ)) W t).re) (Ioo a₁ b₁) := fun t ht =>
      (D.re_cont (hs ht) (hne t ht).1).continuousWithinAt
    have side_of : ∀ G : ℝ → ℝ, ContinuousOn G (Ioo a₁ b₁) → (∀ t ∈ Ioo a₁ b₁, G t ≠ 0) → ∃ e : Side, ∀ t ∈ Ioo a₁ b₁, G t ∈ e.ray := by
      intro G hG hG0
      have hmid : (a₁ + b₁) / 2 ∈ Ioo a₁ b₁ := ⟨by linarith, by linarith⟩
      obtain ⟨e, he⟩ := N42_1Fin.exists_side (hG0 _ hmid)
      refine ⟨e, fun t ht => ?_⟩
      by_contra hn
      have h1 : e.sign * G t ≤ 0 := not_lt.1 hn
      have h2 : (0 : ℝ) < e.sign * G ((a₁ + b₁) / 2) := he
      obtain ⟨r, hr, h3⟩ := (isPreconnected_Ioo.intermediate_value ht hmid (continuousOn_const.mul hG)) ⟨h1, h2.le⟩
      refine hG0 r hr ?_
      have h4 : e.sign * G r = 0 := h3
      rw [← sign_mul e (G r), h4, mul_zero]
    obtain ⟨s, hsd⟩ := side_of (fun t => t) continuousOn_id fun t ht h => h0 (h ▸ ht)
    obtain ⟨e, he⟩ := side_of _ hcont fun t ht => (hne t ht).2
    rw [word_some hinc]
    refine data_match (O := onSphere V) C (fun a b hab _ => ?_) hi (hf₀.1.1.2.2.1.image_eq ▸ onSphere_open U) (NNReal.coe_nonneg (κ u₀)) hF (fun r hr hrV => ?_) hab hm hsd he
      fun t ht => ?_
    · obtain ⟨v, h1, h2, h3⟩ := hleave a b hab; exact ⟨v, ⟨h1, h2⟩, h3⟩
    · obtain ⟨t, ht, rfl⟩ := k.surj r (hl ▸ ENNReal.coe_lt_top)
      have htσ : t ≤ σ := by
        by_contra h
        exact absurd hr (not_le.2 (k.mono σ ⟨hσ0.le, hσ1.le⟩ t ⟨ht.1, ht.2.le⟩ (not_le.1 h) ht.2))
      have h1 : p.run t = f₀ (pt (X.η (κ t))) := k.run t ⟨ht.1, ht.2.le⟩ ht.2
      rw [him u₀ hu0 huσ.le, ← hAe, ← h1]
      exact hlast t ⟨ht.1, htσ⟩ (h1 ▸ hrV)
    · have h1 := (D.lim (hs ht)).2.2
      have h2 := (D.mv_real (hs ht) (hne t ht).1).1
      refine ⟨?_, hJV t (hs ht)⟩
      show f₀ (X.zipChart (κ σ) (realPt _)) = _
      rw [h2]; exact h1
  -- the marks after the cut are not at the root
  have hD := chg_of hside hpR hf H2
  have h0J := Jr_zero H2.opn' H2.zero'
  have hz := hD.mv_zero h0J (by rw [hroot]; exact hloc) (hroot.trans hTc.symm)
  have hz0 : (mv T.chart (f₀ ∘ X.zipChart (κ σ)) (Wr O') ((0 : ℝ) : ℂ)).re = 0 := by
    unfold mv; rw [hz]; show (0 : ℂ).re = 0; simp
  obtain ⟨l, r, hlr⟩ : ∃ l r : ℝ, X.reword adj (κ σ) = ⟨[(l, -1)], [(r, -1)]⟩ := ⟨_, _, by
    unfold Stage.reword; simp [adj, Word.adjacent, Word.ρL, Word.ρR]; exact ⟨rfl, rfl⟩⟩
  have hhead : l ≠ 0 ∧ r ≠ 0 := by
    obtain ⟨r₀, hr₀, -, n2, n3, n4, -⟩ := hD.near h0J (by rw [hz]; exact OnePoint.coe_ne_infty _)
    have h00 : (0 : ℝ) ∈ Ioo (0 - r₀) (0 + r₀) := ⟨by linarith, by linarith⟩
    have key : ∀ e : Side, ∀ m : ℝ, (X.reword adj (κ σ)).atSide e = [(m, -1)] → m ≠ 0 := by
      intro e m hm h0
      have hδ := lt_min hr₀ (hw e)
      set δ := min r₀ (T.flankWidth e) with hδd
      have hδ1 : δ ≤ r₀ := min_le_left _ _
      have hδ2 : δ ≤ T.flankWidth e := min_le_right _ _
      -- an interval on the side
      obtain ⟨a₁, b₁, hab, hI1, hI2⟩ : ∃ a₁ b₁ : ℝ, a₁ < b₁ ∧ Ioo a₁ b₁ ⊆ Ioo (0 - r₀) (0 + r₀) ∧
          ∀ t ∈ Ioo a₁ b₁, 0 < e.sign * t ∧ e.sign * t < T.flankWidth e := by
        cases e
        · refine ⟨-δ, 0, by linarith, fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩, fun t ht => ?_⟩
          simp only [Side.sign]; constructor <;> linarith [ht.1, ht.2]
        · refine ⟨0, δ, hδ, fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩, fun t ht => ?_⟩
          simp only [Side.sign]; constructor <;> linarith [ht.1, ht.2]
      have hsg : ∀ t ∈ Ioo a₁ b₁, 0 < e.sign * (mv T.chart (f₀ ∘ X.zipChart (κ σ)) (Wr O') (t : ℂ)).re := fun t ht => by
        have h1 := (hI2 t ht).1
        cases e
        · have h2 := n4 (hI1 ht) h00 (by simp only [Side.sign] at h1; linarith)
          simp only [hz0] at h2; simp only [Side.sign]; linarith
        · have h2 := n4 h00 (hI1 ht) (by simp only [Side.sign] at h1; linarith)
          simp only [hz0] at h2; simp only [Side.sign]; linarith
      obtain ⟨t, ht, q1, q2, q3⟩ := hdm _ _ hD (fun x hx => H2.inV x hx.1 (by simp)) a₁ b₁ hab (hI1.trans n2)
        (fun h => by have := (hI2 0 h).1; simp at this) (fun t ht => ⟨n3 t (hI1 ht), fun h => by
          have := hsg t ht; rw [h, mul_zero] at this; exact lt_irrefl _ this⟩) (n4.mono hI1)
      have h1 := (fw_data hw e (hI2 t ht).1 (hI2 t ht).2.ne).2
      rw [sign_mul, ite_eq_left (hI2 t ht).2, ← word_some hinc, q3] at h1
      set v := (mv T.chart (f₀ ∘ X.zipChart (κ σ)) (Wr O') (t : ℂ)).re with hv
      rw [N7_3Fin.heights_side e _ (hsg t ht) (by
        rw [hm]; intro m' hm' h2
        rw [List.mem_singleton.1 hm'] at h2
        have := hsg t ht
        rw [← h2, h0, mul_zero] at this; exact lt_irrefl _ this), hm] at h1
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h0, mul_zero, (hsg t ht).le, ite_true] at h1
      have h2 : lam 4 ≠ 0 := (InteractingSLE.Sec4.sleLambda_pos (by norm_num : (0 : ℝ) < 4)).ne'
      have h3 : e.sign ≠ 0 := by cases e <;> simp [Side.sign]
      exact mul_ne_zero h3 h2 (by linarith)
    exact ⟨key .left l (by rw [hlr]; rfl), key .right r (by rw [hlr]; rfl)⟩
  refine ⟨hside, hpR, hroot, hloc, ?_, hdm, fun x hx hx0 => ?_⟩
  · rw [word_some hinc, hlr, fw_cum hhead.1 hhead.2]
    exact fw_cum (neg_ne_zero.2 (hw .left).ne') (hw .right).ne'
  · have hv0 : ∀ m ∈ adj.marks, m = 0 := fun m hm => by_contra fun h => (zero_data h).1 hm
    have h1 := P226.marks_past hX C.pos C.lt.le adj_ord hv0 hx hx0
    rw [← trace_part p hσ0.le, hpast]
    refine ⟨X.zipChart (κ σ) (realPt x), ?_, rfl⟩
    show X.zipChart (κ σ) (pt x) ∈ _
    rw [← C.pt_zip' (N59_1Fin.real_mem x)]
    obtain ⟨t, ht, e⟩ := h1
    exact C.mem_past.2 ⟨t, ht.2, congrArg pt e.symm⟩

/-- The data after the cut. -/
theorem CutGeo.tail (hc₀ : StripChart f₀ (onSphere U) x y) (hX : Reg adj X) (hl : X.life = ⊤) {κ : ℝ → ℝ≥0} (k : Clk p f₀ X 0 1 κ)
    (hsimple : p.Simple) (hσ : σ ∈ Ico (0 : ℝ) 1) {W : Region}
    (D : CutGeo V U f T p σ (f₀ ∘ X.zipChart (κ σ)) W (X.reword adj (κ σ))) {B : Set N62_8Fin.Sample} {g₀ : HField} (R : P226.Re 4 B adj X g₀ (κ σ))
    (hu : (X.reword adj (κ σ)).ordered) (hY : Reg (X.reword adj (κ σ)) Y) (hYl : Y.life = ⊤) (hYp : Y.path = (later X adj (κ σ)).path)
    (hE : (X.reword adj (κ σ), (Y, g)) ∈ E) :
    Tail E V U f T p σ (f₀ ∘ X.zipChart (κ σ)) W Y (X.reword adj (κ σ)) g := by
  refine ⟨D.side, D.poleR, hY, hYl, hu, hE, ?_, D.root, D.loc, D.head, D.dm⟩
  obtain ⟨ξ, hξ, -⟩ := P226.restart_clock k hsimple hX hl hc₀.1.1.2 hc₀.2 R hσ rfl
  exact ⟨ξ, by rw [hYp]; exact hξ⟩

end CriticalFK.P225
