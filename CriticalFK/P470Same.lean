import CriticalFK.P470Neg

/-! P470, part 11: **a link keeps the side of every cut** (`link_side`). -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory MoT
open IGBlueprint
open scoped ENNReal NNReal
namespace CriticalFK.P470
open S05 S44
open P112 (Cht Marks)
open P100 (Fine2 Cuts)
open P106 (Gen drv dom)
open P114 (Ma)
open P105 (CutOff)
open InteractingSLE (IsLoewnerTrace)
open SupercriticalConformalCovariance (IsConformalBijection)
open QuantumZipper (fwdHull fwdMap fwdMapInv)

local notation "ℍₒ" => QuantumZipper.H

theorem inv_im {z : ℂ} (hz : 0 < z.im) : (z⁻¹).im < 0 := by
  rw [Complex.inv_im]
  have : 0 < Complex.normSq z := Complex.normSq_pos.2 fun h => by rw [h] at hz; exact lt_irrefl _ hz
  rw [neg_div]; exact neg_neg_of_pos (div_pos hz this)

/-- Two explorations whose views differ by automorphisms which fix the tip see a cut region on the same side. -/
theorem sign_transfer {W W' : ℝ → ℝ} {η η' : ℝ → ℂ} {s s' : ℝ} {U U' : Set ℂ} (hη : IsLoewnerTrace W η) (hW : Continuous W) (hW0 : W 0 = 0)
    (hη' : IsLoewnerTrace W' η') (hW' : Continuous W') (hW0' : W' 0 = 0) (hs : 0 < s) (hs' : 0 < s') (c : CutOff W η s U)
    (c' : CutOff W' η' s' U') {q q' w w' : ℂ} (hq : q ∈ U) (hq' : q' ∈ U') (hw : w ∈ ℍₒ \ fwdHull W s) (hw' : w' ∈ ℍₒ \ fwdHull W' s')
    {u u' : ℕ → ℝ} (hu : Tendsto u atTop (𝓝[<] s)) (hu' : Tendsto u' atTop (𝓝[<] s'))
    (hk : ∀ᶠ k in atTop, ∃ α κ : ℝ, (fwdMap W (u k) q)⁻¹ = α * (fwdMap W' (u' k) q')⁻¹ + κ ∧
      (fwdMap W (u k) w)⁻¹ = α * (fwdMap W' (u' k) w')⁻¹ + κ) :
    (∀ᶠ v in 𝓝[<] s, (fwdMap W v q).re < 0) ↔ ∀ᶠ v in 𝓝[<] s', (fwdMap W' v q').re < 0 := by
  have him : ∀ {W : ℝ → ℝ} {s : ℝ} {w : ℂ}, Continuous W → 0 < s → w ∈ ℍₒ \ fwdHull W s → 0 < (fwdMap W s w).im := fun hW hs hw =>
    QuantumZipper.FwdHolo.mapsTo_fwdMap hW hs.le hw
  have hlim : ∀ {W : ℝ → ℝ} {s : ℝ} {w : ℂ} {u : ℕ → ℝ}, Continuous W → 0 < s → w ∈ ℍₒ \ fwdHull W s → Tendsto u atTop (𝓝[<] s) →
      Tendsto (fun k => (fwdMap W (u k) w)⁻¹) atTop (𝓝 (fwdMap W s w)⁻¹) := fun {W s w u} hW hs hw hu => by
    refine Tendsto.inv₀ ?_ (fun h => by have := him hW hs hw; rw [h] at this; exact lt_irrefl _ this)
    have h1 := (fwd_cont hW hw.1 hs.le hw.2 s ⟨hs.le, le_rfl⟩).tendsto
    refine h1.comp (tendsto_nhdsWithin_iff.2 ⟨hu.mono_right nhdsWithin_le_nhds, ?_⟩)
    filter_upwards [hu.eventually (Ioo_mem_nhdsLT hs)] with k hk using ⟨hk.1.le, hk.2.le⟩
  have hA := hlim hW hs hw hu
  have hA' := hlim hW' hs' hw' hu'
  have iA := inv_im (him hW hs hw)
  have iA' := inv_im (him hW' hs' hw')
  set A := (fwdMap W s w)⁻¹
  set A' := (fwdMap W' s' w')⁻¹
  set a : ℕ → ℝ := fun k => ((fwdMap W (u k) w)⁻¹).im / ((fwdMap W' (u' k) w')⁻¹).im with ha
  set b : ℕ → ℝ := fun k => ((fwdMap W (u k) w)⁻¹).re - a k * ((fwdMap W' (u' k) w')⁻¹).re with hb
  have ta : Tendsto a atTop (𝓝 (A.im / A'.im)) :=
    ((Complex.continuous_im.tendsto _).comp hA).div ((Complex.continuous_im.tendsto _).comp hA') iA'.ne
  have tb : Tendsto b atTop (𝓝 (A.re - A.im / A'.im * A'.re)) :=
    ((Complex.continuous_re.tendsto _).comp hA).sub (ta.mul ((Complex.continuous_re.tendsto _).comp hA'))
  have hpos : 0 < A.im / A'.im := div_pos_of_neg_of_neg iA iA'
  have hne : ∀ᶠ k in atTop, ((fwdMap W' (u' k) w')⁻¹).im < 0 :=
    ((Complex.continuous_im.tendsto _).comp hA').eventually (gt_mem_nhds iA')
  have key : ∀ᶠ k in atTop, ((fwdMap W (u k) q)⁻¹).re = a k * ((fwdMap W' (u' k) q')⁻¹).re + b k := by
    filter_upwards [hk, hne] with k ⟨α, κ, h1, h2⟩ h3
    have e1 := congrArg Complex.im h2
    have e2 := congrArg Complex.re h2
    have e3 := congrArg Complex.re h1
    simp only [Complex.add_im, Complex.add_re, Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.ofReal_im, Complex.ofReal_re, add_zero] at e1 e2 e3
    have ea : a k = α := by simp only [ha]; rw [e1, mul_div_assoc, div_self h3.ne, mul_one]
    simp only [hb]
    rw [ea, e3, e2]; ring
  have L := late_inv hη hW hW0 hs c hq
  have L' := late_inv hη' hW' hW0' hs' c' hq'
  have hbot : (𝓝[<] s).NeBot := inferInstance
  have hbot' : (𝓝[<] s').NeBot := inferInstance
  constructor
  · intro h
    rcases L' with ⟨k1, -⟩ | ⟨-, k2⟩
    · exact k1
    · have t1 : Tendsto (fun k => ((fwdMap W (u k) q)⁻¹).re) atTop atTop :=
        ((ta.pos_mul_atTop hpos (k2.comp hu')).atTop_add tb).congr' (key.mono fun k e => e.symm)
      rcases L with ⟨-, k3⟩ | ⟨k3, -⟩
      · obtain ⟨k, h1, h2⟩ := ((t1.eventually_gt_atTop 0).and ((k3.comp hu).eventually_lt_atBot 0)).exists
        exact absurd h1 (not_lt.2 (le_of_lt h2))
      · obtain ⟨v, h1, h2⟩ := (h.and k3).exists
        exact absurd h1 (not_lt.2 h2.le)
  · intro h
    rcases L with ⟨k1, -⟩ | ⟨-, k2⟩
    · exact k1
    · rcases L' with ⟨-, k3⟩ | ⟨k3, -⟩
      · have t1 : Tendsto (fun k => ((fwdMap W (u k) q)⁻¹).re) atTop atBot :=
          ((ta.pos_mul_atBot hpos (k3.comp hu')).atBot_add tb).congr' (key.mono fun k e => e.symm)
        obtain ⟨k, h1, h2⟩ := ((t1.eventually_lt_atBot 0).and ((k2.comp hu).eventually_gt_atTop 0)).exists
        exact absurd h1 (not_lt.2 (le_of_lt h2))
      · obtain ⟨v, h1, h2⟩ := (h.and k3).exists
        exact absurd h1 (not_lt.2 h2.le)

section Link
variable {f : ℂ → ℂ} {φ : ℝ≥0 → ℝ≥0} {d d' : MarkedD} {g g' : Geometry} {x₀ : ℝ≥0} {X X' : ℝ≥0∞}

/-- The two half-plane views at corresponding times. -/
theorem link_view (P : Par f φ d d' g g' x₀ X X') {u : ℝ≥0} (hu : x₀ ≤ u) (hu' : (u : ℝ≥0∞) < X) : ∃ α κ : ℝ,
    ∀ w ∈ dom g u, ∀ w' ∈ dom g' (φ u), Ma d w = f (Ma d' w') →
      (fwdMap (drv g) u w)⁻¹ = α * (fwdMap (drv g') (φ u) w')⁻¹ + κ := by
  have hd := P.marks
  have hd' := P.marks'
  have hg := P.fin.gen
  have hg' := P.fin'.gen
  have hin : ∀ {g : Geometry} {t : ℝ≥0}, dom g t ⊆ ℍₒ := fun h => h.1
  have hdo : IsOpen (dom g u) := by
    obtain ⟨z, -, e⟩ := P106.dom_comp hg u
    rw [← e]
    exact (QuantumZipper.isOpen_H.sdiff (isCompact_Icc.image hg.tame.1).isClosed).connectedComponentIn
  have mdiff : ∀ {d : MarkedD} {g : Geometry} {t : ℝ≥0}, Marks d → DifferentiableOn ℂ (Ma d) (dom g t) := fun hd z hz =>
    (P114.ma_diff hd (le_of_lt (hin hz))).differentiableWithinAt
  have mbij : ∀ {d : MarkedD} {g : Geometry} (t : ℝ≥0), Marks d → Gen g → BijOn (Ma d) (dom g t) (targetComponent d g t) :=
    fun t hd hg => ⟨fun z hz => by rw [P114.target_ma hd hg]; exact mem_image_of_mem _ hz, (P114.ma_bij hd).injOn.mono hin,
      by rw [P114.target_ma hd hg]; exact surjOn_image _ _⟩
  have hTo : IsOpen (targetComponent d g u) := by
    rw [P114.target_ma hd hg]
    exact IGBlueprint.Lib.N11_4Tfr.isOpen_image hdo (mdiff hd).continuousOn ((P114.ma_bij hd).injOn.mono hin)
  have c1 : IsConformalBijection (fwdMapInv (drv g') (φ u)) ℍₒ (dom g' (φ u)) :=
    InteractingSLE.isConformalBijection_fwdMapInv hg'.drv_cont hg'.drv_zero (φ u).coe_nonneg
  have c2 : IsConformalBijection (Ma d') (dom g' (φ u)) (targetComponent d' g' (φ u)) := ⟨mdiff hd', mbij _ hd' hg'⟩
  have c3 : IsConformalBijection f (targetComponent d' g' (φ u)) (targetComponent d g u) :=
    ⟨P.cht.diff.mono (P.sub' _), fun z hz => by rw [P.dom u hu hu']; exact mem_image_of_mem _ hz,
      P.cht.bij.injOn.mono (P.sub' _), by rw [P.dom u hu hu']; exact surjOn_image _ _⟩
  have c4 : IsConformalBijection (Function.invFunOn (Ma d) (dom g u)) (targetComponent d g u) (dom g u) :=
    SupercriticalConformalCovariance.Reversal.inverse_conformal (U := ⟨_, hdo⟩) (V := ⟨_, hTo⟩) ⟨mdiff hd, mbij u hd hg⟩
  have c5 : IsConformalBijection (fwdMap (drv g) u) (dom g u) ℍₒ :=
    InteractingSLE.Aux10.isConformalBijection_fwdMap hg.drv_cont hg.drv_zero u.coe_nonneg
  have cM := InteractingSLE.isConformalBijection_comp c5 (InteractingSLE.isConformalBijection_comp c4
    (InteractingSLE.isConformalBijection_comp c3 (InteractingSLE.isConformalBijection_comp c2 c1)))
  set M := fwdMap (drv g) u ∘ Function.invFunOn (Ma d) (dom g u) ∘ f ∘ Ma d' ∘ fwdMapInv (drv g') (φ u) with hM
  have hval : ∀ w ∈ dom g u, ∀ w' ∈ dom g' (φ u), Ma d w = f (Ma d' w') → M (fwdMap (drv g') (φ u) w') = fwdMap (drv g) u w := by
    intro w hw w' hw' e
    simp only [hM, Function.comp]
    rw [QuantumZipper.RS.fwdMapInv_fwdMap hg'.drv_cont hg'.drv_zero (φ u).coe_nonneg hw', ← e, (mbij u hd hg).injOn.leftInvOn_invFunOn hw]
  obtain ⟨α, κ, -, h⟩ := inv_form cM fun ε hε => by
    obtain ⟨δ, hδ, k1⟩ := P229.small_after hg u hε
    obtain ⟨δ', hδ', k2⟩ := P229.small_after hg' (φ u) hε
    -- a time soon after, in both views
    obtain ⟨t', h1, h2⟩ := exists_between (lt_min (P.maps u hu hu') (ENNReal.coe_lt_coe.2 (lt_add_of_pos_right (φ u) hδ')))
    lift t' to ℝ≥0 using (h2.trans_le (min_le_left _ _)).ne_top
    obtain ⟨t, a1, a2, rfl⟩ := P.onto t' (h2.trans_le (min_le_left _ _))
    have b1 := (P.lt_iff hu hu' a1 a2).1 (ENNReal.coe_lt_coe.1 h1)
    obtain ⟨r, r1, r2⟩ := exists_between (lt_min b1 (lt_add_of_pos_right u hδ))
    have r3 := r2.trans_le (min_le_left _ _)
    have r4 := hu.trans r1.le
    have r5 := (ENNReal.coe_lt_coe.2 r3).trans a2
    have r6 := P.mono u r hu r1 r5
    obtain ⟨w', hw1, hw2⟩ := exists_of_ssubset (QuantumZipper.RS.fwdHull_ssubset hg'.drv_cont hg'.drv_zero (φ u).coe_nonneg (NNReal.coe_lt_coe.2 r6))
    have hw' : w' ∈ dom g' (φ u) := ⟨hw1.1, hw2⟩
    have hn' : w' ∉ dom g' (φ r) := fun h => h.2 hw1
    obtain ⟨w, hw, e⟩ : f (Ma d' w') ∈ Ma d '' dom g u := by
      rw [← P114.target_ma hd hg, P.dom u hu hu', P114.target_ma hd' hg']
      exact mem_image_of_mem _ (mem_image_of_mem _ hw')
    have hn : w ∉ dom g r := fun h => hn' (by
      have k := mem_image_of_mem (Ma d) h
      rw [e, ← P114.target_ma hd hg, P.mem_iff ((P114.ma_bij hd').mapsTo hw'.1) r4 r5, P114.mem_dom_iff hd' hg' _ hw'.1] at k
      exact ⟨hw'.1, k⟩)
    refine ⟨fwdMap (drv g') (φ u) w', QuantumZipper.FwdHolo.mapsTo_fwdMap hg'.drv_cont (φ u).coe_nonneg hw', ?_, ?_⟩
    · refine k2 (φ r) r6.le ?_ _ (QuantumZipper.FwdHolo.mapsTo_fwdMap hg'.drv_cont (φ u).coe_nonneg hw') ?_
      · exact (P.mono r t r4 r3 a2).trans (ENNReal.coe_lt_coe.1 (h2.trans_le (min_le_right _ _)))
      · rwa [QuantumZipper.RS.fwdMapInv_fwdMap hg'.drv_cont hg'.drv_zero (φ u).coe_nonneg hw']
    · rw [hval w hw w' hw' e]
      refine k1 r r1.le (r2.trans_le (min_le_right _ _)) _ (QuantumZipper.FwdHolo.mapsTo_fwdMap hg.drv_cont u.coe_nonneg hw) ?_
      rwa [QuantumZipper.RS.fwdMapInv_fwdMap hg.drv_cont hg.drv_zero u.coe_nonneg hw]
  refine ⟨α, κ, fun w hw w' hw' e => ?_⟩
  rw [← hval w hw w' hw' e]
  exact h _ (QuantumZipper.FwdHolo.mapsTo_fwdMap hg'.drv_cont (φ u).coe_nonneg hw')

/-- **Sides of cuts which are not ends of tours.** -/
theorem link_neg (P : Par f φ d d' g g' x₀ X X') {z : ℂ} (c : Cuts d g (f z)) (c' : Cuts d' g' z) {T : ℝ≥0} (hT : x₀ < T)
    (hT' : (T : ℝ≥0∞) < X) (e : birthTime d g (f z) = T) (e' : birthTime d' g' z = (φ T : ℝ≥0))
    (h : ¬ ∃ n a, g.excursion n = some (a, T)) (h' : ¬ ∃ n a, g'.excursion n = some (a, φ T)) :
    birthSide d g (f z) = birthSide d' g' z := by
  have hd := P.marks
  have hd' := P.marks'
  have hg := P.fin.gen
  have hg' := P.fin'.gen
  have k : P114.Off d g (f z) := ⟨c.2.2.1, by rw [e, ENNReal.toNNReal_coe]; have := c.2.2.2; rwa [e] at this⟩
  have k' : P114.Off d' g' z := ⟨c'.2.2.1, by rw [e', ENNReal.toNNReal_coe]; have := c'.2.2.2; rwa [e'] at this⟩
  have cO := P114.Off.cutOff hd hg k
  have cO' := P114.Off.cutOff hd' hg' k'
  obtain ⟨q, hq, eq, pq⟩ := P114.Off.probe hd k
  obtain ⟨q', hq', eq', pq'⟩ := P114.Off.probe hd' k'
  have h1 := P100.side_free (d := d) (g := g) (q := f z) (by rwa [e, ENNReal.toNNReal_coe])
  have h1' := P100.side_free (d := d') (g := g') (q := z) (by rwa [e', ENNReal.toNNReal_coe])
  rw [e, ENNReal.toNNReal_coe] at h1 cO
  rw [e', ENNReal.toNNReal_coe] at h1' cO'
  rw [pq] at h1
  rw [pq'] at h1'
  have hpos : (0 : ℝ) < φ T := by
    have := P.mono x₀ T le_rfl hT hT'
    rw [P.zero] at this; exact this
  have hT0 : (0 : ℝ) < T := (zero_le : 0 ≤ x₀).trans_lt hT
  -- a point which is still in the domain at the time of the cut
  obtain ⟨w', hw', -⟩ := P106.dom_comp hg' (φ T)
  obtain ⟨w, hw, ew⟩ : f (Ma d' w') ∈ Ma d '' dom g T := by
    rw [← P114.target_ma hd hg, P.dom T hT.le hT', P114.target_ma hd' hg']
    exact mem_image_of_mem _ (mem_image_of_mem _ hw')
  obtain ⟨u, u1, u2, u3⟩ := exists_seq_strictMono_tendsto' hT
  have hc : ContinuousOn φ (Icc x₀ T) := (P.cont le_rfl hT.le hT').1
  have hu : Tendsto (fun k => (u k : ℝ)) atTop (𝓝[<] (T : ℝ)) :=
    tendsto_nhdsWithin_iff.2 ⟨(NNReal.tendsto_coe.2 u3), Eventually.of_forall fun k => NNReal.coe_lt_coe.2 (u2 k).2⟩
  have hu' : Tendsto (fun k => (φ (u k) : ℝ)) atTop (𝓝[<] (φ T : ℝ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨NNReal.tendsto_coe.2 ?_, Eventually.of_forall fun k => NNReal.coe_lt_coe.2 (P.mono _ _ (u2 k).1.le (u2 k).2 hT')⟩
    exact (hc T ⟨hT.le, le_rfl⟩).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨u3, Eventually.of_forall fun k => ⟨(u2 k).1.le, (u2 k).2.le⟩⟩)
  have key := sign_transfer (P114.tl_trace hg) hg.drv_cont hg.drv_zero (P114.tl_trace hg') hg'.drv_cont hg'.drv_zero hT0 hpos cO cO'
    hq hq' hw hw' hu hu' (Eventually.of_forall fun k => by
      have hX := (ENNReal.coe_lt_coe.2 (u2 k).2).trans hT'
      have hφ := P.mono _ _ (u2 k).1.le (u2 k).2 hT'
      obtain ⟨α, κ, h⟩ := link_view P (u2 k).1.le hX
      refine ⟨α, κ, h q ⟨hq.1, disjoint_left.1 (cO.alive _ (u k).2 (NNReal.coe_lt_coe.2 (u2 k).2)) hq⟩ q'
        ⟨hq'.1, disjoint_left.1 (cO'.alive _ (φ (u k)).2 (NNReal.coe_lt_coe.2 hφ)) hq'⟩ (by rw [eq, eq']), ?_⟩
      exact h w ⟨hw.1, fun hn => hw.2 (QuantumZipper.fwdHull_mono.1 (NNReal.coe_le_coe.2 (u2 k).2.le) hn)⟩ w'
        ⟨hw'.1, fun hn => hw'.2 (QuantumZipper.fwdHull_mono.1 (NNReal.coe_le_coe.2 hφ.le) hn)⟩ ew)
  rw [Bool.eq_iff_iff, h1, h1']
  exact key

/-- **A link keeps the side of every cut.** -/
theorem link_side (P : Par f φ d d' g g' x₀ X X') {h h' : HField} (H : IsTour h g) (L : Lps h) (H' : IsTour h' g') (L' : Lps h')
    (h0 : ¬ InTour g x₀) {z : ℂ} (c : Cuts d g (f z)) (c' : Cuts d' g' z) {T : ℝ≥0} (hT : x₀ < T)
    (hT' : (T : ℝ≥0∞) < X) (e : birthTime d g (f z) = T) (e' : birthTime d' g' z = (φ T : ℝ≥0)) :
    birthSide d g (f z) = birthSide d' g' z := by
  have E := ends_tour H
  have E' := ends_tour H'
  by_cases hp : ∃ n a, g.excursion n = some (a, T)
  · obtain ⟨j, a, hj⟩ := hp
    have ha : x₀ ≤ a := by
      by_contra hn
      exact h0 ⟨j, a, T, hj, not_le.1 hn, hT⟩
    obtain ⟨j', hj'⟩ := P.exc_fwd E E' hj ha hT'
    obtain ⟨n, hn, R⟩ := H.tours j a T hj
    obtain ⟨n', hn', R'⟩ := H'.tours j' _ _ hj'
    have ht := tour_turn P L L' ha hT' hn R hn' R'
    have s1 := P100.side_exc (d := d) (q := f z) P.fin (a := a) (n := j) (by rwa [e, ENNReal.toNNReal_coe])
    have s2 := P100.side_exc (d := d') (q := z) P.fin' (a := φ a) (n := j') (by rwa [e', ENNReal.toNNReal_coe])
    rw [s1, s2, e, e', ENNReal.toNNReal_coe, ENNReal.toNNReal_coe]
    exact decide_eq_decide.2 (R.mid.trans ((by rw [ht] : turn h n = -1 ↔ turn h' n' = -1).trans R'.mid.symm))
  · refine link_neg P c c' hT hT' e e' hp ?_
    rintro ⟨j', a', hj'⟩
    obtain ⟨j, a, b, hj, ha, hb, -, eb⟩ := P.exc_back E E' h0 hj' (P.maps T hT.le hT')
    exact hp ⟨j, a, by rwa [P.inj (ha.trans (E j a b hj).1.le) hb hT.le hT' eb] at hj⟩

end Link
end CriticalFK.P470
