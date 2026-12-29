import CriticalFK.P1195Invert
import CriticalFK.P1195Gauss

/-! P1195: **centering**. At one stage of an exploration, almost surely, for every
revealed cell which stays inside the window: the field read on the outer side of the cell
minus the mean of the layer tends to zero, for all smooth profiles in all charts. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory Metric IGBlueprint
open SupercriticalConformalCovariance (IsConformalBijection)
open scoped Classical ENNReal ContDiff
namespace CriticalFK.P1195
open S10 P201 P205 P1194 MoT.S05M2 IGBlueprint.Lib.N36_3
open LQGMetric (exhaustK exhaustK_subset exists_exhaustK_superset)

/-- The field minus `m` tends to zero against all smooth profiles, in all charts of the
outer side of `W`. -/
def ProfCentered {U : Window} (h : Fld U) (m : ℂ → ℝ) (W : Window) : Prop :=
  ∀ f : SphereMap, Extended f disc (outer W) → InjOn f (closure disc) →
    ∀ H : ℝ × ℂ → ℝ, Shape H → ContDiff ℝ ∞ H → ∀ φ : ℕ → Test U,
      (∀ᶠ k in atTop, ∀ y, φ k y =
        if pt y ∈ outer W then pr H k (coord f y) * ‖deriv (coord f) y‖ ^ 2 else 0) →
      Tendsto (fun k => h (φ k) - ∫ z, m z * φ k z) atTop (𝓝 0)

theorem prof_of_event {U W : Window} (hU : Bornology.IsBounded (points U)) (hWU : W ≤ U) {o : ℂ}
    (ho : o ∈ points W) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hFU : MapsTo (out o W) (points (ann r)) (points U)) {m : ℂ → ℝ}
    (hm : LocallyIntegrableOn m (points U)) {T : Fld U}
    (hE : EvA r (pullAdd (ann r) (out o W) (fun _ => 0) (T - regular U m))) :
    ProfCentered T m W := by
  intro f hf hi H hH hHs φ hφ
  have hb : Bornology.IsBounded (points W) := hU.subset hWU
  obtain ⟨b1, b2, b3, l, a, hl, ha, htr⟩ := out_spec hb ho hf
  obtain ⟨P, hP1, hP2, hP3⟩ := read_out hU b1 b2 b3 hr0 hr1 hFU
  obtain ⟨L, G, g1, g2, g3, g4, g5⟩ := mob_profile hl ha hH hHs
  have hLp : (0 : ℝ) < (L : ℝ) + 1 := by positivity
  let Φ : ℕ → Test (ann r) := fun k => asTest (ann r) fun z => (sleeveWidth k)⁻¹ * G (P1194.pos L k z)
  have hoff : ∀ k, ∀ z ∉ collar L k, (sleeveWidth k)⁻¹ * G (P1194.pos L k z) = 0 := fun k z hz => by
    have h0 : G (P1194.pos L k z) = 0 := by
      by_contra h0
      have h2 := g4 _ h0
      have hx0 : side L * P1194.pos L k z 0 = depth k z := mul_div_cancel₀ _ (side_pos L).ne'
      rw [hx0] at h2
      exact hz ⟨(inv_anti₀ hLp (by linarith)).trans h2.1, by linarith [h2.2]⟩
    rw [h0, mul_zero]
  have hΦ : ∀ᶠ k in atTop, ∀ z, Φ k z = (sleeveWidth k)⁻¹ * G (P1194.pos L k z) := by
    filter_upwards [collar_ann hr1 L] with k hk z
    exact congrFun (ann_test hk (contDiff_const.mul (g1.comp (contDiff_pi.2 (pos_smooth L k))))
      (hoff k)) z
  refine (ring_limit hr1 hE g1 g2 g3 g4 hΦ).congr' ?_
  have hmob : ∀ z : ℂ, ‖z‖ < 1 → deriv (fun y => l * diskMob a y) z ≠ 0 := fun z hz => by
    have h1 := norm_deriv_mob hl ha hz.le
    have h2 := nu_pos ha hz.le
    have h3 : 0 < 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
    exact norm_pos_iff.1 (by rw [h1]; positivity)
  have hop : IsOpen (out o W '' points (ann 0)) :=
    SmallGammaGeodesics.CC.isOpen_image_conf (ann 0).isOpen b1 b2
  have hinv := SmallGammaGeodesics.CC.differentiableOn_leftInv (ann 0).isOpen b1 b2
    fun z hz => inv_left b2 hz
  filter_upwards [hΦ, collar_ann hr1 L, hφ] with k h1 h2 h3
  have hPe : P (Φ k) = φ k := by
    ext y
    rw [h3 y]
    by_cases hy : y ∈ out o W '' points (ann r)
    · obtain ⟨z, hz, rfl⟩ := hy
      have hz0 := ann_sub b3 hr0 hz
      obtain ⟨t1, t2⟩ := htr z hz0
      rw [ite_eq_left t2, hP3 _ z hz, h1, ← g5 k z hz.2, t1]
      have hyO := mem_image_of_mem (out o W) hz0
      have e : coord f =ᶠ[𝓝 (out o W z)]
          (fun y => l * diskMob a y) ∘ Function.invFunOn (out o W) (points (ann 0)) := by
        filter_upwards [hop.mem_nhds hyO] with y hy
        obtain ⟨w, hw, rfl⟩ := hy
        rw [Function.comp_apply, inv_left b2 hw]; exact (htr w hw).1
      have hd1 : DifferentiableAt ℂ (Function.invFunOn (out o W) (points (ann 0))) (out o W z) :=
        hinv.differentiableAt (hop.mem_nhds hyO)
      have hd2 : DifferentiableAt ℂ (fun y => l * diskMob a y)
          (Function.invFunOn (out o W) (points (ann 0)) (out o W z)) := by
        rw [inv_left b2 hz0]; exact differentiableAt_of_deriv_ne_zero (hmob z hz.2)
      rw [e.deriv_eq, deriv_comp _ hd2 hd1, inv_left b2 hz0, norm_mul]
      ring
    · rw [hP2 _ _ hy]
      split_ifs with ho'
      · have hyW : y ∈ out o W '' points (ann 0) := by rw [b3]; exact (mem_outer hb).1 ho'
        obtain ⟨z, hz, rfl⟩ := hyW
        have h4 := g5 k z hz.2
        rw [hoff k z fun h => hy ⟨z, h2 h, rfl⟩, ← (htr z hz).1] at h4
        have h5 := (mul_eq_zero.1 h4).resolve_right (pow_ne_zero 2 (norm_ne_zero_iff.2 (hmob z hz.2)))
        rw [h5, zero_mul]
      · rfl
  rw [hP1, hPe, ← Lib.N25_2.regular_apply hm]
  rfl

/-! ### The Borel event -/

/-- The radii of the annuli. -/
def rr (m : ℕ) : ℝ := 1 - 1 / ((m : ℝ) + 2)

theorem rr_nonneg (m : ℕ) : 0 ≤ rr m := by
  unfold rr
  have : 1 / ((m : ℝ) + 2) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  linarith

theorem rr_lt (m : ℕ) : rr m < 1 := by
  unfold rr
  have : 0 < 1 / ((m : ℝ) + 2) := by positivity
  linarith

/-- The cell with the name `n`. -/
abbrev cl (U : Window) (n : ℕ) (a : Layer) : Window := cel (off U a) n

theorem cl_le (U : Window) (n : ℕ) (a : Layer) : cl U n a ≤ U := (cel_le _ _).trans (off_le _ _)

theorem meas_cl (U : Window) (n : ℕ) : Measurable (cl U n) := (meas_cel n).comp meas_offU

/-- The layers for which the chart of the outer side of the cell `n` maps the annulus `m`
into the compact set number `j`. -/
def Om (U : Window) (n m j : ℕ) : Set Layer := {a | rationalPoint n ∈ points (cl U n a) ∧
  Disky (invW (rationalPoint n) (cl U n a)) 0 ∧
  (∀ i, rationalPoint i ∈ points (invW (rationalPoint n) (cl U n a)) →
    rationalPoint i ∈ points (cpt (invW (rationalPoint n) (cl U n a)) 0)) ∧
  ∀ i, rationalPoint i ∈ points (ann (rr m)) →
    out (rationalPoint n) (cl U n a) (rationalPoint i) ∈ (exhaustK U j : Set ℂ)}

theorem meas_Om {U : Window} (hU : Bornology.IsBounded (points U)) (n m j : ℕ) :
    MeasurableSet (Om U n m j) := by
  have hb : ∀ a, Bornology.IsBounded (points (cl U n a)) := fun a => hU.subset (cl_le U n a)
  have hV := meas_invW (rationalPoint n) (meas_cl U n) hb
  have h0 : Measurable fun a => (invW (rationalPoint n) (cl U n a), (0 : ℂ)) :=
    hV.prodMk measurable_const
  have h1 (i : ℕ) : MeasurableSet
      {a | rationalPoint i ∈ points (invW (rationalPoint n) (cl U n a)) →
        rationalPoint i ∈ points (cpt (invW (rationalPoint n) (cl U n a)) 0)} := by
    have e : {a | rationalPoint i ∈ points (invW (rationalPoint n) (cl U n a)) →
        rationalPoint i ∈ points (cpt (invW (rationalPoint n) (cl U n a)) 0)} =
        {a | rationalPoint i ∈ points (invW (rationalPoint n) (cl U n a))}ᶜ ∪
        {a | rationalPoint i ∈ points (cpt (invW (rationalPoint n) (cl U n a)) 0)} := by
      ext a; exact imp_iff_not_or
    rw [e]
    exact (hV (meas_mem _)).compl.union ((measurable_cpt.comp h0) (meas_mem _))
  have h2 (i : ℕ) : MeasurableSet {a | rationalPoint i ∈ points (ann (rr m)) →
      out (rationalPoint n) (cl U n a) (rationalPoint i) ∈ (exhaustK U j : Set ℂ)} := by
    by_cases h : rationalPoint i ∈ points (ann (rr m))
    · simp only [h, true_imp_iff]
      exact (meas_out _ (meas_cl U n) hb _) (exhaustK U j).isCompact.isClosed.measurableSet
    · simp only [h, false_imp_iff]
      exact MeasurableSet.univ
  have e : Om U n m j = {a | rationalPoint n ∈ points (cl U n a)} ∩
      ({a | Disky (invW (rationalPoint n) (cl U n a)) 0} ∩
        ((⋂ i, {a | rationalPoint i ∈ points (invW (rationalPoint n) (cl U n a)) →
          rationalPoint i ∈ points (cpt (invW (rationalPoint n) (cl U n a)) 0)}) ∩
        ⋂ i, {a | rationalPoint i ∈ points (ann (rr m)) →
          out (rationalPoint n) (cl U n a) (rationalPoint i) ∈ (exhaustK U j : Set ℂ)})) := by
    ext a
    simp only [mem_inter_iff, mem_iInter]
    rfl
  rw [e]
  exact (meas_cl U n (meas_mem _)).inter ((h0 measurableSet_disky).inter
    ((MeasurableSet.iInter h1).inter (MeasurableSet.iInter h2)))

theorem Om_spec {U : Window} (hU : Bornology.IsBounded (points U)) {n m j : ℕ} {a : Layer}
    (ha : a ∈ Om U n m j) :
    DifferentiableOn ℂ (out (rationalPoint n) (cl U n a)) (points (ann 0)) ∧
    InjOn (out (rationalPoint n) (cl U n a)) (points (ann 0)) ∧
    out (rationalPoint n) (cl U n a) '' points (ann 0) = (closure (points (cl U n a)))ᶜ ∧
    MapsTo (out (rationalPoint n) (cl U n a)) (points (ann (rr m))) (points U) := by
  obtain ⟨h1, h2, h3, h4⟩ := ha
  have hb : Bornology.IsBounded (points (cl U n a)) := hU.subset (cl_le U n a)
  set V := invW (rationalPoint n) (cl U n a) with hV
  have hcp : points (cpt V 0) = points V := by
    refine Subset.antisymm (cpt_sub V 0) fun x hx => ?_
    obtain ⟨ε, hε, hbx⟩ := Metric.isOpen_iff.1 (cpt V x).isOpen x (mem_cpt hx)
    obtain ⟨i, hi⟩ := rat_dense (z := x) hε
    have h5 : rationalPoint i ∈ points (cpt V x) := hbx hi
    have h6 := h3 i (cpt_sub V x h5)
    rw [cpt_eq h6, ← cpt_eq h5]
    exact mem_cpt hx
  have hN := rmap_isNorm h2
  have hφ : IsConformalBijection (rmap V 0) (points dWin) (points V) := by
    rw [P205.points_dWin, ← hcp]; exact hN.1
  obtain ⟨-, b1, b2, b3⟩ := out_basic hb h1 hφ hN.2.1
  refine ⟨b1, b2, b3, fun z hz => ?_⟩
  by_contra hn
  have hzK : out (rationalPoint n) (cl U n a) z ∉ (exhaustK U j : Set ℂ) := fun h =>
    hn (exhaustK_subset U j h)
  have hO : IsOpen (points (ann (rr m)) ∩ out (rationalPoint n) (cl U n a) ⁻¹' (exhaustK U j : Set ℂ)ᶜ) :=
    (b1.continuousOn.mono fun w hw => ⟨(rr_nonneg m).trans_lt hw.1, hw.2⟩).isOpen_inter_preimage
      (ann _).isOpen (exhaustK U j).isCompact.isClosed.isOpen_compl
  obtain ⟨ε, hε, hbx⟩ := Metric.isOpen_iff.1 hO z ⟨hz, hzK⟩
  obtain ⟨i, hi⟩ := rat_dense (z := z) hε
  exact (hbx hi).2 (h4 i (hbx hi).1)

theorem clip_loc (U : Window) (B : ℝ) (a : Layer) (s : Set ℂ) :
    LocallyIntegrableOn (fun z => clip B (layerMean U a z)) s := by
  have hm : Measurable fun z => clip B (layerMean U a z) :=
    clip_meas.comp (meas_lm measurable_const measurable_const measurable_id)
  refine LocallyIntegrable.locallyIntegrableOn (fun z => ?_) _
  refine ⟨Metric.ball z 1, Metric.ball_mem_nhds _ one_pos, ?_⟩
  refine Measure.integrableOn_of_bounded (M := |B|) measure_ball_lt_top.ne hm.aestronglyMeasurable
    (ae_of_all _ fun z => ?_)
  show |max (-B) (min B _)| ≤ |B|
  rcases le_or_gt 0 B with h | h
  · exact (abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩).trans (le_abs_self B)
  · rw [max_eq_left ((min_le_left _ _).trans (by linarith)), abs_neg]

/-- The field minus the mean of the layer, read in the annulus. -/
def rdA (U : Window) (B : ℝ) (n m : ℕ) (q : Layer × Fld U) : Fld (ann (rr m)) :=
  pullAdd (ann (rr m)) (out (rationalPoint n) (cl U n q.1)) (fun _ => 0)
    (q.2 - regular U fun z => clip B (layerMean U q.1 z))

def Qe (U : Window) (B : ℝ) (n m j : ℕ) : Set (Layer × Fld U) :=
  {q | q.1 ∈ Om U n m j → EvA (rr m) (rdA U B n m q)}

theorem meas_Qe {U : Window} (hU : Bornology.IsBounded (points U)) (B : ℝ) (n m j : ℕ) :
    MeasurableSet (Qe U B n m j) := by
  have hb : ∀ a, Bornology.IsBounded (points (cl U n a)) := fun a => hU.subset (cl_le U n a)
  have hO := meas_Om hU n m j
  have hsub : points (ann (rr m)) ⊆ points (ann 0) := fun w hw => ⟨(rr_nonneg m).trans_lt hw.1, hw.2⟩
  let E : Set (Layer × Fld U) := {q | q.1 ∈ Om U n m j}
  have hE : MeasurableSet E := measurable_fst hO
  have hs : Measurable fun q : Layer × Fld U => q.2 - regular U fun z => clip B (layerMean U q.1 z) := by
    refine Lib.N25_2.measurable_fld_iff.2 fun φ => ?_
    have h1 : Measurable fun a : Layer => ∫ z, clip B (layerMean U a z) * φ z :=
      meas_int (f := fun q : Layer × ℂ => clip B (layerMean U q.1 q.2))
        (clip_meas.comp (meas_lm measurable_const measurable_fst measurable_snd)) φ
    have h2 : (fun q : Layer × Fld U => (q.2 - regular U fun z => clip B (layerMean U q.1 z)) φ) =
        fun q => q.2 φ - ∫ z, clip B (layerMean U q.1 z) * φ z := by
      funext q
      rw [← Lib.N25_2.regular_apply (clip_loc U B q.1 _)]; rfl
    rw [h2]
    exact ((LQGMetric.measurable_distOn_apply φ).comp measurable_snd).sub (h1.comp measurable_fst)
  have hf := Lib.N29_2.measurable_pullAdd_chartFamily (Ω := Om U n m j) (U := U) (V := ann (rr m))
    (fun a z => out (rationalPoint n) (cl U n a.1) z) (fun _ _ => 0)
    (fun a => (Om_spec hU a.2).1.mono hsub)
    (fun a => (Om_spec hU a.2).2.1.mono hsub)
    (fun a => (Om_spec hU a.2).2.2.2)
    (fun z _ => (meas_out _ (meas_cl U n) hb z).comp measurable_subtype_coe)
    (fun _ => continuousOn_const) (fun _ _ => measurable_const)
  have hB : MeasurableSet {p : E | EvA (rr m) (rdA U B n m p.1)} := by
    have h1 : Measurable fun p : E => (p.1.2 - regular U (fun z => clip B (layerMean U p.1.1 z)),
        (⟨p.1.1, p.2⟩ : Om U n m j)) :=
      (hs.comp measurable_subtype_coe).prodMk ((measurable_fst.comp measurable_subtype_coe).subtype_mk)
    exact (hf.comp h1) (measurable_evA (rr m))
  convert (hE.subtype_image hB.compl).compl using 1
  ext q
  constructor
  · rintro h ⟨p, hp, rfl⟩
    exact hp (h p.2)
  · intro h hq
    by_contra hn
    exact h ⟨⟨q, hq⟩, hn, rfl⟩

theorem frontier_cl {U : Window} {a : Layer} {n : ℕ} : ∀ z ∈ points (off U a),
    z ∉ frontier (points (cl U n a)) := by
  intro z hz h
  by_cases hi : idx (off U a) n
  · have h1 : IsOpen (points (off U a) \ points (cl U n a)) := by
      show IsOpen (points (off U a) \ points (cel (off U a) n))
      rw [cel_idx hi]
      exact P202.isOpen_sdiff_component (off U a).isOpen _
    have h2 : z ∉ points (cl U n a) := fun h' => h.2 (by
      rwa [show interior (points (cl U n a)) = points (cl U n a) from (cl U n a).isOpen.interior_eq])
    obtain ⟨y, hy1, hy2⟩ := mem_closure_iff.1 h.1 _ h1 ⟨hz, h2⟩
    exact hy1.2 hy2
  · have e : cl U n a = ⊥ := ite_eq_right hi
    rw [e] at h
    have : points (⊥ : Window) = ∅ := rfl
    rw [this, frontier_empty] at h
    exact h

/-- **Centering at one stage.** -/
theorem centering {U : Window} (hU : Bornology.IsBounded (points U)) {c : ℝ} {S : Set ℝ}
    (hS : S.Finite) {A : Fld U → Layer} (hA : IsRev U (gffLaw U fun _ => c) S A) :
    ∀ᵐ h ∂gffLaw U (fun _ => c), ∀ n, CellIndex U (A h) n →
      closure (points (cell U (A h) n)) ⊆ points U →
        ProfCentered h (layerMean U (A h)) (cell U (A h) n) := by
  have hP := gff_prob hU c
  obtain ⟨B₀, hB₀⟩ := hS.isBounded.exists_norm_le
  set B : ℝ := max B₀ 0 with hB
  have hB0 : 0 ≤ B := le_max_right _ _
  have hSB : ∀ s ∈ S, |s| ≤ B := fun s hs => (hB₀ s hs).trans (le_max_left _ _)
  have key : ∀ᵐ h ∂gffLaw U (fun _ => c), ∀ n m j, (A h, h) ∈ Qe U B n m j := by
    refine ae_all_iff.2 fun n => ae_all_iff.2 fun m => ae_all_iff.2 fun j => ?_
    refine stage_ae hU hA hB0 hSB (meas_Qe hU B n m j) fun a _ _ κ hκ hc => ?_
    by_cases ha : a ∈ Om U n m j
    · obtain ⟨b1, b2, b3, b4⟩ := Om_spec hU ha
      filter_upwards [ring_event hU (cl_le U n a) b1 b2 b3 (rr_nonneg m) (rr_lt m) b4 (off_le U a)
        frontier_cl (clip_loc U B a _) hc] with T hT _
      exact hT
    · exact ae_of_all _ fun T h => absurd h ha
  filter_upwards [key, hA.lab] with h h1 h2 n hn hcl f hf hi
  rw [cell_eq] at hcl hf
  rw [cell_eq]
  have hb : Bornology.IsBounded (points (cl U n (A h))) := hU.subset (cl_le U n _)
  have hix : idx (off U (A h)) n := (cellIndex_iff U (A h) n).1 hn
  have ho : rationalPoint n ∈ points (cl U n (A h)) := by
    show rationalPoint n ∈ cel (off U (A h)) n
    rw [cel_idx hix]; exact self_cmp hix.1
  obtain ⟨δ, hδ, hδU⟩ := (hb.isCompact_closure).exists_cthickening_subset_open U.isOpen hcl
  obtain ⟨j, hj⟩ := exists_exhaustK_superset U (hb.isCompact_closure.cthickening (r := δ)) hδU
  obtain ⟨m, hm⟩ := out_near hb ho hf hi (isOpen_thickening (δ := δ)
    (E := closure (points (cl U n (A h))))) (self_subset_thickening hδ _)
  have hV := disk_invW hb ho hf
  have h0V := zero_invW (rationalPoint n) hb
  have hOm : A h ∈ Om U n m j := by
    refine ⟨ho, P38.boundedDisk_disky hV h0V, fun i hi' => ?_, fun i hi' => ?_⟩
    · have := P38.boundedDisk_component hV h0V
      rw [show cpt (invW (rationalPoint n) (cl U n (A h))) 0 = _ from this]; exact hi'
    · exact hj (thickening_subset_cthickening _ _ (hm _ hi'))
  obtain ⟨-, -, -, b4⟩ := Om_spec hU hOm
  have he : (fun z => clip B (layerMean U (A h) z)) = layerMean U (A h) := by
    funext z
    refine clip_eq ?_
    rw [layerMean_eq]
    split_ifs with hz
    · exact hSB _ (h2 _ (ix_spec hz).1)
    · rw [abs_zero]; exact hB0
  have h3 := h1 n m j hOm
  unfold rdA at h3
  simp only at h3
  have h4 := clip_loc U B (A h) (points U)
  rw [he] at h3 h4
  exact prof_of_event hU (cl_le U n _) ho (rr_nonneg m) (rr_lt m) b4 h4 h3 f hf hi

end CriticalFK.P1195
