import CriticalFK.P456PoiB

/-! # P456. The Poisson chain: removal of the first bead in the mean -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Classical

namespace CriticalFK.P456
open S42 (Masses)
open MoT (pointMeasure poissonSeq)
open MoT.POIA (nexp nexp_add nexp_le_one nexp_zero measurable_nexp)

variable {n1 n3 : ℝ → ℝ → ℝ≥0∞} {c : ℝ} {φ : X3 → ℝ≥0∞} {s u : ℝ}

/-- The Poisson list. -/
abbrev Pq (n3 : ℝ → ℝ → ℝ≥0∞) : Measure (ℕ → Option X3) := poissonSeq (nu n3)

lemma mpm : Measurable (pointMeasure : (ℕ → Option X3) → Measure X3) := MoT.S04J0.measurable_pointMeasure

lemma meas_res {A : Set X3} (hA : MeasurableSet A) : Measurable fun N : Measure X3 => N.restrict A :=
  Measure.measurable_of_measurable_coe _ fun s hs => by
    simp only [Measure.restrict_apply hs]
    exact Measure.measurable_coe (hs.inter hA)

lemma meas_HH (hφ : Measurable φ) {X : Type*} [MeasurableSpace X] {s u : X → ℝ} {x : X → ℝ × ℝ} {N N' : X → Measure X3} (hs : Measurable s)
    (hu : Measurable u) (hx : Measurable x) (hN : Measurable N) (hN' : Measurable N') : Measurable fun a => HH φ (s a) (u a) (x a) (N a) (N' a) := by
  have h1 : Measurable fun a => tB 0 (N a) (s a) := meas_tB measurable_const hN hs
  exact (meas_wo measurable_const hs hN).mul ((measurable_nexp.comp (meas_lin.comp hx)).mul ((measurable_const.sub (measurable_nexp.comp
    (hφ.comp (h1.prodMk hx)))).mul (meas_Gg hφ (h1.add hx.snd) hs hu hN')))

lemma HH_lt {N N' : Measure X3} {x : ℝ × ℝ} (h : Nice N) (h' : Nice N') :
    HH φ s u x (N.restrict {z | z.1 < s}) (N'.restrict {z | s < z.1}) = HH φ s u x N N' := by
  unfold HH; rw [tB_lt h, wo_lt h, Gg_gt h']

section
variable (hm : Masses n1 n3 c)
include hm

/-- The labels above `s`, shifted to 0, are a Poisson list again. -/
lemma mean_shift (hφ : Measurable φ) (hs : 0 ≤ s) (c' : ℝ) :
    ∫⁻ r, Gg φ c' s u (pointMeasure r) ∂Pq n3 = ∫⁻ r, Gg φ c' 0 (u - s) (pointMeasure r) ∂Pq n3 := by
  have := sig_nu hm
  have sr := sig_rh hm
  have hP := isP hm
  let N1 : (ℕ → Option X3) → Measure X3 := fun r => ((pointMeasure r).restrict {z | s < z.1}).map (sL s)
  have mN1 : Measurable N1 := (Measure.measurable_map _ (meas_sL s)).comp ((meas_res (measSet_gt s)).comp mpm)
  have h1 := MoT.POIA.isPoisson_map (MoT.POIA.isPoisson_restrict hP (measSet_gt s)) (meas_sL s)
  have e : ((nu n3).restrict {z | s < z.1}).map (sL s) = nu n3 := by
    have e1 : {z : X3 | s < z.1} = Ioi s ×ˢ univ := by ext z; simp
    have e2 : (volume.restrict (Ioi s)).map (fun x : ℝ => x - s) = volume.restrict (Ioi (0 : ℝ)) := by
      have h3 : MeasurePreserving (fun x : ℝ => x - s) volume volume := measurePreserving_sub_right volume s
      have h4 := h3.restrict_preimage (s := Ioi 0) measurableSet_Ioi
      have h5 : (fun x : ℝ => x - s) ⁻¹' Ioi 0 = Ioi s := by ext x; simp
      rw [h5] at h4; exact h4.map_eq
    have e3 : (Ioi (0 : ℝ)) ∩ Ioi s = Ioi s := inter_eq_right.2 (Ioi_subset_Ioi hs)
    have e4 : (volume.restrict (Ioi (0 : ℝ))).restrict (Ioi s) = volume.restrict (Ioi s) := by
      rw [Measure.restrict_restrict measurableSet_Ioi, inter_comm, e3]
    have e5 : sL s = Prod.map (fun x : ℝ => x - s) (id : ℝ × ℝ → ℝ × ℝ) := rfl
    rw [e1, nu, ← Measure.prod_restrict, e4, Measure.restrict_univ, e5, ← Measure.map_prod_map _ _ (by fun_prop) measurable_id, e2, Measure.map_id]
  rw [e] at h1
  have h2 := (MoT.POIA.identDistrib h1 hP mN1.aemeasurable mpm.aemeasurable).map_eq
  have mg : Measurable (Gg φ c' 0 (u - s)) := meas_Gg hφ measurable_const measurable_const measurable_const measurable_id
  have h3 : ∫⁻ r, Gg φ c' 0 (u - s) (N1 r) ∂Pq n3 = ∫⁻ r, Gg φ c' 0 (u - s) (pointMeasure r) ∂Pq n3 := by
    rw [← lintegral_map mg mN1, ← lintegral_map mg mpm]
    exact congrArg (fun m => ∫⁻ N, Gg φ c' 0 (u - s) N ∂m) h2
  have hnice : ∀ᵐ r ∂Pq n3, Nice (N1 r) := by
    have h4 : ∀ k, ∀ᵐ r ∂Pq n3, N1 r (Ce k) < ⊤ := by
      intro k
      have h5 : ∀ᵐ N ∂(Pq n3).map N1, N (Ce k) < ⊤ := by
        have h6 : ∀ᵐ N ∂(Pq n3).map (pointMeasure : (ℕ → Option X3) → Measure X3), N (Ce k) < ⊤ :=
          (ae_map_iff mpm.aemeasurable (measurableSet_lt (Measure.measurable_coe (measSet_Ce k)) measurable_const)).2
            ((ae_GL hm).mono fun r hr => hr.nice k)
        exact h2 ▸ h6
      exact ae_of_ae_map mN1.aemeasurable h5
    exact ae_all_iff.2 h4
  rw [← h3]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_GL hm, hnice] with r hr hn
  rw [← Gg_gt hr.nice]
  exact (Gg_shift hφ (hr.nice.restrict _) hn).symm

/-- Independence of the labels below and above `s`. -/
lemma mean_indep (hφ : Measurable φ) (x : ℝ × ℝ) :
    ∫⁻ r, HH φ s u x (pointMeasure r) (pointMeasure r) ∂Pq n3 =
      ∫⁻ r, ∫⁻ r', HH φ s u x (pointMeasure r) (pointMeasure r') ∂Pq n3 ∂Pq n3 := by
  have := sig_nu hm
  have hP := isP hm
  have hG := ae_GL hm
  have prob : IsProbabilityMeasure (Pq n3) := inferInstance
  have m1 : Measurable fun r : ℕ → Option X3 => (pointMeasure r).restrict {z | z.1 < s} := (meas_res (measSet_lt s)).comp mpm
  have m2 : Measurable fun r : ℕ → Option X3 => (pointMeasure r).restrict {z | s < z.1} := (meas_res (measSet_gt s)).comp mpm
  have hi := MoT.POIA.indepFun_restrict hP mpm.aemeasurable (measSet_lt s) (measSet_gt s)
    (Set.disjoint_left.2 fun z (h1 : z.1 < s) (h2 : s < z.1) => lt_asymm h1 h2)
  have h1 := (indepFun_iff_map_prod_eq_prod_map_map m1.aemeasurable m2.aemeasurable).1 hi
  have mH : Measurable fun p : Measure X3 × Measure X3 => HH φ s u x p.1 p.2 :=
    meas_HH hφ measurable_const measurable_const measurable_const measurable_fst measurable_snd
  calc _ = ∫⁻ r, HH φ s u x ((pointMeasure r).restrict {z | z.1 < s}) ((pointMeasure r).restrict {z | s < z.1}) ∂Pq n3 :=
        lintegral_congr_ae (hG.mono fun r hr => (HH_lt hr.nice hr.nice).symm)
    _ = ∫⁻ p, HH φ s u x p.1 p.2 ∂((Pq n3).map fun r => ((pointMeasure r).restrict {z | z.1 < s}, (pointMeasure r).restrict {z | s < z.1})) :=
        (lintegral_map mH (m1.prodMk m2)).symm
    _ = ∫⁻ r, ∫⁻ r', HH φ s u x ((pointMeasure r).restrict {z | z.1 < s}) ((pointMeasure r').restrict {z | s < z.1}) ∂Pq n3 ∂Pq n3 := by
        have p1 : IsProbabilityMeasure ((Pq n3).map fun r => (pointMeasure r).restrict {z | s < z.1}) := (Measure.isProbabilityMeasure_map_iff m2.aemeasurable).2 prob
        rw [h1, lintegral_prod _ mH.aemeasurable, lintegral_map mH.lintegral_prod_right' m1]
        refine lintegral_congr fun r => ?_
        exact lintegral_map (mH.comp measurable_prodMk_left) m2
    _ = _ := by
        refine lintegral_congr_ae (hG.mono fun r hr => lintegral_congr_ae (hG.mono fun r' hr' => ?_))
        exact HH_lt hr.nice hr'.nice

/-- The functional of the free chain which starts at `c'`. -/
def Wp (n3 : ℝ → ℝ → ℝ≥0∞) (φ : X3 → ℝ≥0∞) (c' : ℝ) : ℝ≥0∞ := ∫⁻ v in Ioi (0 : ℝ), ∫⁻ r, Gg φ c' 0 v (pointMeasure r) ∂Pq n3

omit hm in
lemma meas_Wp (hφ : Measurable φ) : Measurable (Wp n3 φ) := by
  have h1 : Measurable fun p : (ℝ × ℝ) × (ℕ → Option X3) => Gg φ p.1.1 0 p.1.2 (pointMeasure p.2) :=
    meas_Gg hφ (by fun_prop) measurable_const (by fun_prop) (mpm.comp measurable_snd)
  exact h1.lintegral_prod_right'.lintegral_prod_right'

/-- The mean over one bead. -/
lemma mean_one (hφ : Measurable φ) (hs : 0 ≤ s) (x : ℝ × ℝ) :
    ∫⁻ r, HH φ s u x (pointMeasure r) (pointMeasure r) ∂Pq n3 = ∫⁻ r, wo 0 s (pointMeasure r) * (nexp (lin x) *
      ((1 - nexp (φ (tB 0 (pointMeasure r) s, x))) * ∫⁻ r', Gg φ (tB 0 (pointMeasure r) s + x.2) 0 (u - s) (pointMeasure r') ∂Pq n3)) ∂Pq n3 := by
  rw [mean_indep hm hφ x]
  refine lintegral_congr fun r => ?_
  rw [← mean_shift hm hφ hs]
  unfold HH
  refine (lintegral_const_mul' _ _ (MoT.POIA.nexp_ne_top _)).trans (congrArg _ ?_)
  refine (lintegral_const_mul' _ _ (MoT.POIA.nexp_ne_top _)).trans (congrArg _ ?_)
  exact lintegral_const_mul' _ _ (ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self)

lemma mean_fixed (hφ : Measurable φ) {δ : ℝ} (hδ : 0 < δ) (h0 : ∀ z : X3, z.2.2 ≤ δ → φ z = 0) (u : ℝ) :
    ∫⁻ r, Gg φ 0 0 u (pointMeasure r) ∂Pq n3 + ∫⁻ z, (if z.1 ≤ u then ∫⁻ r, HH φ z.1 u z.2 (pointMeasure r) (pointMeasure r) ∂Pq n3 else 0) ∂nu n3 =
      ∫⁻ r, wB 0 u (pointMeasure r) ∂Pq n3 := by
  have := sig_nu hm
  have hG := ae_GL hm
  have mF := meas_Fg hφ u
  have h1 := MoT.POIA.mecke (isP hm) mpm.aemeasurable mF
  have h2 : ∫⁻ z, ∫⁻ r, Fg φ u z (pointMeasure r + Measure.dirac z) ∂Pq n3 ∂nu n3 =
      ∫⁻ z, (if z.1 ≤ u then ∫⁻ r, HH φ z.1 u z.2 (pointMeasure r) (pointMeasure r) ∂Pq n3 else 0) ∂nu n3 := by
    refine lintegral_congr_ae ((ae_nu hm).mono fun z hz => ?_)
    dsimp only
    split_ifs with hu
    · refine lintegral_congr_ae ?_
      filter_upwards [hG, ae_label hm z.1] with r hr hl using Fg_add hr.nice hz.1 hu hl
    · exact (lintegral_congr fun r => Fg_out (not_le.1 hu)).trans lintegral_zero
  have mg : Measurable fun r : ℕ → Option X3 => Gg φ 0 0 u (pointMeasure r) := meas_Gg hφ measurable_const measurable_const measurable_const mpm
  rw [← h2, ← h1, ← lintegral_add_left mg]
  refine lintegral_congr_ae (hG.mono fun r hr => ?_)
  have h3 := hr.remove hφ hδ h0 u
  dsimp only
  have hw : wB 0 u (pointMeasure r) ≠ ⊤ := MoT.POIA.nexp_ne_top _
  unfold Fg Gg
  rw [lintegral_const_mul' _ _ hw, ← mul_add, h3, mul_one]

omit hm in
/-- The integrand for one bead at the label `s`, total label `u`. -/
def Ak (n3 : ℝ → ℝ → ℝ≥0∞) (φ : X3 → ℝ≥0∞) (u : ℝ) (z : X3) (r : ℕ → Option X3) : ℝ≥0∞ := wo 0 z.1 (pointMeasure r) * (nexp (lin z.2) *
  ((1 - nexp (φ (tB 0 (pointMeasure r) z.1, z.2))) * ∫⁻ r', Gg φ (tB 0 (pointMeasure r) z.1 + z.2.2) 0 (u - z.1) (pointMeasure r') ∂Pq n3))
omit hm in
/-- The same after integration over `u`. -/
def Bk (n3 : ℝ → ℝ → ℝ≥0∞) (φ : X3 → ℝ≥0∞) (z : X3) (r : ℕ → Option X3) : ℝ≥0∞ := wo 0 z.1 (pointMeasure r) * (nexp (lin z.2) *
  ((1 - nexp (φ (tB 0 (pointMeasure r) z.1, z.2))) * Wp n3 φ (tB 0 (pointMeasure r) z.1 + z.2.2)))

omit hm in
lemma meas_Ak (hφ : Measurable φ) : Measurable fun p : (ℝ × X3) × (ℕ → Option X3) => Ak n3 φ p.1.1 p.1.2 p.2 := by
  have t1 : Measurable fun p : (ℝ × X3) × (ℕ → Option X3) => tB 0 (pointMeasure p.2) p.1.2.1 :=
    meas_tB measurable_const (mpm.comp measurable_snd) (by fun_prop)
  have t2 : Measurable fun q : ((ℝ × X3) × (ℕ → Option X3)) × (ℕ → Option X3) =>
      Gg φ (tB 0 (pointMeasure q.1.2) q.1.1.2.1 + q.1.1.2.2.2) 0 (q.1.1.1 - q.1.1.2.1) (pointMeasure q.2) :=
    meas_Gg hφ ((t1.comp measurable_fst).add (by fun_prop)) measurable_const (by fun_prop) (mpm.comp measurable_snd)
  exact (meas_wo measurable_const (by fun_prop) (mpm.comp measurable_snd)).mul ((measurable_nexp.comp (meas_lin.comp (by fun_prop))).mul
    ((measurable_const.sub (measurable_nexp.comp (hφ.comp (t1.prodMk (by fun_prop))))).mul t2.lintegral_prod_right'))

omit hm in
lemma meas_Bk (hφ : Measurable φ) : Measurable fun p : X3 × (ℕ → Option X3) => Bk n3 φ p.1 p.2 := by
  have t1 : Measurable fun p : X3 × (ℕ → Option X3) => tB 0 (pointMeasure p.2) p.1.1 :=
    meas_tB measurable_const (mpm.comp measurable_snd) (by fun_prop)
  exact (meas_wo measurable_const (by fun_prop) (mpm.comp measurable_snd)).mul ((measurable_nexp.comp (meas_lin.comp (by fun_prop))).mul
    ((measurable_const.sub (measurable_nexp.comp (hφ.comp (t1.prodMk (by fun_prop))))).mul ((meas_Wp hφ).comp (t1.add (by fun_prop)))))

omit hm in
lemma Wp_from (hφ : Measurable φ) (hs : 0 < s) (T : ℝ) :
    ∫⁻ u in Ioi (0 : ℝ), (if s ≤ u then ∫⁻ r', Gg φ T 0 (u - s) (pointMeasure r') ∂Pq n3 else 0) = Wp n3 φ T := by
  have mI : Measurable fun v : ℝ => ∫⁻ r', Gg φ T 0 v (pointMeasure r') ∂Pq n3 :=
    (meas_Gg hφ measurable_const measurable_const measurable_fst (mpm.comp measurable_snd) :
      Measurable fun p : ℝ × (ℕ → Option X3) => Gg φ T 0 p.1 (pointMeasure p.2)).lintegral_prod_right'
  have h6 : ∀ u : ℝ, (if s ≤ u then ∫⁻ r', Gg φ T 0 (u - s) (pointMeasure r') ∂Pq n3 else 0) =
      (Ici s).indicator (fun u => ∫⁻ r', Gg φ T 0 (u - s) (pointMeasure r') ∂Pq n3) u := fun u => by simp [indicator_apply]
  simp only [h6]
  have h7' : Ici s ∩ Ioi (0 : ℝ) = Ici s := inter_eq_left.2 fun u (hu : s ≤ u) => hs.trans_le hu
  rw [setLIntegral_indicator measurableSet_Ici, h7', setLIntegral_congr Ioi_ae_eq_Ici.symm, Wp]
  have h3 : MeasurePreserving (fun x : ℝ => x - s) volume volume := measurePreserving_sub_right volume s
  have h7 : (fun x : ℝ => x - s) ⁻¹' Ioi 0 = Ioi s := by ext x; simp
  rw [← h7]
  exact h3.setLIntegral_comp_preimage measurableSet_Ioi mI

omit hm in
lemma Ak_int (hφ : Measurable φ) {z : X3} (hz : 0 < z.1) (r : ℕ → Option X3) :
    ∫⁻ u in Ioi (0 : ℝ), (if z.1 ≤ u then Ak n3 φ u z r else 0) = Bk n3 φ z r := by
  have h8 : ∀ u, (if z.1 ≤ u then Ak n3 φ u z r else 0) = wo 0 z.1 (pointMeasure r) * (nexp (lin z.2) * ((1 - nexp (φ (tB 0 (pointMeasure r) z.1, z.2))) *
      (if z.1 ≤ u then ∫⁻ r', Gg φ (tB 0 (pointMeasure r) z.1 + z.2.2) 0 (u - z.1) (pointMeasure r') ∂Pq n3 else 0))) := fun u => by
    split_ifs
    · rfl
    · simp
  simp only [h8]
  refine (lintegral_const_mul' _ _ (MoT.POIA.nexp_ne_top _)).trans (congrArg _ ?_)
  refine (lintegral_const_mul' _ _ (MoT.POIA.nexp_ne_top _)).trans (congrArg _ ?_)
  exact (lintegral_const_mul' _ _ (ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self)).trans (congrArg _ (Wp_from hφ hz _))

/-- Exchange of the integrals. -/
lemma swA {A : ℝ → X3 → (ℕ → Option X3) → ℝ≥0∞} (mA : Measurable fun p : (ℝ × X3) × (ℕ → Option X3) => A p.1.1 p.1.2 p.2) :
    ∫⁻ u in Ioi (0 : ℝ), ∫⁻ z, (if z.1 ≤ u then ∫⁻ r, A u z r ∂Pq n3 else 0) ∂nu n3 =
      ∫⁻ z, ∫⁻ r, (∫⁻ u in Ioi (0 : ℝ), if z.1 ≤ u then A u z r else 0) ∂Pq n3 ∂nu n3 := by
  have := sig_nu hm
  have mB : Measurable fun p : ℝ × X3 => if p.2.1 ≤ p.1 then ∫⁻ r, A p.1 p.2 r ∂Pq n3 else 0 :=
    .ite (measurableSet_le (by fun_prop) (by fun_prop)) mA.lintegral_prod_right' measurable_const
  refine (lintegral_lintegral_swap mB.aemeasurable).trans (lintegral_congr fun z => ?_)
  have m7 : Measurable fun p : ℝ × (ℕ → Option X3) => if z.1 ≤ p.1 then A p.1 z p.2 else 0 :=
    .ite (measurableSet_le measurable_const measurable_fst) (mA.comp (by fun_prop : Measurable fun p : ℝ × (ℕ → Option X3) => ((p.1, z), p.2))) measurable_const
  refine Eq.trans (lintegral_congr fun u => ?_) (lintegral_lintegral_swap m7.aemeasurable)
  split_ifs
  · rfl
  · exact lintegral_zero.symm

lemma swB {H : X3 → (ℕ → Option X3) → ℝ≥0∞} (mH : Measurable fun p : X3 × (ℕ → Option X3) => H p.1 p.2) :
    ∫⁻ z, ∫⁻ r, H z r ∂Pq n3 ∂nu n3 = ∫⁻ s in Ioi (0 : ℝ), ∫⁻ r, ∫⁻ x, H (s, x) r ∂rh n3 ∂Pq n3 := by
  have sr := sig_rh hm
  have m1 : Measurable fun z : X3 => ∫⁻ r, H z r ∂Pq n3 := mH.lintegral_prod_right'
  rw [nu, lintegral_prod _ m1.aemeasurable]
  refine lintegral_congr fun s => ?_
  have m9 : Measurable fun p : (ℝ × ℝ) × (ℕ → Option X3) => H (s, p.1) p.2 :=
    mH.comp (by fun_prop : Measurable fun p : (ℝ × ℝ) × (ℕ → Option X3) => ((s, p.1), p.2))
  exact lintegral_lintegral_swap m9.aemeasurable

/-- **Removal of the first bead of the free chain.** -/
theorem poi_sys (hφ : Measurable φ) {δ : ℝ} (hδ : 0 < δ) (h0 : ∀ z : X3, z.2.2 ≤ δ → φ z = 0) :
    Wp n3 φ 0 + ∫⁻ s in Ioi (0 : ℝ), ∫⁻ r, wo 0 s (pointMeasure r) * ∫⁻ x, nexp (lin x) *
        ((1 - nexp (φ (tB 0 (pointMeasure r) s, x))) * Wp n3 φ (tB 0 (pointMeasure r) s + x.2)) ∂rh n3 ∂Pq n3 =
      ∫⁻ u in Ioi (0 : ℝ), ∫⁻ r, wB 0 u (pointMeasure r) ∂Pq n3 := by
  have m1 : Measurable fun u : ℝ => ∫⁻ r, Gg φ 0 0 u (pointMeasure r) ∂Pq n3 :=
    (meas_Gg hφ measurable_const measurable_const measurable_fst (mpm.comp measurable_snd) :
      Measurable fun p : ℝ × (ℕ → Option X3) => Gg φ 0 0 p.1 (pointMeasure p.2)).lintegral_prod_right'
  rw [← lintegral_congr fun u => mean_fixed hm hφ hδ h0 u, lintegral_add_left m1]
  refine congrArg _ (Eq.symm ?_)
  have s1 : ∫⁻ u in Ioi (0 : ℝ), ∫⁻ z, (if z.1 ≤ u then ∫⁻ r, HH φ z.1 u z.2 (pointMeasure r) (pointMeasure r) ∂Pq n3 else 0) ∂nu n3 =
      ∫⁻ u in Ioi (0 : ℝ), ∫⁻ z, (if z.1 ≤ u then ∫⁻ r, Ak n3 φ u z r ∂Pq n3 else 0) ∂nu n3 :=
    lintegral_congr fun u => lintegral_congr_ae ((ae_nu hm).mono fun z hz => by
      dsimp only
      rw [mean_one hm hφ hz.1.le z.2]; rfl)
  have s2 : ∫⁻ z, ∫⁻ r, (∫⁻ u in Ioi (0 : ℝ), if z.1 ≤ u then Ak n3 φ u z r else 0) ∂Pq n3 ∂nu n3 = ∫⁻ z, ∫⁻ r, Bk n3 φ z r ∂Pq n3 ∂nu n3 :=
    lintegral_congr_ae ((ae_nu hm).mono fun z hz => lintegral_congr fun r => Ak_int hφ hz.1 r)
  refine s1.trans ((swA hm (meas_Ak hφ)).trans (s2.trans ((swB hm (meas_Bk hφ)).trans ?_)))
  refine lintegral_congr fun s => lintegral_congr fun r => ?_
  have hw : wo 0 s (pointMeasure r) ≠ ⊤ := MoT.POIA.nexp_ne_top _
  rw [← lintegral_const_mul' _ _ hw]; rfl

end

end CriticalFK.P456
