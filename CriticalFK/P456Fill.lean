import CriticalFK.P456Cut
import CriticalFK.P456GridB

/-! # P456. The excursions above the running infimum fill the heights and the times -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology MoT.Lev
open scoped ENNReal NNReal Classical

namespace CriticalFK.P456
open S42 (IsCauchySide)
open P143 (shift back shift_val leftNeBot Val BackAt FwdAt Loc NoLink)

variable {μ : Measure SP} {s g t : ℝ≥0} {w x : SP} {h : ℝ}

/-! ## One level, one time -/

/-- A level which is not a value lies in the jump of one excursion. -/
lemma level_mem (hs : 0 < s) (hv : ∀ t, w.val t ≠ h ∧ Function.leftLim w.val t ≠ h) (h1 : mn s w < h) (h2 : h < w.val 0) :
    ∃ d ∈ D w, d < s ∧ w.val d < h ∧ h < mn d w := by
  obtain ⟨r, hr, hrh⟩ := exists_lt_of_mn hs h1
  set τ := sInf {r | w.val r < h} with hτ
  have hne : {r | w.val r < h}.Nonempty := ⟨r, hrh⟩
  have hb : BddBelow {r | w.val r < h} := OrderBot.bddBelow _
  have a1 : ∀ u < τ, h ≤ w.val u := fun u hu => not_lt.1 fun hc => absurd (csInf_le hb hc) (not_le.2 hu)
  have a2 : w.val τ < h := by
    refine lt_of_le_of_ne (not_lt.1 fun hc => ?_) (hv τ).1
    have h3 : ∀ᶠ v in 𝓝[>] τ, h < w.val v := (w.2.isRightContinuous τ).tendsto.eventually (lt_mem_nhds hc)
    obtain ⟨b, hb', hsub⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' (lt_add_one τ)).1 h3
    obtain ⟨u, hu, hub⟩ := exists_lt_of_csInf_lt hne hb'
    rcases eq_or_lt_of_le (csInf_le hb hu) with e | e
    · have hu' : w.val u < h := hu
      rw [← e] at hu'
      exact absurd hu' (not_lt.2 hc.le)
    · exact absurd (show w.val u < h from hu) (not_lt.2 (le_of_lt (hsub ⟨e, hub⟩)))
  have a3 : 0 < τ := pos_iff_ne_zero.2 fun h0 => by rw [h0] at a2; exact absurd a2 (not_lt.2 h2.le)
  have a4 : h < mn τ w := by
    refine lt_of_le_of_ne ((le_mn_iff a3).2 a1) fun e => ?_
    obtain ⟨u, -, hu⟩ := attained a3 w
    rcases hu with ⟨-, hu⟩ | ⟨-, hu⟩
    · exact (hv u).1 (hu.trans e.symm)
    · exact (hv u).2 (hu.trans e.symm)
  exact ⟨τ, ⟨a3, a2.trans a4⟩, (csInf_le hb hrh).trans_lt hr, a2, a4⟩

/-- A time which is not a local minimum on one side lies in one excursion. -/
lemma time_mem (hw : AD w) (hl : NoLink w.val) (hg : At s w g) (ht : 0 < t) (htg : t < g) (hloc : ¬ Loc w.val t) :
    ∃ d ∈ D w, d < s ∧ gm d w < t ∧ t < d := by
  have hts := htg.trans hg.lt
  -- the infimum before `t`
  obtain ⟨u, hu, hu'⟩ := attained ht w
  have hut : u < t := by
    refine lt_of_le_of_ne hu fun e => ?_
    rcases hu' with ⟨h1, -⟩ | ⟨h1, h2⟩
    · exact absurd e h1.ne
    · rw [e] at h2
      exact hloc ⟨mn t w, Or.inr h2, Or.inl ⟨0, ht, fun r hr => mn_le hr.2 w⟩⟩
  have hval : Val w.val u (mn t w) := hu'.elim (fun h => Or.inl h.2) fun h => Or.inr h.2
  have a0 : mn t w < w.val t := by
    by_contra hc
    push Not at hc
    exact hloc ⟨w.val t, Or.inl rfl, Or.inl ⟨0, ht, fun r hr => hc.trans (mn_le hr.2 w)⟩⟩
  have hm : w.val g < mn t w := by
    rw [hg.val]
    rcases hu' with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [← h2]; exact hg.gt u (hut.trans hts) (hut.trans htg).ne
    · rw [← h2]; exact hg.gtl u h1 (hut.trans hts).le (hut.trans htg).ne
  set S := {r | t < r ∧ w.val r < mn t w} with hS
  set d := sInf S with hd
  have hgS : g ∈ S := ⟨htg, hm⟩
  have hb : BddBelow S := OrderBot.bddBelow _
  have a1 : ∀ r, t < r → r < d → mn t w ≤ w.val r := fun r h1 h2 => not_lt.1 fun hc => absurd (csInf_le hb ⟨h1, hc⟩) (not_le.2 h2)
  have htd' : t ≤ d := le_csInf ⟨g, hgS⟩ fun r hr => hr.1.le
  have a2 : w.val d ≤ mn t w := by
    refine not_lt.1 fun hc => ?_
    have h3 : ∀ᶠ v in 𝓝[>] d, mn t w < w.val v := (w.2.isRightContinuous d).tendsto.eventually (lt_mem_nhds hc)
    obtain ⟨b, hb', hsub⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' (lt_add_one d)).1 h3
    obtain ⟨v, hv, hvb⟩ := exists_lt_of_csInf_lt ⟨g, hgS⟩ hb'
    rcases eq_or_lt_of_le (csInf_le hb hv) with e | e
    · have := hv.2; rw [← e] at this; exact absurd this (not_lt.2 hc.le)
    · exact absurd hv.2 (not_lt.2 (le_of_lt (hsub ⟨e, hvb⟩)))
  have htd : t < d := lt_of_le_of_ne htd' fun e => absurd (e ▸ a2 : w.val t ≤ mn t w) (not_le.2 a0)
  have hd0 := ht.trans htd
  have a3 : ∀ r < d, mn t w ≤ w.val r := fun r hr => by
    rcases lt_trichotomy r t with h1 | h1 | h1
    · exact mn_le h1 w
    · rw [h1]; exact a0.le
    · exact a1 r h1 hr
  have a4 : mn d w = mn t w := le_antisymm (mn_anti ht htd.le w) ((le_mn_iff hd0).2 a3)
  have a5 : w.val d < mn d w := by
    rw [a4]
    refine lt_of_le_of_ne a2 fun e => ?_
    exact hl u d (mn t w) (hut.trans htd) hval (Or.inl e) fun r hr => a3 r hr.2
  have hdD : d ∈ D w := ⟨hd0, a5⟩
  have hds : d < s := (csInf_le hb hgS).trans_lt hg.lt
  obtain ⟨g0, h0⟩ := hw d hdD
  refine ⟨d, hdD, hds, ?_, htd⟩
  rw [h0.gm_eq]
  by_contra hc
  push Not at hc
  have hne : u ≠ g0 := (hut.trans_le hc).ne
  rcases hu' with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact absurd (h2.trans a4.symm) (h0.gt u (hut.trans htd) hne).ne'
  · exact absurd (h2.trans a4.symm) (h0.gtl u h1 (hut.trans htd).le hne).ne'

/-! ## Different excursions are disjoint -/

lemma D_order {d d' : ℝ≥0} (hd : d ∈ D x) (_ : d' ∈ D x) (h : d < d') : mn d' x ≤ x.val d := mn_le h x

lemma D_start {d d' : ℝ≥0} (hd : d ∈ D x) (hd' : d' ∈ D x) (h : d < d') (h' : At d' x g) : d ≤ g := by
  by_contra hc
  push Not at hc
  have h1 := mn_le hc x
  rw [h'.val] at h1
  linarith [hd.2, mn_le h x]

/-- Heights. -/
lemma sum_heights {A : Set ℝ≥0} (hA : A ⊆ D x) (hc : A.Countable) (lo hi : ℝ)
    (hin : ∀ d ∈ A, lo ≤ x.val d ∧ mn d x ≤ hi) : ∑' d : A, ENNReal.ofReal (mn d x - x.val d) ≤ ENNReal.ofReal (hi - lo) ∧
      ((∀ᵐ h : ℝ, h ∈ Ioo lo hi → ∃ d ∈ A, h ∈ Ioo (x.val d) (mn d x)) → ENNReal.ofReal (hi - lo) = ∑' d : A, ENNReal.ofReal (mn d x - x.val d)) := by
  have : Countable A := hc
  have e : ∑' d : A, ENNReal.ofReal (mn d x - x.val d) = volume (⋃ d : A, Ioo (x.val d) (mn d x)) := by
    rw [measure_iUnion ?_ fun _ => measurableSet_Ioo]
    · exact tsum_congr fun d => Real.volume_Ioo.symm
    · intro d d' hne
      refine Set.disjoint_left.2 fun h h1 h2 => ?_
      rcases lt_or_gt_of_ne (Subtype.coe_injective.ne hne) with hl | hl
      · linarith [h1.1, h2.2, D_order (hA d.2) (hA d'.2) hl]
      · linarith [h2.1, h1.2, D_order (hA d'.2) (hA d.2) hl]
  rw [e, ← Real.volume_Ioo]
  refine ⟨measure_mono (iUnion_subset fun d => Ioo_subset_Ioo (hin d d.2).1 (hin d d.2).2), fun hcov => ?_⟩
  refine le_antisymm (measure_mono_ae ?_) (measure_mono (iUnion_subset fun d => Ioo_subset_Ioo (hin d d.2).1 (hin d d.2).2))
  filter_upwards [hcov] with h hh h1
  obtain ⟨d, hd, hd'⟩ := hh h1
  exact mem_iUnion.2 ⟨⟨d, hd⟩, hd'⟩

/-- Times. -/
lemma sum_times {A : Set ℝ≥0} (hA : A ⊆ D x) (hx : ∀ d ∈ A, At d x (gm d x)) (hc : A.Countable) (T : ℝ≥0)
    (hin : ∀ d ∈ A, d ≤ T) : ∑' d : A, ((d.1 - gm d x : ℝ≥0) : ℝ≥0∞) ≤ T ∧
      ((∀ᵐ t ∂leb, t ∈ Ioo 0 T → ∃ d ∈ A, t ∈ Ioo (gm d x) d) → (T : ℝ≥0∞) = ∑' d : A, ((d.1 - gm d x : ℝ≥0) : ℝ≥0∞)) := by
  have : Countable A := hc
  have hd0 : ∀ d d' : A, d.1 < d'.1 → Disjoint (Ioc (gm d x) d.1) (Ioc (gm d' x) d'.1) := fun d d' hl =>
    Set.disjoint_left.2 fun h h1 h2 => absurd (h1.2.trans (D_start (hA d.2) (hA d'.2) hl (hx d' d'.2))) (not_le.2 h2.1)
  have e : ∑' d : A, ((d.1 - gm d x : ℝ≥0) : ℝ≥0∞) = leb (⋃ d : A, Ioc (gm d x) d.1) := by
    rw [measure_iUnion ?_ fun _ => measurableSet_Ioc]
    · exact tsum_congr fun d => (MoT.Pf.S02_B3.leb_Ioc _ _).symm
    · intro d d' hne
      rcases lt_or_gt_of_ne (Subtype.coe_injective.ne hne) with hl | hl
      · exact hd0 d d' hl
      · exact (hd0 d' d hl).symm
  have eT : (T : ℝ≥0∞) = leb (Ioc 0 T) := by rw [MoT.Pf.S02_B3.leb_Ioc, tsub_zero]
  rw [e, eT]
  have hsub : (⋃ d : A, Ioc (gm d x) d.1) ⊆ Ioc 0 T := iUnion_subset fun d => Ioc_subset_Ioc zero_le (hin d d.2)
  refine ⟨measure_mono hsub, fun hcov => le_antisymm (measure_mono_ae ?_) (measure_mono hsub)⟩
  filter_upwards [hcov, measure_eq_zero_iff_ae_notMem.1 (MoT.Pf.S02_B3.leb_singleton T)] with h hh hT h1
  obtain ⟨d, hd, hd'⟩ := hh ⟨h1.1, lt_of_le_of_ne h1.2 fun e => hT e⟩
  exact mem_iUnion.2 ⟨⟨d, hd⟩, hd'.1, hd'.2.le⟩

lemma D_countable (hx : AD x) : (D x).Countable := by
  choose f hf using fun d : D x => en_ex hx d.2
  have hi : Function.Injective f := fun a b hab => Subtype.ext (Option.some_injective _ ((hf a).symm.trans (hab ▸ hf b)))
  exact hi.countable

/-! ## Almost all levels, almost all times -/

/-- Both covering properties before the time `s`. -/
def Cov (s : ℝ≥0) (w : SP) : Prop := (∀ᵐ h : ℝ, h ∈ Ioo (mn s w) (w.val 0) → ∃ d ∈ D w, d < s ∧ h ∈ Ioo (w.val d) (mn d w)) ∧
  ∀ᵐ t ∂leb, t ∈ Ioo 0 (gm s w) → ∃ d ∈ D w, d < s ∧ t ∈ Ioo (gm d w) d

lemma ae_cov (hμ : IsCauchySide μ) (hs : 0 < s) : ∀ᵐ w ∂μ, Cov s w := by
  have := hμ.prob
  have hen : ∀ {X : Type} [MeasurableSpace X] (R : X → SP → ℝ≥0 → Prop), MeasurableSet {q : (X × SP) × ℝ≥0 | R q.1.1 q.1.2 q.2} →
      MeasurableSet {q : X × SP | ∃ n, (en q.2 n).elim False (R q.1 q.2)} := by
    intro X _ R hR
    simp only [ofPred_exists]
    refine .iUnion fun n => ?_
    have h1 : Measurable fun q : X × SP => (en q.2 n).elim (0 : ℝ≥0∞) fun d => if R q.1 q.2 d then 1 else 0 :=
      measurable_elim ((measurable_pi_iff.1 meas_en n).comp measurable_snd) measurable_const (.ite hR measurable_const measurable_const)
    have e : {q : X × SP | (en q.2 n).elim False (R q.1 q.2)} =
        (fun q : X × SP => (en q.2 n).elim (0 : ℝ≥0∞) fun d => if R q.1 q.2 d then 1 else 0) ⁻¹' {1} := by
      ext q
      simp only [mem_ofPred_eq, mem_preimage, mem_singleton_iff]
      cases en q.2 n with
      | none => change False ↔ (0 : ℝ≥0∞) = 1; simp
      | some d => change R q.1 q.2 d ↔ (if R q.1 q.2 d then (1 : ℝ≥0∞) else 0) = 1; by_cases h : R q.1 q.2 d <;> simp [h]
    rw [e]; exact h1 (measurableSet_singleton _)
  have m2 : ∀ {X : Type} [MeasurableSpace X], Measurable fun q : (X × SP) × ℝ≥0 => q.1.2 := fun {X} _ => measurable_snd.comp measurable_fst
  have m1 : ∀ {X : Type} [MeasurableSpace X], Measurable fun q : (X × SP) × ℝ≥0 => q.1.1 := fun {X} _ => measurable_fst.comp measurable_fst
  have conv : ∀ {w : SP}, AD w → ∀ R : ℝ≥0 → Prop, (∃ n, (en w n).elim False R) ↔ ∃ d ∈ D w, R d := by
    intro w hw R
    constructor
    · rintro ⟨n, hn⟩
      cases h : en w n with
      | none => rw [h] at hn; exact hn.elim
      | some d => rw [h] at hn; exact ⟨d, (en_D h).1, hn⟩
    · rintro ⟨d, hd, hR⟩
      obtain ⟨n, hn⟩ := en_ex hw hd
      exact ⟨n, by rw [hn]; exact hR⟩
  refine Eventually.and ?_ ?_
  · have hS : MeasurableSet {q : ℝ × SP | q.1 ∈ Ioo (mn s q.2) (q.2.val 0) →
        ∃ n, (en q.2 n).elim False fun d => d < s ∧ q.1 ∈ Ioo (q.2.val d) (mn d q.2)} := by
      have h1 : MeasurableSet {q : ℝ × SP | q.1 ∈ Ioo (mn s q.2) (q.2.val 0)} :=
        (measurableSet_lt (meas_mn' measurable_const measurable_snd) measurable_fst).inter
          (measurableSet_lt measurable_fst (meas_val' measurable_const measurable_snd))
      have h2 := hen (X := ℝ) (fun h w d => d < s ∧ h ∈ Ioo (w.val d) (mn d w))
        ((measurableSet_lt measurable_snd measurable_const).inter ((measurableSet_lt (meas_val' measurable_snd m2) m1).inter
          (measurableSet_lt m1 (meas_mn' measurable_snd m2))))
      have e : {q : ℝ × SP | q.1 ∈ Ioo (mn s q.2) (q.2.val 0) → ∃ n, (en q.2 n).elim False fun d => d < s ∧ q.1 ∈ Ioo (q.2.val d) (mn d q.2)} =
          {q : ℝ × SP | q.1 ∈ Ioo (mn s q.2) (q.2.val 0)}ᶜ ∪ {q | ∃ n, (en q.2 n).elim False fun d => d < s ∧ q.1 ∈ Ioo (q.2.val d) (mn d q.2)} := by
        ext q; simp only [mem_union, mem_compl_iff, mem_ofPred_eq]; tauto
      rw [e]; exact h1.compl.union h2
    have h3 : ∀ᵐ h : ℝ, ∀ᵐ w ∂μ, h ∈ Ioo (mn s w) (w.val 0) → ∃ n, (en w n).elim False fun d => d < s ∧ h ∈ Ioo (w.val d) (mn d w) := by
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 (Real.volume_singleton (a := 0))] with h h0
      filter_upwards [avoid hμ (a := h) h0, ae_good hμ] with w hw hg hh
      obtain ⟨d, h1, h2, h3⟩ := level_mem hs hw hh.1 hh.2
      exact (conv hg.ad _).2 ⟨d, h1, h2, h3⟩
    have h4 := (Measure.ae_ae_comm hS).1 h3
    filter_upwards [h4, ae_good hμ] with w hw hg
    filter_upwards [hw] with h hh h1
    exact (conv hg.ad _).1 (hh h1)
  · have hS : MeasurableSet {q : ℝ≥0 × SP | q.1 ∈ Ioo 0 (gm s q.2) →
        ∃ n, (en q.2 n).elim False fun d => d < s ∧ q.1 ∈ Ioo (gm d q.2) d} := by
      have a1 : MeasurableSet {q : ℝ≥0 × SP | 0 < q.1} := measurableSet_lt measurable_const measurable_fst
      have a2 : MeasurableSet {q : ℝ≥0 × SP | q.1 < gm s q.2} := measurableSet_lt measurable_fst (meas_gm' measurable_const measurable_snd)
      have h1 : MeasurableSet {q : ℝ≥0 × SP | q.1 ∈ Ioo 0 (gm s q.2)} := a1.inter a2
      have b1 : MeasurableSet {q : (ℝ≥0 × SP) × ℝ≥0 | q.2 < s} := measurableSet_lt measurable_snd measurable_const
      have b2 : MeasurableSet {q : (ℝ≥0 × SP) × ℝ≥0 | gm q.2 q.1.2 < q.1.1} := measurableSet_lt (meas_gm' measurable_snd m2) m1
      have b3 : MeasurableSet {q : (ℝ≥0 × SP) × ℝ≥0 | q.1.1 < q.2} := measurableSet_lt m1 measurable_snd
      have h2 := hen (X := ℝ≥0) (fun h w d => d < s ∧ h ∈ Ioo (gm d w) d) (b1.inter (b2.inter b3))
      have e : {q : ℝ≥0 × SP | q.1 ∈ Ioo 0 (gm s q.2) → ∃ n, (en q.2 n).elim False fun d => d < s ∧ q.1 ∈ Ioo (gm d q.2) d} =
          {q : ℝ≥0 × SP | q.1 ∈ Ioo 0 (gm s q.2)}ᶜ ∪ {q | ∃ n, (en q.2 n).elim False fun d => d < s ∧ q.1 ∈ Ioo (gm d q.2) d} := by
        ext q; simp only [mem_union, mem_compl_iff, mem_ofPred_eq]; tauto
      rw [e]; exact h1.compl.union h2
    have h3 : ∀ᵐ t ∂leb, ∀ᵐ w ∂μ, t ∈ Ioo 0 (gm s w) → ∃ n, (en w n).elim False fun d => d < s ∧ t ∈ Ioo (gm d w) d := by
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 (MoT.Pf.S02_B3.leb_singleton 0)] with t h0
      filter_upwards [no_loc hμ (pos_iff_ne_zero.2 h0), ae_fix hμ hs] with w hw hf hh
      obtain ⟨g, hg⟩ := hf.at hs
      rw [hg.gm_eq] at hh
      obtain ⟨d, h1, h2, h3⟩ := time_mem hf.good.ad hf.good.link hg hh.1 hh.2 hw
      exact (conv hf.good.ad _).2 ⟨d, h1, h2, h3⟩
    have h4 := (Measure.ae_ae_comm hS).1 h3
    filter_upwards [h4, ae_good hμ] with w hw hg
    filter_upwards [hw] with h hh h1
    exact (conv hg.ad _).1 (hh h1)

end CriticalFK.P456
