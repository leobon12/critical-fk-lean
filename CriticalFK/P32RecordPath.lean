import CriticalFK.P32NoJumpMin
import CriticalFK.P32Definitions

/-! Compact minima and closed record sets for paths with two-sided jumps. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical
namespace CriticalFK.P32.RecordPath
open MoT.Lev

structure Good (x : ℝ≥0 → ℝ) : Prop where
  cadlag : IsCadlag x
  noLeftMin : ∀ s r : ℝ≥0, s < r → ∀ L : ℝ,
    Tendsto x (𝓝[<] r) (𝓝 L) → x r ≠ L → ∃ w ∈ Ioo s r, x w < L

variable {x : ℝ≥0 → ℝ}

lemma Good.right (h : Good x) (r : ℝ≥0) : ContinuousWithinAt x (Ici r) r :=
  continuousWithinAt_Ioi_iff_Ici.1 (h.cadlag.isRightContinuous r)

lemma Good.attains (h : Good x) {s t : ℝ≥0} (hst : s ≤ t) :
    ∃ u ∈ Icc s t, ∀ r ∈ Icc s t, x u ≤ x r := by
  have hb := MoT.Pf.S27_F3.bddBelow_cadlag h.cadlag s t
  have hne : (x '' Icc s t).Nonempty := (nonempty_Icc.2 hst).image x
  obtain ⟨v, -, hvl, hv⟩ := exists_seq_tendsto_sInf hne hb
  choose u hu heu using hv
  obtain ⟨r, hr, φ, hφ, hlim⟩ := isCompact_Icc.tendsto_subseq hu
  have hval : Tendsto (fun n => x (u (φ n))) atTop (𝓝 (sInf (x '' Icc s t))) := by
    simpa only [heu, Function.comp_def] using hvl.comp hφ.tendsto_atTop
  have he : x r = sInf (x '' Icc s t) := by
    by_cases hh : ∀ᶠ n in atTop, r ≤ u (φ n)
    · exact tendsto_nhds_unique ((h.right r).tendsto.comp
        (tendsto_nhdsWithin_iff.2 ⟨hlim, hh⟩)) hval
    · have hf : ∃ᶠ n in atTop, u (φ n) < r := by simpa only [Filter.Frequently, not_lt] using hh
      obtain ⟨ψ, hψ, hp⟩ := exists_seq_forall_of_frequently hf
      have hl := h.cadlag.tendsto_nhdsLT_leftLim r
      have heL : Function.leftLim x r = sInf (x '' Icc s t) :=
        tendsto_nhds_unique (hl.comp (tendsto_nhdsWithin_iff.2
          ⟨hlim.comp hψ, .of_forall hp⟩)) (hval.comp hψ)
      by_contra hne'
      have hsr : s < r := (hu (φ (ψ 0))).1.trans_lt (hp 0)
      obtain ⟨w, hw, hwx⟩ := h.noLeftMin s r hsr _ (heL ▸ hl) hne'
      exact (not_lt_of_ge (csInf_le hb ⟨w, ⟨hw.1.le, hw.2.le.trans hr.2⟩, rfl⟩)) hwx
  refine ⟨r, hr, fun u hu => ?_⟩
  rw [he]
  exact csInf_le hb ⟨u, hu, rfl⟩

lemma mem_infSet_iff (hx : IsCadlag x) (t : ℝ≥0) :
    t ∈ infSet x ↔ ∀ u ≤ t, x t ≤ x u := by
  have hb := MoT.Pf.S27_F3.bddBelow_cadlag hx 0 t
  constructor
  · intro ht u hu
    rw [show x t = infOn x 0 t from ht]
    exact csInf_le hb ⟨u, ⟨zero_le, hu⟩, rfl⟩
  · intro ht
    refine le_antisymm (le_csInf ⟨x t, t, ⟨zero_le, le_rfl⟩, rfl⟩ ?_)
      (csInf_le hb ⟨t, ⟨zero_le, le_rfl⟩, rfl⟩)
    rintro _ ⟨u, hu, rfl⟩
    exact ht u hu.2

lemma Good.mem_iff (h : Good x) (t : ℝ≥0) : t ∈ infSet x ↔ ∀ u ≤ t, x t ≤ x u :=
  mem_infSet_iff h.cadlag t

lemma Good.zero_mem (h : Good x) : (0 : ℝ≥0) ∈ infSet x :=
  (h.mem_iff 0).2 fun u hu => by rw [nonpos_iff_eq_zero.1 hu]

lemma Good.isClosed (h : Good x) : IsClosed (infSet x) := by
  refine isClosed_of_closure_subset fun r hr => ?_
  obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.1 hr
  by_cases hh : ∀ᶠ n in atTop, r ≤ u n
  · have hval := (h.right r).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hlim, hh⟩)
    refine (h.mem_iff r).2 fun v hv => le_of_tendsto hval ?_
    filter_upwards [hh] with n hn
    exact (h.mem_iff (u n)).1 (hu n) v (hv.trans hn)
  · have hf : ∃ᶠ n in atTop, u n < r := by simpa only [Filter.Frequently, not_lt] using hh
    obtain ⟨ψ, hψ, hp⟩ := exists_seq_forall_of_frequently hf
    have hl := h.cadlag.tendsto_nhdsLT_leftLim r
    have hval := hl.comp (tendsto_nhdsWithin_iff.2 ⟨hlim.comp hψ, .of_forall hp⟩)
    have hmin : ∀ v < r, Function.leftLim x r ≤ x v := by
      intro v hv
      refine le_of_tendsto hval ?_
      filter_upwards [(hlim.comp hψ).eventually (lt_mem_nhds hv)] with n hn
      exact (h.mem_iff (u (ψ n))).1 (hu (ψ n)) v hn.le
    have he : x r = Function.leftLim x r := by
      by_contra hne
      have hr0 : 0 < r := zero_le.trans_lt (hp 0)
      obtain ⟨w, hw, hx⟩ := h.noLeftMin 0 r hr0 _ hl hne
      exact (not_lt_of_ge (hmin w hw.2)) hx
    refine (h.mem_iff r).2 fun v hv => ?_
    rcases hv.eq_or_lt with rfl | hv
    · exact le_rfl
    · rw [he]
      exact hmin v hv

lemma Good.recordTimes_eq (h : Good x) : recordTimes x = infSet x := by
  have he : {t | ∀ u ≤ t, x t ≤ x u} = infSet x := by
    ext t
    exact (h.mem_iff t).symm
  rw [recordTimes, he, h.isClosed.closure_eq]

lemma Good.unbounded (h : Good x) (hb : ¬ BddBelow (range x)) : ¬ BddAbove (infSet x) := by
  rintro ⟨T, hT⟩
  obtain ⟨u, hu, hm⟩ := h.attains (zero_le : 0 ≤ T)
  obtain ⟨_, ⟨t, rfl⟩, ht⟩ := not_bddBelow_iff.1 hb (x u)
  obtain ⟨v, hv, hmv⟩ := h.attains (zero_le : 0 ≤ t)
  have hv' : v ∈ infSet x := (h.mem_iff v).2 fun r hr => hmv r ⟨zero_le, hr.trans hv.2⟩
  have h1 := hm v ⟨zero_le, hT hv'⟩
  have h2 := hmv t ⟨zero_le, le_rfl⟩
  linarith

lemma ae_good {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℝ≥0 → Ω → ℝ} (hX : IsLevy X P) (hm : ∀ t, Measurable (X t))
    (hLaw : ∀ t, HasLaw (X t) (cauchyMeasure 0 (F04.cauchyTimeScale t)) P) :
    ∀ᵐ ω ∂P, Good (path X ω) := by
  filter_upwards [hX.cadlag, CauchyRegularity.no_jump_from_local_minimum hX hm hLaw]
    with ω hc hh
  exact ⟨hc, hh⟩

#print axioms Good.attains
#print axioms Good.isClosed
#print axioms ae_good
end CriticalFK.P32.RecordPath
