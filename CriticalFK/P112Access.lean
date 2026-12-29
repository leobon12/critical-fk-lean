import CriticalFK.P112Basic

/-! P112: `S05.U4_5_access`, without hypotheses. The collar at a fresh contact
contains small connected neighbourhoods of the contact, so the inverse chart
has a limit along it. The rim without a fresh tip is connected, so the tip has
one access. -/
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint
open scoped ENNReal NNReal
namespace CriticalFK.P112
open CriticalFK.S05

theorem clamped_cont : Continuous clampedUnit := by
  unfold clampedUnit
  exact Continuous.subtype_mk (by fun_prop) _

section Contact
variable (H : FreshBoundaryContact)

/-- The past of the contact. -/
def past : Set ℂ := H.trace '' Icc 0 H.contact

theorem past_compact : IsCompact (past H) := isCompact_Icc.image H.trace.continuous

theorem arc_off {u : unitInterval} (hu : 0 < u) : H.arc u ∉ past H := by
  rintro ⟨s, hs, e⟩
  rcases hs.2.eq_or_lt with h | h
  · rw [h, H.hit] at e
    exact hu.ne (H.arc_injective e)
  · exact disjoint_left.1 H.fresh ⟨s, ⟨hs.1, h⟩, rfl⟩ ⟨u, e.symm⟩

def gap (x : ℝ) : ℝ := Metric.infDist (H.arc (clampedUnit x)) (past H)

theorem gap_cont : Continuous (gap H) :=
  (Metric.continuous_infDist_pt _).comp (H.arc.continuous.comp clamped_cont)

theorem gap_pos {x : ℝ} (hx : 0 < x) : 0 < gap H x := by
  have hne : (past H).Nonempty := ⟨_, ⟨0, ⟨le_rfl, H.positive_time.le⟩, rfl⟩⟩
  refine ((past_compact H).isClosed.notMem_iff_infDist_pos hne).1 (arc_off H ?_)
  show (0 : ℝ) < max 0 (min 1 x)
  exact lt_max_of_lt_right (lt_min one_pos hx)

variable {U : Set ℂ} (hU : IsComp (IGBlueprint.D \ past H) U)
  {ε₀ : ℝ} (hε₀ : 0 < ε₀) (hcol : ∀ x : unitInterval, 0 < x.val → x.val < ε₀ →
      ∃ δ : ℝ, 0 < δ ∧ ∀ r ∈ Ioo (max 0 (1 - δ)) 1, (r : ℂ) * H.arc x ∈ U)
include hU hcol

theorem collar_mem {x r : ℝ} (hx : 0 < x) (hx1 : x < 1) (hxε : x < ε₀) (hr0 : 0 < r) (hr1 : r < 1)
    (hr : 1 - r < gap H x / 2) : (r : ℂ) * H.arc (clampedUnit x) ∈ U := by
  have hv : (clampedUnit x).val = x := by simp [clampedUnit, hx.le, hx1.le]
  obtain ⟨δ, hδ, h⟩ := hcol (clampedUnit x) (by rw [hv]; exact hx) (by rw [hv]; exact hxε)
  have hb : ‖H.arc (clampedUnit x)‖ = 1 := H.arc_boundary _
  have hg := gap_pos H hx
  set m : ℝ := max 0 (1 - gap H x / 2) with hm
  have hm1 : m < 1 := max_lt one_pos (by linarith)
  have hS : IsPreconnected ((fun s : ℝ => (s : ℂ) * H.arc (clampedUnit x)) '' Ioo m 1) :=
    isPreconnected_Ioo.image _ (by fun_prop : Continuous _).continuousOn
  have hsub : (fun s : ℝ => (s : ℂ) * H.arc (clampedUnit x)) '' Ioo m 1 ⊆ IGBlueprint.D \ past H := by
    rintro _ ⟨s, hs, rfl⟩
    have hs0 : 0 < s := (le_max_left _ _).trans_lt hs.1
    have hs2 : 1 - gap H x / 2 < s := (le_max_right _ _).trans_lt hs.1
    refine ⟨?_, fun hp => ?_⟩
    · show _ ∈ Metric.ball (0 : ℂ) 1
      simp only [mem_ball_zero_iff, norm_mul, hb, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hs0]
      exact hs.2
    · have h1 : gap H x ≤ dist (H.arc (clampedUnit x)) ((s : ℂ) * H.arc (clampedUnit x)) :=
        Metric.infDist_le_dist_of_mem hp
      have h2 : dist (H.arc (clampedUnit x)) ((s : ℂ) * H.arc (clampedUnit x)) = 1 - s := by
        rw [dist_eq_norm, show H.arc (clampedUnit x) - (s : ℂ) * H.arc (clampedUnit x) =
          ((1 - s : ℝ) : ℂ) * H.arc (clampedUnit x) by push_cast; ring, norm_mul, hb, mul_one,
          Complex.norm_real, Real.norm_of_nonneg (by linarith [hs.2])]
      linarith
  obtain ⟨s, hs1, hs2⟩ := exists_between (max_lt hm1 (max_lt one_pos (by linarith : 1 - δ < 1)))
  exact comp_max hU hS hsub ⟨s, ⟨(le_max_left _ _).trans_lt hs1, hs2⟩, rfl⟩
    (h s ⟨(le_max_right _ _).trans_lt hs1, hs2⟩)
    ⟨r, ⟨max_lt hr0 (by linarith), hr1⟩, rfl⟩

include hε₀ in
/-- Small connected neighbourhoods of the contact in the collar. -/
theorem collar_nhds {ε : ℝ} (hε : 0 < ε) : ∃ N : Set (ℝ × ℝ), N.Nonempty ∧ IsPreconnected N ∧
    N ⊆ contactCollar H U ∧ N ⊆ Metric.ball ((0 : ℝ), (1 : ℝ)) ε ∧
    N ∈ 𝓝[contactCollar H U] ((0 : ℝ), (1 : ℝ)) := by
  set e : ℝ := min ε (min ε₀ 1) with he
  have he0 : 0 < e := lt_min hε (lt_min hε₀ one_pos)
  have he1 : e ≤ ε := min_le_left _ _
  have he2 : e ≤ ε₀ := (min_le_right _ _).trans (min_le_left _ _)
  have he3 : e ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
  set m : ℝ → ℝ := fun x => max (1 - e) (1 - gap H x / 2) with hm
  have hmc : Continuous m := by have := gap_cont H; fun_prop
  have hm1 : ∀ x, 0 < x → m x < 1 := fun x hx => max_lt (by linarith) (by linarith [gap_pos H hx])
  set φ : ℝ × ℝ → ℝ × ℝ := fun z => (z.1, m z.1 + z.2 * (1 - m z.1)) with hφ
  have hN : ∀ z ∈ Ioo 0 e ×ˢ Ioo (0 : ℝ) 1, (φ z).1 ∈ Ioo 0 e ∧ m (φ z).1 < (φ z).2 ∧ (φ z).2 < 1 := by
    rintro ⟨x, t⟩ ⟨hx, ht⟩
    have := hm1 x hx.1
    refine ⟨hx, ?_, ?_⟩ <;> simp only [hφ] <;> nlinarith [ht.1, ht.2]
  refine ⟨φ '' (Ioo 0 e ×ˢ Ioo (0 : ℝ) 1), ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨_, ⟨(e / 2, 1 / 2), ⟨⟨by positivity, by linarith⟩, by norm_num, by norm_num⟩, rfl⟩⟩
  · exact (isPreconnected_Ioo.prod isPreconnected_Ioo).image _
      (by fun_prop : Continuous φ).continuousOn
  · rintro _ ⟨z, hz, rfl⟩
    obtain ⟨h1, h2, h3⟩ := hN z hz
    have h4 : 1 - e < (φ z).2 := (le_max_left _ _).trans_lt h2
    have h5 : 1 - gap H (φ z).1 / 2 < (φ z).2 := (le_max_right _ _).trans_lt h2
    refine ⟨⟨h1.1, h1.2.trans_le he3⟩, ⟨by linarith, h3⟩, ?_, ?_⟩
    · change _ < gap H (φ z).1 / 2; linarith
    · exact collar_mem H hU hcol h1.1 (h1.2.trans_le he3) (h1.2.trans_le he2) (by linarith) h3
        (by linarith)
  · rintro _ ⟨z, hz, rfl⟩
    obtain ⟨h1, h2, h3⟩ := hN z hz
    have h4 : 1 - e < (φ z).2 := (le_max_left _ _).trans_lt h2
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, sub_zero]
    exact ⟨by rw [abs_of_pos h1.1]; linarith [h1.2], by rw [abs_lt]; constructor <;> linarith⟩
  · refine mem_nhdsWithin.2 ⟨Metric.ball (0, 1) e, Metric.isOpen_ball, Metric.mem_ball_self he0, ?_⟩
    rintro ⟨x, r⟩ ⟨hb, hx, hr, hg, -⟩
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, sub_zero, abs_lt,
      abs_lt] at hb
    change x ∈ Ioo 0 1 at hx
    change r ∈ Ioo 0 1 at hr
    change 1 - r < gap H x / 2 at hg
    simp only at hb
    have hmr : m x < r := max_lt (by linarith) (by linarith)
    have hd : 0 < 1 - m x := by linarith [hm1 x hx.1]
    refine ⟨(x, (r - m x) / (1 - m x)), ⟨⟨hx.1, by linarith⟩, ?_, ?_⟩, ?_⟩
    · exact div_pos (by linarith) hd
    · show (r - m x) / (1 - m x) < 1
      rw [div_lt_one hd]; linarith [hr.2]
    · simp only [hφ]
      rw [div_mul_cancel₀ _ hd.ne']; ring_nf

end Contact

theorem contact_access (H : FreshBoundaryContact) {U : Set ℂ}
    (hU : IsComp (IGBlueprint.D \ past H) U)
    (hcol : ∃ ε : ℝ, 0 < ε ∧ ∀ x : unitInterval, 0 < x.val → x.val < ε →
      ∃ δ : ℝ, 0 < δ ∧ ∀ r ∈ Ioo (max 0 (1 - δ)) 1, (r : ℂ) * H.arc x ∈ U)
    {f : ℂ → ℂ} (hf : IsComponentChart U f) (h : Cht U (radialExtension f)) :
    (𝓝[contactCollar H U] ((0 : ℝ), (1 : ℝ))).NeBot ∧
      ∃! p, freshAccess H U f p ∧ radialExtension f p = H.trace H.contact := by
  obtain ⟨ε₀, hε₀, hcol⟩ := hcol
  have hNB : (𝓝[contactCollar H U] ((0 : ℝ), (1 : ℝ))).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨N, ⟨z, hz⟩, -, h1, h2, -⟩ := collar_nhds H hU hε₀ hcol hε
    exact ⟨z, h1 hz, by rw [dist_comm]; exact h2 hz⟩
  refine ⟨hNB, ?_⟩
  set q : ℝ × ℝ → ℂ := fun z => (z.2 : ℂ) * H.arc (clampedUnit z.1) with hq
  have hqc : Continuous q := (Complex.continuous_ofReal.comp continuous_snd).mul
    (H.arc.continuous.comp (clamped_cont.comp continuous_fst))
  have hq0 : q (0, 1) = H.trace H.contact := by
    have : clampedUnit 0 = 0 := Subtype.ext (by simp [clampedUnit])
    simp [hq, this, H.hit]
  have hself : ∀ᶠ z in 𝓝[contactCollar H U] ((0 : ℝ), (1 : ℝ)), z ∈ contactCollar H U :=
    self_mem_nhdsWithin
  have hA : ∀ P : ℝ × ℝ → Prop, (∀ᶠ z in 𝓝[contactCollar H U] ((0 : ℝ), (1 : ℝ)), P z) →
      ∃ N ∈ 𝓝[contactCollar H U] ((0 : ℝ), (1 : ℝ)), IsPreconnected N ∧ N ⊆ contactCollar H U ∧
        ∀ z ∈ N, P z := by
    intro P hP
    obtain ⟨V, hV, hz, hVP⟩ := mem_nhdsWithin.1 hP
    obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hV _ hz
    obtain ⟨N, -, h0, h1, h2, h3⟩ := collar_nhds H hU hε₀ hcol hε
    exact ⟨N, h3, h0, h1, fun z hz => hVP ⟨hb (h2 hz), h1 hz⟩⟩
  have hB : ∀ᶠ z in 𝓝[contactCollar H U] ((0 : ℝ), (1 : ℝ)),
      inverseChart f (q z) ∈ closure IGBlueprint.D := by
    filter_upwards [hself] with z hz
    exact subset_closure (inv_spec hf hz.2.2.2).1
  have hC : Tendsto (fun z => radialExtension f (inverseChart f (q z)))
      (𝓝[contactCollar H U] ((0 : ℝ), (1 : ℝ))) (𝓝 (H.trace H.contact)) := by
    have h1 : Tendsto q (𝓝[contactCollar H U] ((0 : ℝ), (1 : ℝ))) (𝓝 (H.trace H.contact)) :=
      hq0 ▸ (hqc.tendsto _).mono_left nhdsWithin_le_nhds
    refine h1.congr' ?_
    filter_upwards [hself] with z hz
    obtain ⟨h2, h3⟩ := inv_spec hf hz.2.2.2
    rw [radial_ball f h2, h3]
  have hG : ContinuousOn (fun z => inverseChart f (q z)) (contactCollar H U) :=
    (inv_cont hf).comp hqc.continuousOn fun z hz => hz.2.2.2
  obtain ⟨c, hc, e, hlim⟩ := Lib.N64_8Fin.lim_ex h.contD h.diff h.bij.injOn hG hA hB hC
  have hcU : radialExtension f c ∉ U := by
    rw [e]
    exact fun k => (comp_sub hU k).2 ⟨_, ⟨H.positive_time.le, le_rfl⟩, rfl⟩
  have hc1 : ‖c‖ = 1 := by
    rw [closureD] at hc
    refine le_antisymm (by simpa using hc) (not_lt.1 fun k => hcU ?_)
    exact h.bij.mapsTo (by simpa using k)
  refine ⟨c, ⟨⟨hc1, hlim⟩, e⟩, ?_⟩
  rintro p ⟨⟨-, hp⟩, -⟩
  exact tendsto_nhds_unique hp hlim

theorem contact_path (H : FreshBoundaryContact) :
    ∃ η : C(unitInterval, ℂ), range η = past H := by
  refine ⟨H.trace.comp ⟨fun u => u * H.contact, by fun_prop⟩, ?_⟩
  ext z
  constructor
  · rintro ⟨u, rfl⟩
    exact ⟨u * H.contact, ⟨zero_le, mul_le_of_le_one_left zero_le u.2.2⟩, rfl⟩
  · rintro ⟨s, hs, rfl⟩
    have hc : (0 : ℝ) < H.contact := H.positive_time
    refine ⟨⟨s / H.contact, div_nonneg s.2.1 hc.le, (div_le_one hc).2 hs.2⟩, ?_⟩
    show H.trace _ = _
    congr 1
    exact Subtype.ext (div_mul_cancel₀ _ hc.ne')

theorem tip_access (η : C(unitInterval, ℂ)) (h0 : η 0 ∈ S04.boundaryCircle)
    (h1 : η 1 ∈ IGBlueprint.D) (hfr : ∀ u, u < 1 → η u ≠ η 1) {U : Set ℂ}
    (hU : IsComp (IGBlueprint.D \ range η) U) (hin : η 1 ∈ frontier U) {F : ℂ → ℂ} (h : Cht U F) :
    ∃! p, p ∈ S04.boundaryCircle ∧ F p = η 1 := by
  rw [h.uo.frontier_eq] at hin
  obtain ⟨p, hp, e⟩ := h.lift hin.1 hin.2
  refine ⟨p, ⟨hp, e⟩, fun q hq => ?_⟩
  refine h.one (isCompact_range η.continuous) hU (P := η 1) ?_ hq.1 hp hq.2 e
  have h1' : ‖η 1‖ < 1 := mem_ball_zero_iff.1 h1
  have hset : rim (range η) \ {η 1} = Metric.sphere 0 1 ∪ η '' Iio 1 := by
    ext z
    constructor
    · rintro ⟨hz | ⟨u, rfl⟩, hne⟩
      · exact Or.inl hz
      · exact Or.inr ⟨u, lt_of_le_of_ne u.2.2 fun k => hne (by exact congrArg η (Subtype.ext k)), rfl⟩
    · rintro (hz | ⟨u, hu, rfl⟩)
      · refine ⟨Or.inl hz, fun k => h1'.ne ?_⟩
        rw [← mem_singleton_iff.1 k]; simpa using hz
      · exact ⟨Or.inr ⟨u, rfl⟩, hfr u hu⟩
  rw [hset]
  refine IsPreconnected.union (η 0) (mem_sphere_zero_iff_norm.2 h0)
    ⟨0, (zero_lt_one : (0 : unitInterval) < 1), rfl⟩ ?_ ?_
  · exact isPreconnected_sphere (by simp) _ _
  · exact isPreconnected_Iio.image _ η.continuous.continuousOn

/-- **U4.5-access**, no hypotheses. -/
theorem U4_5_access_of : CriticalFK.S05.U4_5_access := by
  refine ⟨fun H U hU hcol f hf => ?_, fun η h0 h1 _ hfr U hU hin f hf => ?_, ?_⟩
  · obtain ⟨η, hη⟩ := contact_path H
    obtain ⟨hc, hi⟩ := P103.chart_closure η (hη ▸ hU) hf
    exact contact_access H hU hcol hf (cht_of hf hc hi)
  · obtain ⟨hc, hi⟩ := P103.chart_closure η hU hf
    exact tip_access η h0 h1 hfr hU hin (cht_of hf hc hi)
  · rintro U f hf hc a b hab - ⟨p, hp⟩
    have hpi := Real.two_pi_pos
    obtain ⟨t, ht, hne⟩ := Lib.N64_8Fin.arc_free (closureD ▸ hc) (hf.1.congr (radial_ball f))
      (hf.2.congr (radial_ball f).symm).injOn (mul_lt_mul_of_pos_left hab hpi) p
    refine hne ?_
    have := hp (t / (2 * Real.pi)) ⟨by rw [lt_div_iff₀ hpi]; linarith [ht.1],
      by rw [div_lt_iff₀ hpi]; linarith [ht.2]⟩
    rwa [S04.circleFrom, one_mul, mul_div_cancel₀ _ hpi.ne'] at this

end CriticalFK.P112

