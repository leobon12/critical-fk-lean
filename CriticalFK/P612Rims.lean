import CriticalFK.P612Charts
import CriticalFK.P615Inner

/-! P612: a cut at a fixed loop root is unique in the punctured disk. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric IGBlueprint MoT
open scoped Classical
namespace CriticalFK.P612
open S49 ST3

theorem inner_edge_closure {r : ℝ} (hr : 0 < r) (hr1 : r < 1)
    {q : ℂ} (hq : ‖q‖ = r) : q ∈ closure (ring r) := by
  have hc : Continuous fun t : ℝ => ((1 + t : ℝ) : ℂ) * q := by fun_prop
  have ht := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  simp only [add_zero, Complex.ofReal_one, one_mul] at ht
  refine mem_closure_of_tendsto ht ?_
  filter_upwards [Ioo_mem_nhdsGT (div_pos (sub_pos.2 hr1) hr)] with t ht
  have hn : ‖((1 + t : ℝ) : ℂ) * q‖ = (1 + t) * r := by
    rw [norm_mul, hq, Complex.norm_real, Real.norm_of_nonneg (by linarith [ht.1])]
  have htr : t * r < 1 - r := (lt_div_iff₀ hr).1 ht.2
  constructor <;> rw [hn] <;> nlinarith [ht.1]

theorem full_outer_inj {r : ℝ} {L : Loop} {p : ℂ} {a : ℂ → ℂ}
    (hsub : L.trace ⊆ pt '' points pWin)
    (H : P615.FullChart r (outside pWin L) (flat L.trace) p a) :
    InjOn a (P615.cring r) := by
  have hn : ∀ z ∈ ring r ∪ S04.boundaryCircle, ‖a z‖ < 1 := by
    rintro z (hz | hz)
    · have hm : a z ∈ outside pWin L := H.image ▸ mem_image_of_mem a hz
      have := hm.1
      rw [P615.points_ringWin] at this
      exact this.2
    · have hm : a z ∈ flat L.trace := H.edge ▸ mem_image_of_mem a hz
      obtain ⟨w, hw, he⟩ := hsub hm
      have he' : w = a z := OnePoint.coe_injective he
      rw [he', P615.points_ringWin] at hw
      exact hw.2
  have hc : ∀ z ∈ P615.cring r,
      z ∈ sphere (0 : ℂ) r ∨ z ∈ ring r ∪ S04.boundaryCircle := by
    intro z hz
    rcases eq_or_lt_of_le hz.1 with he | he
    · exact Or.inl (by simpa using he.symm)
    · exact Or.inr ((P615.mem_edge H.radius.2).2 ⟨he, hz.2⟩)
  intro z hz w hw he
  rcases hc z hz with hz | hz <;> rcases hc w hw with hw | hw
  · exact H.low.injOn hz hw he
  · have hz1 : ‖a z‖ = 1 := by simpa using H.low.mapsTo hz
    have hw1 := hn w hw
    rw [← he, hz1] at hw1
    exact (lt_irrefl 1 hw1).elim
  · have hw1 : ‖a w‖ = 1 := by simpa using H.low.mapsTo hw
    have hz1 := hn z hz
    rw [he, hw1] at hz1
    exact (lt_irrefl 1 hz1).elim
  · exact H.inj hz hw he

theorem rim_unique {h : PField} {Γ : LoopCollection} {L : Loop} {p : ℂ}
    {O O' : Rim} {I I' : Core}
    (H : LoopHole pWin (pt 1) h Γ L p O I)
    (H' : LoopHole pWin (pt 1) h Γ L p O' I') : O = O' := by
  obtain ⟨a, ha, hlim, hfields, hloops, -⟩ := H.outer
  obtain ⟨b, hb, hlim', hfields', hloops', -⟩ := H'.outer
  have hp : p ∈ flat L.trace := by
    rw [← ha.edge, ← ha.root]
    exact mem_image_of_mem a (by show ‖(1 : ℂ)‖ = 1; simp)
  obtain ⟨r, c, hc⟩ := P615.exists_outer H.simple H.sub H.around hp
  have hci := full_outer_inj H.sub hc
  obtain ⟨hra, hea⟩ := P615.chart_unique hc.toRingChart hc.full hci ha
  obtain ⟨hrb, heb⟩ := P615.chart_unique hc.toRingChart hc.full hci hb
  have qlim (q : ℂ) (f : ℂ → ℂ) (hn : ‖q‖ = r)
      (he : EqOn f c (ring ‖q‖ ∪ S04.boundaryCircle))
      (hl : Tendsto (fun u => pt (f u)) (𝓝[ring ‖q‖] q) (𝓝 (pt 1))) : c q = 1 := by
    have hq : q ∈ P615.cring r := ⟨hn.ge, hn.le.trans hc.radius.2.le⟩
    haveI : (𝓝[ring ‖q‖] q).NeBot := by
      rw [hn]
      exact mem_closure_iff_nhdsWithin_neBot.1 (inner_edge_closure hc.pos hc.radius.2 hn)
    have hct : Tendsto c (𝓝[ring ‖q‖] q) (𝓝 (c q)) := by
      exact (hc.full q hq).mono (by
        intro z hz; rw [hn] at hz; exact ⟨hz.1.le, hz.2.le⟩)
    have hpt := (OnePoint.continuous_coe.tendsto (c q)).comp hct
    apply OnePoint.coe_injective
    exact tendsto_nhds_unique hpt (hl.congr' (by
      filter_upwards [self_mem_nhdsWithin] with z hz
      exact congrArg pt (he (Or.inl hz))))
  have hq : O.1 = O'.1 := hci
    ⟨hra.ge, hra.le.trans hc.radius.2.le⟩
    ⟨hrb.ge, hrb.le.trans hc.radius.2.le⟩
    ((qlim O.1 a hra hea hlim).trans (qlim O'.1 b hrb heb hlim').symm)
  have he : EqOn a b (ring ‖O.1‖ ∪ S04.boundaryCircle) := by
    rw [← hq] at heb
    exact hea.trans heb.symm
  apply Prod.ext hq
  apply Prod.ext
  · rw [hfields, hfields', ← hq]
    funext n
    unfold rimFields
    split_ifs with hn
    · apply S03S2.chg_congr'
      rw [P615.points_ringWin]
      intro z hz
      exact he (Or.inl ⟨hn.trans_lt hz.1, hz.2⟩)
    · rfl
  · rw [← hq] at hloops' hb
    exact loopsBy_unique (atInfinity_injOn (hb.inj.mono subset_union_left))
      (loopsBy_congr (atInfinity_eqOn (he.mono subset_union_left)) hloops) hloops'

theorem cut_unique_at_root {h : PField} {Γ : LoopCollection} {L : Loop} {p : ℂ}
    {O O' : Rim} {I I' : Core}
    (H : LoopHole pWin (pt 1) h Γ L p O I)
    (H' : LoopHole pWin (pt 1) h Γ L p O' I') : (O, I) = (O', I') :=
  Prod.ext (rim_unique H H') (core_unique H H')

end CriticalFK.P612
