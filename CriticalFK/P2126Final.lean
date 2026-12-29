import CriticalFK.P2126Pools
import CriticalFK.P2126Plan
import CriticalFK.P2121
import CriticalFK.P2122
import CriticalFK.P2123
import CriticalFK.P2166
import CriticalFK.P2167
import CriticalFK.P2168

/-! P2126: **`P1192.Gap8`**, the joint limit law of the labels of all living pools and of the directions of all entries, given one key. All
pieces are proved; the law at every size is the corrected one (`P2164.Gap1_repaired`). -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical ENNReal BoundedContinuousFunction
namespace CriticalFK.P2126
open I01 P564 P1192 P1893

theorem Gap8_of (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) (h16 : CriticalFK.I01.L7_16_actual)
    (hcomplete : CriticalFK.I01.CompletionLimitExists) : CriticalFK.P1192.Gap8 := by
  have B : BorelReads := ⟨P551.BlockReadoutBorel_of, P551.ChartCutBorel_of, P551.ChartMarkingFinite_of⟩
  have hcb := P551.ChartCutBorel_of
  intro Ω _ p F L h c hc bound
  by_cases h0 : limitChartMeasure p c bound = 0
  · exact ⟨∅,by rw [h0, Measure.map_zero]; exact ae_zero.symm ▸ mem_bot,fun s hs => absurd hs (notMem_empty s)⟩
  have hS : Started c := P2166.Gap3_of h1 h3 Ω p F L h c hc bound h0
  obtain ⟨x₀,P₀,m₀,H⟩ := P2122.good_chart h1 h3 h.1 c bound h0
  obtain ⟨s1,a1,b1⟩ := P2120.Gap1_of Ω p F L h c hc bound
  obtain ⟨s2,a2,b2⟩ := roots_converge B Ω p F L h c hc bound
  obtain ⟨s3,a3,b3⟩ := P2121.Gap3_of h1 h3 h16 hcomplete Ω p F L h c hc bound
  obtain ⟨s4,a4,b4⟩ := P2122.Gap4_of h1 h3 Ω p F L h c hc bound
  obtain ⟨s5,a5,b5⟩ := P2123.Gap5_of h1 h3 Ω p F L h c hc bound
  obtain ⟨s6,a6,b6⟩ := P2167.Gap4_of h1 h3 Ω p F L h c hc bound
  obtain ⟨s7,a7,b7⟩ := P2168.Gap5_of h1 h3 Ω p F L h c hc bound
  have a8 := mass_ae h hc hS B bound
  have a9 := places_apart h hc B bound
  have a10 := usable_surely h1 h3 h16 hcomplete h hc B bound
  have a11 := generic_ae h16 hcomplete P551.BlockReadoutBorel_of h hc bound
  refine ⟨_,(((((((((a1.and a2).and a3).and a4).and a5).and a6).and a7).and a8).and a9).and a10).and a11,?_⟩
  rintro s ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨c1,c2⟩,c3⟩,c4⟩,c5⟩,c6⟩,c7⟩,c8⟩,c9⟩,c10⟩,c11⟩
  by_cases hk : ∃ κ, AlongKeys p c bound s κ
  swap
  · exact pool_law_empty h hcb hk
  have hst := starts_converge (b2 s c2 [] (.inl rfl)) (b2 s c2 [0] (.inr rfl)) (b3 s c3) (b4 s c4) (b5 s c5).1
  have hbirth : BirthsConverge p c bound s := births_converge hS hst
  have hall : ∀ a, ∃ g, a ∈ chartCallers c → PointLimit p c bound s (birthPoint a) g := fun a => by
    by_cases ha : a ∈ chartCallers c
    · obtain ⟨g,hg⟩ := hbirth a ha; exact ⟨g,fun _ => hg⟩
    · exact ⟨noFrame,fun h => absurd h ha⟩
  choose g hg using hall
  obtain ⟨d1,d2⟩ := b7 s c7 (b1 s c1)
  choose shape hshape using coins_fixed ⟨_,_,_,H.real⟩ (b6 s c6 (b3 s c3)) d1 d2
  -- the site
  let A : Finset S12.Address := (chart_finite c).toFinset.filter fun a => PoolLives p c bound s a
  have hA : ∀ a, a ∈ A ↔ PoolLives p c bound s a := fun a => by
    simp only [A, Finset.mem_filter, Finite.mem_toFinset]
    exact ⟨fun h => h.2,fun h => ⟨h.1,h⟩⟩
  obtain ⟨V,hV⟩ := (𝓝 s).exists_antitone_basis
  obtain ⟨ε,e1,e2⟩ := close_surely h hc B hg
  have hlim : Tendsto p.scale atTop atTop := h.1.1.1
  obtain ⟨n,hn⟩ := eventually_atTop.1 (hlim.eventually_gt_atTop 1)
  have D : Site c s g ε (fun j => p.scale (max n j)) A V := {
    sep := hc
    start := hS
    chart := ⟨_,_,_,H⟩
    one := fun j => hn _ (le_max_left _ _)
    large := hlim.comp (tendsto_atTop_mono (fun j => le_max_right n j) tendsto_id)
    typ := c11
    pos := e1
    named := fun a ha => ((hA a).1 ha).1
    pools := fun a ha => (hA _).2 (hg a ha).2.1.2.1
    wide := fun a ha => width_pos hg ha
    arc := fun a ha => ⟨(hg a ha).2.1.1.1,(hg a ha).2.1.1.2.1,(hg a ha).2.1.1.2.2.1⟩
    basis := hV }
  obtain ⟨Λ,hΛ⟩ := free_limit h B ((eventually_ge_atTop n).mono fun j hj => by simp only [max_eq_right hj]) D hA hg e2 c10
    (c8 A fun a ha => ((hA a).1 ha).1) (c9 g hg) hk
  exact ⟨_,free_pool_law h hcb hΛ hshape⟩

end CriticalFK.P2126
#print axioms CriticalFK.P2126.Gap8_of
