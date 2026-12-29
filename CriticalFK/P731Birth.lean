import CriticalFK.P731Tour
import CriticalFK.P468TreeBirth

/-! The birth time of a domain, from the order in which its rim is completed. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P731
open S44 P468
open S05 hiding D
open P211 P212
open P114 (Ma)

theorem ma_frontier_pull {d : MarkedD} (hd : P112.Marks d) {V : Set ℂ} (hV : V ⊆ H)
    (hb : Bornology.IsBounded V) (hVo : IsOpen V) (ho : IsOpen (Ma d '' V)) {w : ℂ}
    (hw : w ∈ frontier (Ma d '' V)) (hD : w ∈ IGBlueprint.D) :
    ∃ z ∈ frontier V, z ∈ H ∧ Ma d z = w := by
  have hs : closure V ⊆ {z : ℂ | 0 ≤ z.im} :=
    closure_minimal (fun z hz => (show 0 < z.im from hV hz).le)
      (isClosed_le continuous_const Complex.continuous_im)
  have hc : ContinuousOn (Ma d) (closure V) :=
    fun z hz => (P114.ma_diff hd (hs hz)).continuousAt.continuousWithinAt
  have hi : closure (Ma d '' V) ⊆ Ma d '' closure V :=
    closure_minimal (image_mono subset_closure)
      (hb.isCompact_closure.image_of_continuousOn hc).isClosed
  obtain ⟨z, hz, rfl⟩ := hi (frontier_subset_closure hw)
  rw [ho.frontier_eq] at hw
  refine ⟨z, ?_, ?_, rfl⟩
  · rw [hVo.frontier_eq]
    exact ⟨hz, fun h => hw.2 (mem_image_of_mem _ h)⟩
  · have h0 : 0 ≤ z.im := hs hz
    refine lt_of_le_of_ne h0 fun h1 => ?_
    have he : z = ((z.re : ℝ) : ℂ) := Complex.ext rfl (by simp [← h1])
    have h2 := mem_ball_zero_iff.1 hD
    rw [he, P114.ma_real hd] at h2
    exact lt_irrefl _ h2

theorem ma_frontier_push {d : MarkedD} (hd : P112.Marks d) {V : Set ℂ} (hV : V ⊆ H)
    (hVo : IsOpen V) (ho : IsOpen (Ma d '' V)) {z : ℂ} (hz : z ∈ frontier V) (hzH : z ∈ H) :
    Ma d z ∈ frontier (Ma d '' V) := by
  have h0 : 0 ≤ z.im := (show 0 < z.im from hzH).le
  rw [hVo.frontier_eq] at hz
  rw [ho.frontier_eq]
  refine ⟨mem_closure_image (P114.ma_diff hd h0).continuousAt hz.1, ?_⟩
  rintro ⟨w, hw, he⟩
  exact hz.2 (P114.ma_inj hd (show 0 ≤ w.im from (show 0 < w.im from hV hw).le) h0 he ▸ hw)

/-- **The closing point.** If the rim uses the trunk up to the time `u` and rings met before `u`,
and rings on the rim are met arbitrarily late before `u`, the domain is cut off at the trunk point `u`. -/
theorem born_point {d : MarkedD} {ψ : HField} {g : Geometry} (hd : P112.Marks d)
    (hgen : P106.Gen g) (hG : IsTour ψ g) (hdis : DisjointRings ψ) {V : Set ℂ} (hV : V ⊆ H)
    (hVo : IsOpen V) (hb : Bornology.IsBounded V) {S : ℝ≥0} (B : Born d g (Ma d '' V) S) {u : ℝ≥0}
    (hcover : ∀ z ∈ frontier V, z ∈ H → (∃ v ≤ u, trunkAt ψ v = z) ∨
      ∃ n, Met ψ n ∧ z ∈ ring ψ n ∧ contact ψ n < u)
    (hlast : ∀ v < u, ∃ n z, Met ψ n ∧ z ∈ ring ψ n ∧ z ∈ frontier V ∧ z ∈ H ∧ v < contact ψ n) :
    g.full S = trunkAt ψ u := by
  obtain ⟨T, hT, hfull, hmin⟩ := first_visit hG u
  have ho : IsOpen (Ma d '' V) := P112.comp_open (P104.trace_closed hgen.tame S) B.comp
  suffices hST : S = T by rw [hST, hfull]
  apply le_antisymm
  · by_contra hlt
    have hVT := B.before T (not_le.1 hlt)
    obtain ⟨r, hr, hbr⟩ := Metric.isOpen_iff.1 (isClosed_closure (s := Ma d '' V)).isOpen_compl d.2
      (ma_bounded_away hd hV hb)
    obtain ⟨e, he, hed⟩ := target_close hd hgen.tame T hr
    obtain ⟨w, hw, hwf⟩ := meets_frontier (P112.comp_conn (P112.target_spec hd hgen.tame T).1)
      ho ⟨_, hVT B.probe, B.probe⟩ ⟨e, he, fun k => hbr hed (subset_closure k)⟩
    have hoff := target_off hd hgen.tame T hw
    obtain ⟨z, hz, hzH, rfl⟩ := ma_frontier_pull hd hV hb hVo ho hwf hoff.1
    have hpast : z ∈ g.full '' Icc 0 T := by
      rcases hcover z hz hzH with ⟨v, hv, rfl⟩ | ⟨n, hn, hzn, hc⟩
      · exact trunk_done hG (hT.symm ▸ hv)
      · exact ring_done hG hn (hT.symm ▸ hc) hzn
    obtain ⟨t, ht, rfl⟩ := hpast
    exact hoff.2 ⟨t, ht, P114.ma_trace hd hgen.tame t⟩
  · by_contra hlt
    have hST := not_le.1 hlt
    have hle : g.clock S ≤ u := hT ▸ hG.clock.2.1 hST.le
    have hcl : g.clock S < u := lt_of_le_of_ne hle fun h => hlt (hmin S h)
    obtain ⟨n, z, hn, hzn, hzf, hzH, hc⟩ := hlast _ hcl
    have hf := P112.frontier_rim (isCompact_Icc.image (P103.parentTrace_continuous d hgen.tame))
      B.comp (ma_frontier_push hd hV hVo ho hzf hzH)
    rcases hf with h1 | ⟨t, ht, he⟩
    · have h2 := mem_ball_zero_iff.1 ((P114.ma_bij hd).mapsTo hzH)
      exact h2.ne (mem_sphere_zero_iff_norm.1 h1)
    · rw [P114.ma_trace hd hgen.tame] at he
      have hz : g.full t = z := P114.ma_inj hd (hgen.tame.2 t)
        (show 0 ≤ z.im from (show 0 < z.im from hzH).le) he
      exact (hc.trans_le (contact_le_clock hG hdis hn (hz.symm ▸ hzn))).not_ge
        (hG.clock.2.1 ht.2)

end CriticalFK.P731
#print axioms CriticalFK.P731.born_point
