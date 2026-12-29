import CriticalFK.P1688Far
import CriticalFK.P1630Plan
import CriticalFK.P1648
import CriticalFK.P1647Final

/-! P1688: the piece `P1630.Gap7` (Lemma 7.11, fresh marks): almost surely every fresh mark has at least two weights at every large size. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal
namespace CriticalFK.P1688
open I01

/-- **`P1630.Gap7`.** -/
theorem Gap7_of (hT : CriticalFK.S48.TreeExists) (hF : CriticalFK.S48.FanTheorem) : CriticalFK.P1630.Gap7 := by
  intro Ω _ p hp B b0 _ c bound
  have hE : P965.Extraction p := by
    rcases hp with h | ⟨n, h, -⟩
    · exact .inl h.1
    · exact .inr ⟨n, h⟩
  by_cases hs : Tendsto p.scale atTop atTop
  swap
  · filter_upwards [P1645.setting_ae hT hF (P1647.tame_of hT hF (P1681.Gap8_of hT hF)) hE hp.limits c.key.requests] with z h1 hz
    exact (hs (h1 (hz.2.1.mono fun j hj => hj.2.1)).ready.base.scale).elim
  filter_upwards [P1645.setting_ae hT hF (P1647.tame_of hT hF (P1681.Gap8_of hT hF)) hE hp.limits c.key.requests,
    P1648.tops_fixed hT hF Ω p hE hp.limits c.key.requests, quiet hp hs c.key.requests,
    Measure.quasiMeasurePreserving_fst.ae (targets_ae hp)] with z h1 h2 Q ht hz
  have hR : ∀ᶠ j in atTop, c.Realized (p.finite j z.1) (p.scale j) z.2 := hz.2.1.mono fun j hj => hj.2
  have hA : eventuallyAdmissible p z.1 c.key.requests z.2 := hR.mono fun j hj => hj.1
  have E : P1647.Env p z.1 c.key.requests z.2 := ⟨h1 hA, hA, fun n t u s => h2 hA n t u s⟩
  have far : ∀ᶠ j in atTop, ∀ k ∈ c.key.marks.toFinset,
      Far (pcs p z.1 c.key.requests z.2 j) c.key.requests k.1 (tgts c k.1) (P1686.few c + 1) k.2 :=
    (Finset.eventually_all _).2 fun k hk => far_ev E ht (hR.mono fun j hj => mark_born hj (List.mem_toFinset.1 hk)) Q _ _ _
  filter_upwards [hR, far, P1514.sit_ev (P1647.typ_of E.set)] with j hx hf S
  exact straddles_of_far hx S fun b i hb => hf (b, i) (List.mem_toFinset.2 hb)

end CriticalFK.P1688
#print axioms CriticalFK.P1688.Gap7_of
