import CriticalFK.P2043Moved
import CriticalFK.P1553Plan
import CriticalFK.P1993Plan

/-! P2043, part 12: **both goals from the neighbouring gaps.** `Gap8_from`: `P1552.Gap8` (classes of copies); `Gap7_from`: `P1993.Gap7` (w and r'). In both the window W is split into parts in separate
connected windows (`H24.split`), and `children` goes down the tree. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2043
open CriticalFK.I01
open P1552 P1553
open P598 (Inside)

theorem parts_sub {N : ℕ} {W : Window} {P : Fin N → Window} (h : (W : Set ℂ) = ⋃ i, (P i : Set ℂ)) (i : Fin N) : points (P i) ⊆ points W := by
  change (P i : Set ℂ) ⊆ (W : Set ℂ)
  rw [h]; exact subset_iUnion (fun i => (P i : Set ℂ)) i

/-- **`P1552.Gap8`** from the neighbouring gaps. -/
theorem Gap8_from (H : Named) (g5 : P1552.Gap5) (g6 : P1552.Gap6) (g7 : P1552.Gap7) (e1 : P1553.Gap1) (e2 : P1553.Gap2) (e3 : P1553.Gap3) : P1552.Gap8 := by
  intro Ω _ x T F L hb q hq U hU κ hκ hK W P O hW hPW hPO hOU hOc
  obtain ⟨p1,p2,p3,-⟩ := H.base.input .free Ω x hb.1 .marks (by decide)
  have i2 : IsProbabilityMeasure (fieldInputLaw .marks x) := (Measure.isProbabilityMeasure_map_iff p3).2 p1
  have i3 := hq.markov
  have i4 := hκ.1
  obtain ⟨N,P',O',hWP,hPO',hOU',hOc',hd⟩ := H24.split hW
  have hPW' := parts_sub hWP
  have k1 := onCopies_typical (κ := κ) (U := U) ((plain_ae H hb.1 hq).and (e1 Ω _ x T F L hb q hq))
  have k2 := P2042.onCopies_local (x := x) (q := q) (U := U) (κ := κ)
  have c5 := OnCopies.all fun i => g5 Ω _ x T F L hb q hq U hU κ hκ hK W (P' i) (O' i) hW (hPW' i) (hPO' i) (hOU' i) (hOc' i)
  have c6 := OnCopies.all fun i => g6 Ω _ x T F L hb q hq U hU κ hκ hK W (P' i) (O' i) hW (hPW' i) (hPO' i) (hOU' i) (hOc' i)
  have c7 := OnCopies.all fun i => g7 Ω _ x T F L hb q hq U hU κ hκ hK W (P' i) (O' i) hW (hPW' i) (hPO' i) (hOU' i) (hOc' i)
  have d2 := OnCopies.all fun i => e2 Ω _ x T F L hb q hq U hU κ hκ hK W (P' i) (O' i) hW (hPW' i) (hPO' i) (hOU' i) (hOc' i)
  have d3 := OnCopies.all fun i => e3 Ω _ x T F L hb q hq U hU κ hκ hK W (P' i) (O' i) hW (hPW' i) (hPO' i) (hOU' i) (hOc' i)
  intro i5 a₀
  filter_upwards [k1,k2,c5,c6,c7,d2,d3] with l l1 l2 l5 l6 l7 m2 m3
  filter_upwards [l1,l2,l5,l6,l7,m2,m3] with ω a1 a2 a5 a6 a7 n2 n3
  obtain ⟨n,c,hc⟩ := ((Classes.all a5).and (Classes.all a6)).and ((Classes.all a7).and ((Classes.all n2).and (Classes.all n3)))
  refine ⟨n,c,fun s t hst V V' hV hV' h h' J => ?_⟩
  obtain ⟨⟨b5,b6⟩,b7,f2,f3⟩ := hc s t hst
  obtain ⟨hs,fs⟩ := a1 s
  obtain ⟨ht,ft⟩ := a1 t
  have hF := fs V hV
  have hF' := ft V' hV'
  refine children hWP hPO' hd h h' hF hF' (hs.solo h hF) (ht.solo h' hF') (ht.unique hV') (fun i => ?_) J.1
  have d5 := b5 i V V' hV hV' h h' trivial
  have hN : Near W (P' i) (O' i) (ω s) V (ω t) V' := ⟨f2 i V V' hV hV' h h' hF hF' trivial,d5,b6 i V V' hV hV' h h' d5,b7 i V V' hV hV' h h' d5,f3 i V V' hV hV' h h' hF hF' d5⟩
  exact ⟨hN,sized_plain hs ht h h' hF hF' hN (image_mono (hPW' i)) (image_mono ((hPW' i).trans (subset_closure.trans hW.2))) (P2042.real_of hs.whole ht.whole (a2 s t))⟩

/-- **`P1993.Gap7`** from the neighbouring gaps. -/
theorem Gap7_from (H : Named) (m2 : S44.Q13_fresh) (g1 : P1993.Gap1) (g4 : P1993.Gap4) (g5 : P1993.Gap5) (g6 : P1993.Gap6) (g8 : P1993.Gap8) : P1993.Gap7 := by
  intro κ κ' Ω Ω' _ _ _ _ x y T T' F F' L N t hx hy ex ey hv ht hr q q' hq hq' z a ha U V W P Q hVU hWV hPW hPQ hQV hQc
  have hF := H.base.input
  have := K13.surface_finite hx.1
  have ox := K13.surface_onSphere hx.1
  have hC := P474.critMap_exists_of H.base.cuts.cut.h53'
  have WI : P1761.WallInputs := ⟨P201.U6_1a_new,H.signs,H.base.sphere,P202.U6_1c_disk_of P201.U6_1a_new,P200.U6_1c_removal_of,H.base.walls⟩
  have hw := P1992.lower hF hx.1 hq (P1853.field_ae H.base.sphere H.base.walls (P1915.pull_walls WI ⟨P463.Q13_chart_of P201.U6_1a_new,m2,P463.Q13_transport_of,hC,
    P460.Q13_trunk_of,P460.Q13_loops_of P201.U6_1a_new,H.base.cuts.cut.dense⟩ z ha) ox hq)
  have hS := P1992.lower hF hx.1 hq (P1991.sweeps_ae H.base.sphere H.base.walls ox hq z ha)
  have h2 := P2056.second_ae H.base.sphere H.base.walls H.signs H.base.cuts.cut.h53' H.base.cuts.cut.dense m2 hF hy.1 hq' z ha
  obtain ⟨M,P',Q',hWP,hPQ',hQV',hQc',hd⟩ := H24.split hWV
  have hPW' := parts_sub hWP
  choose S4 T4 s4 t4 h4 using fun i => g4 κ κ' Ω Ω' x y T T' F F' L N t hx hy ex ey hv ht hr q q' hq hq' z a ha U V W (P' i) (Q' i) hVU hWV (hPW' i) (hPQ' i) (hQV' i) (hQc' i)
  choose S5 T5 s5 t5 h5 using fun i => g5 κ κ' Ω Ω' x y T T' F F' L N t hx hy ex ey hv ht hr q q' hq hq' z a ha U V W (P' i) (Q' i) hVU hWV (hPW' i) (hPQ' i) (hQV' i) (hQc' i)
  choose S6 T6 s6 t6 h6 using fun i => g6 κ κ' Ω Ω' x y T T' F F' L N t hx hy ex ey hv ht hr q q' hq hq' z a ha U V W (P' i) (Q' i) hVU hWV (hPW' i) (hPQ' i) (hQV' i) (hQc' i)
  choose S8 T8 s8 t8 h8 using fun i => g8 κ κ' Ω Ω' x y T T' F F' L N t hx hy ex ey hv ht hr q q' hq hq' z a ha U V W (P' i) (Q' i) hVU hWV (hPW' i) (hPQ' i) (hQV' i) (hQc' i)
  refine ⟨{r | (Plain r ∧ ∃ B, Good r B ∧ Finish r B) ∧ (P1991.Sweeps z a (r.1.1,r.2) ∧
      S10.SameSystem (P1018.mapSystem (P1991.move z a ha).symm (S10.walls false (P1864.signs (r.1.1,r.2)))) (S10.walls false (P1915.pull z a (P1864.signs (r.1.1,r.2))))) ∧
      ∀ i, r ∈ S4 i ∧ r ∈ S5 i ∧ r ∈ S6 i ∧ r ∈ S8 i},
    {r' | Plain r' ∧ P2056.Second z a (r'.1.1,r'.2) ∧ ∀ i, r' ∈ T4 i ∧ r' ∈ T5 i ∧ r' ∈ T6 i ∧ r' ∈ T8 i},?_,?_,?_⟩
  · filter_upwards [plain_ae H hx.1 hq,P1993.tour_every hF κ Ω x T F L hx q hq,g1 κ Ω x T F L hx q hq,hS,hw,ae_all_iff.2 s4,ae_all_iff.2 s5,ae_all_iff.2 s6,ae_all_iff.2 s8]
      with r a1 ⟨B,hB⟩ a2 a3 a4 k4 k5 k6 k8
    exact ⟨⟨a1,B,a2 B hB⟩,⟨a3,a4⟩,fun i => ⟨k4 i,k5 i,k6 i,k8 i⟩⟩
  · filter_upwards [plain_ae H hy.1 hq',h2,ae_all_iff.2 t4,ae_all_iff.2 t5,ae_all_iff.2 t6,ae_all_iff.2 t8] with r a1 a2 k4 k5 k6 k8
    exact ⟨a1,a2,fun i => ⟨k4 i,k5 i,k6 i,k8 i⟩⟩
  · rintro r ⟨⟨r1,B,gB,fB⟩,⟨r2,r3⟩,hs⟩ r' ⟨r1',r2',ht'⟩ w hM A A' g f g' f' al J
    have o : P1853.Over (w.1.1,w.2) (r'.1.1,r'.2) := ⟨al.signed.symm,al.root.symm⟩
    have mw := measured_moved ha r1 r2' o hM g r2 r3
    refine children hWP hPQ' hd g g' f f' (solo_moved ha r1 gB r2' o hM g ht fB) (r1'.solo g' f') (r1'.unique g'.tour) (fun i => ?_) J.1
    obtain ⟨u4,u5,u6,u8⟩ := hs i
    obtain ⟨v4,v5,v6,v8⟩ := ht' i
    have w4 := h4 i r u4 r' v4 w hM A A' g f g' f' al trivial
    obtain ⟨⟨-,c2⟩,c3,c4⟩ := h5 i r u5 r' v5 w hM A A' g f g' f' al w4
    have hN : Near W (P' i) (Q' i) w A r' A' := ⟨c2,c3,c4,h6 i r u6 r' v6 w hM A A' g f g' f' al c3,(h8 i r u8 r' v8 w hM A A' g f g' f' al c3).1⟩
    exact ⟨hN,sized_moved r1' o hM al g g' f f' mw hN (image_mono (hPW' i)) (image_mono ((hPW' i).trans (subset_closure.trans (hWV.2.trans (subset_closure.trans hVU.2)))))⟩

end CriticalFK.P2043
#print axioms CriticalFK.P2043.Gap8_from
#print axioms CriticalFK.P2043.Gap7_from
