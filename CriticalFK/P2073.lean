import CriticalFK.P2073Sampled
import CriticalFK.P2073Layer
import CriticalFK.P1864LayerAe
import CriticalFK.P2006Plan
import CriticalFK.P210Final
import CriticalFK.P1860Law
import CriticalFK.K13OneLaw

/-! P2073: **`P2006.Gap2`**: for almost every exploration all callers of kinds 0 and 2 have the almost sure facts of `P227.Slot`. For one number n the marginal of
the caller is `P1853.birth_tour`, the fresh ends are `P1860.fresh_coupling`, the charts are `K13.Realizes.charts`, tame charts are `P1864.tame_met`. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal Classical
namespace CriticalFK.P2073
open S11 P227 K13

variable {Λ : Measure Input} [IsProbabilityMeasure Λ] {q : Kernel Input Data}

/-- **All callers which can be visited are slots**, for the law of input and exploration. -/
theorem slots_met (hC : S02.CLE4SphereLaw) (h6 : S10.P6_1) (hΛ : OnSphere Λ) (hq : IsExploration q Λ) :
    ∀ᵐ r ∂(Λ ⊗ₘ q), ∀ n, Met r.2.1 n → Slot K13.depth (alone r.2.1) 0 n := by
  have h1 : S10.U6_1a := P201.U6_1a_new
  have hb := h6.1
  have hh := h6.2.1
  have h65 := P210.L6_5_crosscuts_of h1
  have h65i := P210.L6_5_identification_of h1
  have h65p := P210.L6_5_point_of h1
  have h44 := P99.L4_4_limit_of P149.local_chaos P149.untilted_limit P149.vanishing_tilt
  have := hq.markov
  have := P227.base_standard
  obtain ⟨L, hL, hLg⟩ := P223.exists_liftFamily hb hh (P1628.U6_1f_measurability_of hb)
  refine ae_all_iff.2 fun n => ?_
  by_cases hk : ∀ b, (slotCaller K13.depth b 0 n).kind ≠ 1
  swap
  · push Not at hk
    obtain ⟨b, hb⟩ := hk
    exact ae_of_all _ fun r hn => absurd hb (P1864.met_kind hn b)
  have mb : Measurable fun r : Input × Data => (alone r.2.1).1 := alone_measurable.comp measurable_snd
  have hPQ := P1860.fresh_coupling hq
  set P := (Λ ⊗ₘ q).map fun r => (alone r.2.1).1 with hPdef
  have hPp : IsProbabilityMeasure P := (Measure.isProbabilityMeasure_map_iff mb.aemeasurable).2 inferInstance
  have hM : CallerBirthMarginal K13.depth P 0 n := P1853.birth_of (P1853.birth_tour hq n) hk
  have hG : ∀ᵐ b ∂P, P223.GoodB L b := P192.ae_map_push mb
    ((P1853.field_ae hC h6 ((P223.ae_goodJ h1 hb hh).and hLg) hΛ hq).mono fun r hr => ⟨fun _ => hr.1, fun _ => hr.2⟩)
  have hT : ∀ᵐ b ∂P, Present K13.depth b 0 n → Tame (b.quantum 0 n) (slotCaller K13.depth b 0 n).node.domain :=
    P192.ae_map_push mb ((P1864.tame_met hC h6 hΛ hq).mono fun r hr hp => hr n ⟨hp, hk _⟩)
  have hV : ∀ᵐ b ∂P, Present K13.depth b 0 n → ValidQuantumChart K13.depth b 0 n :=
    P192.ae_map_push mb (hq.shown.mono fun r hr hp => hr.charts n ⟨hp, hk _⟩)
  have key : ∀ᵐ w ∂((Λ ⊗ₘ q).map fun r => alone r.2.1), Present K13.depth w.1 0 n → Slot K13.depth w 0 n := by
    filter_upwards [ae_base hPQ hV, sampled_dense h44 hM hPQ, sampled h44 (fresh_all h65 h65i h65p) hM hPQ, sampled h44 fresh_nearMiss hM hPQ,
      sampled h44 (fresh_layer h65 h65i) hM hPQ, sampled_extra h44 (fresh_all h65 h65i h65p) hM hPQ,
      ae_base hPQ (center_one h1 hM (present_one h1 hh hL hG 0 n)), ae_base hPQ (layer_one h1 hh hL hG hM hT),
      ae_base hPQ (ae_imp_of_ae_restrict (P231.ae_reading hM))] with w g1 g2 g3 g4 g5 g6 g7 g8 g9 hp
    obtain ⟨c1, c2⟩ := g2 hp
    have h0 : ‖(w.2 0 n).2 0‖ = 1 := (c2.1.2.2 0).1
    have H : SlotOK ∅ K13.depth w 0 n :=
      ⟨g1 hp, ⟨g3 hp h0, c2, g4 hp h0⟩, c1, (g6 hp).mono fun y hy => ⟨Or.inr hy, notMem_empty _⟩, fun _ => notMem_empty _⟩
    exact ⟨hp, ⟨H, slot_region_eq H.valid, slot_lay_eq H (g5 hp h0) (g7 hp) (g8 hp)⟩, (g9 hp).1⟩
  exact (ae_of_ae_map P1860.sample_measurable.aemeasurable key).mono fun r hr hn => hr hn.1

/-- **`P2006.Gap2`.** -/
theorem Gap2_of (hC : CriticalFK.S02.CLE4SphereLaw) (h6 : CriticalFK.S10.P6_1) (hF : CriticalFK.I01.FieldInputMeasurable) :
    CriticalFK.P2006.Gap2 := by
  intro Ω _ x T F L hb q hq
  have hx := hb.1
  have iq := hq.markov
  have hin := hF .free Ω x hx .marks (by decide)
  have i0 := hin.1
  have ip : IsProbabilityMeasure (I01.fieldInputLaw .marks x) := (Measure.isProbabilityMeasure_map_iff hin.2.2.1).2 i0
  have il : IsProbabilityMeasure (I01.inputLaw x) := by
    rw [← P1868.inputLaw_fst hF hx]; exact (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).2 ip
  have e := P599.map_compProd_pull (I01.fieldInputLaw .marks x) (q.comap Prod.fst measurable_fst) q measurable_fst.aemeasurable
    (ae_of_all _ fun u => rfl)
  have h := slots_met hC h6 (K13.surface_onSphere hx) hq
  rw [← P1868.inputLaw_fst hF hx, ← e] at h
  exact ae_of_ae_map (f := fun s : P1868.Full => (s.1.1,s.2)) (p := fun r => ∀ n, Met r.2.1 n → Slot K13.depth (alone r.2.1) 0 n) (by fun_prop) h

end CriticalFK.P2073
#print axioms CriticalFK.P2073.Gap2_of
