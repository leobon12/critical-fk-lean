import CriticalFK.P1647Main
import CriticalFK.P1647Jump
import CriticalFK.P965Plan

/-! P1647: `P965.Gap6` from the tame readings of P1645 and the settled tops of `P1647Defs`. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1647
open I01 S08 P965 P1645 P865 P1514
open P873 (IsCentral)

/-- **One consumer.** -/
theorem all_settled {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {m : MosaicMarks} {n : S12.Address} {h : ℕ} (E : Env p ω h m)
    {i : ℕ} {t u : MosaicTime} (hi : (mosaicRequests h)[i]? = some (.sweep n t u)) (k i' k' : ℕ) :
    Settled (fun j => chartInterface (p.finite j ω) (p.scale j) h m (i, true, k)) fun j => chartInterface (p.finite j ω) (p.scale j) h m (i', false, k') := by
  rcases source_eq (h := h) (m := m) hi k with ⟨s0, hs⟩ | hs
  swap
  · refine ⟨(false, []), .of_forall fun j => ?_⟩
    simp only [hs]
    simp [transportReversed, transportSignature, transportValues]
  simp only [hs]
  have hS : ∀ᶠ j in atTop, (newLabels (p.finite j ω) (p.scale j) h m n t u s0).Pairwise fun a b => a.2 < b.2 := .of_forall fun j => source_sorted _ _ _ _ _
  cases hr : (mosaicRequests h)[i']? with
  | none =>
    refine empty_fixed (.of_forall fun j => ?_)
    unfold chartInterface
    rw [pieces_get, pieceAt, hr]; rfl
  | some r =>
    have hv := E.set.legal.at hr
    cases r with
    | fresh a => exact empty_fixed (.of_forall fun j => by rw [interface_eq _ _ hr]; rfl)
    | central a b => exact empty_fixed (.of_forall fun j => by rw [interface_eq _ _ hr]; rfl)
    | sweep a t' u' =>
      have hc : ¬ IsCentral (.sweep a t' u') := by rintro ⟨_, _, h⟩; cases h
      have hm := List.mem_of_getElem? hr
      exact use_all_sweep E hr k' ((seen_by E hi s0 hr hc (by rintro _ h; cases h) (t' := t') ⟨hr, rfl, .inl rfl⟩ (.of_forall fun j => rfl) (.sweep_first hm)
        (live_of E hr hc (hv.mono fun j hj => hj.2.1))).imp id And.left) hS
    | terminal a t' =>
      have hc : ¬ IsCentral (.terminal a t') := by rintro ⟨_, _, h⟩; cases h
      have hl := live_of E hr hc (hv.mono fun j hj => hj.2.1)
      exact use_all_terminal E hr k' hl (seen_by E hi s0 hr hc (by rintro _ h; cases h) (t' := t') ⟨hr, rfl, .inr (.inr ⟨t', rfl⟩)⟩ (.of_forall fun j => rfl)
        (.stop (List.mem_of_getElem? hr)) hl) hS
    | bridge a ε | face a ε | chunk a ε t' u' =>
      refine (use_all_jump E hr rfl rfl k' ((seen_by E hi s0 hr (by rintro ⟨_, _, h⟩; cases h) (by rintro _ h; cases h) (t' := .beforeJump i') ⟨hr, rfl, .inr (.inl rfl)⟩
        ((jump_facts E hr rfl rfl).mono fun j ⟨_, _, _, _, _, _, _, _, _, h⟩ => h.symm) (.before hr rfl rfl) (jump_live E hr rfl rfl)).imp id And.left) hS).of_eventually
          (.of_forall fun j => by simp only [interface_eq _ _ hr]; rfl)

/-- **The repaired `P965.Gap6`**: the transports out of sweeps settle. -/
theorem Gap6_repaired (hT : S48.TreeExists) (hF : S48.FanTheorem) (hS : SeenTame true) (hO : TopsFixed) : TransportsFixed MosaicRequest.isSweep := by
  intro Ω _ p hp hm h
  filter_upwards [setting_ae hT hF hS hp hm h, hO Ω p hp hm h] with z h1 h2 ha i r k i' k' hr hk
  cases r with
  | sweep n t u => exact all_settled ⟨h1 ha, ha, h2 ha⟩ hr k i' k'
  | _ => cases hk

end CriticalFK.P1647
#print axioms CriticalFK.P1647.Gap6_repaired
