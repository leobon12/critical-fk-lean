import CriticalFK.P2242Step
import CriticalFK.P2242Close
import CriticalFK.P2130Stage

/-! P2242: one sweep of one sample. New labels of one side at the end of the sweep whose heights differ by at most ρ P are drawn within κ (`side_close`). -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical
namespace CriticalFK.P2242
open P143 P1644 I01 P1153 P1374 P965 P1856

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω}

theorem side_close {ω : Ω} {m : MosaicMarks} (S : Set3 p ω m) (hM : SweepMesh p ω) (hR : RingMesh p ω) (hb : ∀ j, (p.finite j ω).2.2.2 = false)
    (c0 : FiniteChartCode) (b0 : Fin c0.blocks) {h i : ℕ}
    (hA : eventuallyAdmissible p ω h m) {a : S12.Address} {t u : MosaicTime} (hi : (mosaicRequests h)[i]? = some (.sweep a t u)) (s : F14.Side) {κ : ℝ} (hκ : 0 < κ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ j in atTop, ∀ z w, mosaicState (p.finite j ω) a (readMosaicPiece (p.finite j ω) (p.scale j) (mosaicRequests h) m i (.sweep a t u)).first = some z →
      mosaicState (p.finite j ω) a (readMosaicPiece (p.finite j ω) (p.scale j) (mosaicRequests h) m i (.sweep a t u)).last = some w →
      ∀ (y y' v v' : ℕ), y ≤ y' → (y' : ℝ) - y ≤ ρ * p.scale j → (w.frame.sideList s)[y]? = some v → (w.frame.sideList s)[y']? = some v' → v ∉ z.disk.boundary →
        ∀ q ∈ p.placement ω j '' Lab (ST1.representative (p.finite j ω).2.1.1.1) v, ∀ q' ∈ p.placement ω j '' Lab (ST1.representative (p.finite j ω).2.1.1.1) v', dist q q' ≤ κ := by
  have g := S.ready.base
  have hV := hA.mono fun j hj => hj.2.1
  have hVi : ∀ᶠ j in atTop, (readMosaicPiece (p.finite j ω) (p.scale j) (mosaicRequests h) m i (.sweep a t u)).Valid (p.scale j) (mosaicRequests h) m :=
    hV.mono fun j hj => hj _ (P1311.piece_mem hi)
  have hc : ∀ᶠ j in atTop, ∃ c, mosaicCaller (p.finite j ω) a = some c := hVi.mono fun j hj => P1311.state_caller (by exact hj.2.1)
  obtain ⟨b, v, hv, hf⟩ := follow g a hc
  obtain ⟨f, x, C, e⟩ := cut_all S hv hf hc hV (IsCut.sweep_first (List.mem_of_getElem? hi))
  obtain ⟨f', y, C', e'⟩ := cut_all S hv hf hc hV (IsCut.sweep_last (List.mem_of_getElem? hi))
  have W : Win p ω b v f f' x y := ⟨C, C', by
    filter_upwards [e, e', hVi] with j q1 q2 q3
    rw [← q1.1, ← q2.1]
    exact q3.2.2.2.2.2.1.le⟩
  let A : ℕ → ℕ → Set ST1.Sphere := fun j y => p.placement ω j '' lab (p.finite j ω) a (f' j) s y
  -- what a step which makes a height reads
  have read : ∀ᶠ j in atTop, ∀ y i, Made p ω b f f' (num s) j y i → sideLen (p.finite j ω) a i s ≤ y ∧ ∀ k, i < k → k ≤ f' j → y < sideLen (p.finite j ω) a k s := by
    filter_upwards [e', hc, hf] with j q2 ⟨c, q4⟩ q5 y i H
    refine ⟨?_, fun k k1 k2 => ?_⟩
    · rw [sideLen_eq q4 q5 (H.last.le.trans q2.2)]; exact H.low
    · rw [sideLen_eq q4 q5 (k2.trans q2.2)]; exact H.high k k1 k2
  have state : ∀ᶠ j in atTop, ∃ w, mosaicState (p.finite j ω) a (f' j) = some w := by
    filter_upwards [hc, e'] with j ⟨c, q4⟩ q2 using Option.isSome_iff_exists.1 (P1513.state_isSome q4 q2.2)
  obtain ⟨ρ, hρ, hcl⟩ := close g hv (S.fine b v hv) hM W (num s) (A := A) (by
      filter_upwards [e', hc, hf, state, hVi, e] with j q2 ⟨c, q4⟩ q5 ⟨w, hw⟩ q3 q1 y _ hy
      have hlt : f j < f' j := by rw [← q1.1, ← q2.1]; exact q3.2.2.2.2.2.1
      have h0 : 0 < (mosaicTrace (p.finite j ω) a).length := by have := q2.2; omega
      rw [← sideLen_eq q4 q5 q2.2, P1647.sideLen_eq hw] at hy
      have hu := List.getElem?_eq_getElem (l := w.frame.sideList s) (show y < _ by omega)
      have hu' := List.getElem?_eq_getElem hy
      have := touch_lab (next_touch (S := ⟨c0, b0, ⟨p.finite j ω, p.scale j, m, p.placement ω j⟩⟩) (P1647.valid_state q4 h0 hw) (P1291.state_good (hb j) hw).1 (s := s) (y := y)
        (by rw [List.getElem?_append_left (by omega)]; exact hu) (by rw [List.getElem?_append_left hy]; exact hu'))
      change (p.placement ω j '' lab _ _ _ _ _ ∩ p.placement ω j '' lab _ _ _ _ _).Nonempty
      rw [lab_eq hw hu, lab_eq hw hu']
      exact this) (by
      filter_upwards [hc, hf, state, read] with j ⟨c, q4⟩ q5 ⟨w, hw⟩ q6 y i H
      exact image_mono (step_explored q4 q5 H.last hw (q6 y i H).1 (q6 y i H).2)) (by
      intro ε hε
      obtain ⟨r, hr, hsm⟩ := (hR ε hε).2 b
      refine ⟨r / 2, half_pos hr, ?_⟩
      filter_upwards [hc, hf, state, read, hsm, g.scale.eventually_ge_atTop (2 / r)] with j ⟨c, q4⟩ q5 ⟨w, hw⟩ q6 q7 q8 i y y' H H' hy hd q hq q' hq'
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hy
      obtain ⟨z, e, hz, he, -, lo, hi, k1, k2, k3⟩ := step_slice q4 H.last hw (q6 y i H).1 (q6 _ i H').2
      refine q7 i z e (by rw [← P873.state_same q5]; exact hz) (by rw [← P1374.trace_same q5]; exact he) lo hi ?_ q (image_mono k2 hq) q' (image_mono k3 hq')
      have k4 : (hi : ℝ) ≤ lo + (d + 1) := by exact_mod_cast k1
      push_cast at hd
      have k5 : 1 ≤ r / 2 * p.scale j := by
        rw [div_le_iff₀ hr] at q8; linarith
      linarith) hκ
  refine ⟨ρ, hρ, ?_⟩
  filter_upwards [hcl, e, e', hc, hf, hVi] with j q0 q1 q2 ⟨c, q4⟩ q5 q3 z w hz hw y y' v v' hy hd hu hu' hn
  have e1 : (readMosaicPiece (p.finite j ω) (p.scale j) (mosaicRequests h) m i (.sweep a t u)).first = f j := q1.1
  have e2 : (readMosaicPiece (p.finite j ω) (p.scale j) (mosaicRequests h) m i (.sweep a t u)).last = f' j := q2.1
  rw [e1] at hz
  rw [e2] at hw
  have hlt : f j < f' j := by rw [← q1.1, ← q2.1]; exact q3.2.2.2.2.2.1
  have h0 : 0 < (mosaicTrace (p.finite j ω) a).length := by have := q2.2; omega
  have k1 := q0 y y' hy hd (by
    rw [← low_mn q4 q5 q2.2 s]
    exact not_lt.1 fun k => hn ((P1647.side_old q4 h0 hlt.le hz hw hu).1.2 k)) (by
    rw [← sideLen_eq q4 q5 q2.2, P1647.sideLen_eq hw]; exact (List.getElem?_eq_some_iff.1 hu').1)
  change ∀ q ∈ p.placement ω j '' lab _ _ _ _ _, ∀ q' ∈ p.placement ω j '' lab _ _ _ _ _, _ at k1
  rwa [lab_eq hw hu, lab_eq hw hu'] at k1

end CriticalFK.P2242
#print axioms CriticalFK.P2242.side_close
