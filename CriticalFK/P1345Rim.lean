import CriticalFK.P1345Cuts
import CriticalFK.P1345Seen

/-! P1345: covers of the labels created by a slice on the rim of a disk: the two root disks, and the inside of a designated ring. -/
noncomputable section
open Set MeasureTheory Filter Topology CriticalFK.F07
open scoped Classical BigOperators
namespace CriticalFK.P1345
open I01 S08 P881 P799 P965 P1645 P1647 P1514
open P865 (isRing)
open P1648 (ringTimes ring_times ring_side fwd_rel back_rel central_ev central_read face_read rimB rimB_eq disk_inj inner_mono blue_rim red_rim inner_rim)

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {c : FiniteChartCode} {z : Ω × MosaicMarks}
  {δ : IntVec c.key.schema.chunks} {y : IntVec c.key.schema.first.length} {n n' : S12.Address} {S : ℕ → List (ℕ × ℕ)} {B : ℤ}

theorem ElR.up {a : El} (h : ElR p c z δ y n B a) (b : Bool) : ElR p c z δ y n (bd B b) a := by
  obtain ⟨h1, h2, v, h3, h4⟩ := h
  exact ⟨h1, h2, v, h3.trans (by unfold bd; split_ifs <;> omega), h4⟩

/-- A cover from labels on a rim. -/
theorem rimC_of (A : RimOK p z.1 c.key.requests z.2 S n) {ρ : ℤ} (hρ : Sg ρ) (L : List El) (hL : ∀ a ∈ L, a.2 = ρ ∧ ElR p c z δ y n B a)
    (hc : ∀ᶠ j in atTop, ∀ k d, Rel (rimB (p.finite j z.1) n) (S j) k d → ∃ a ∈ L, d = a.1 j + a.2 * k) : RimC p c z δ y B S n := by
  refine ⟨A.live, ρ, hρ, fun _ => L, fun b a ha => ⟨(hL a ha).1, (hL a ha).2.up b⟩, ?_⟩
  filter_upwards [hc] with j hj d hd q v e h1 h2
  exact hj q e ⟨q, v, e, rfl, rfl, by rw [rimB_eq hd]; exact h1, h2⟩

section central
variable (H : Ctx p c z δ y) (hδ : UnitPoint c δ) {i : ℕ} {a b : MosaicTime} (hi : (mosaicRequests c.key.requests)[i]? = some (.central a b))
include H hδ hi

theorem blue_rimC : RimC p c z δ y 40 (fun j => chartInterface (p.finite j z.1) (p.scale j) c.key.requests z.2 (i, true, 0)) [] := by
  have E := H.env
  obtain ⟨v, h1, h2, h3⟩ := (central_six H hδ hi).lo
  refine rimC_of (blue_rim E hi).1 (.inl rfl) [(fun j => -(⌊(palmBlue (p.finite j z.1) : ℝ) * mosaicTime z.2 a⌋₊ : ℤ), 1)] ?_ ?_
  · intro x hx
    obtain rfl := List.mem_singleton.1 hx
    exact ⟨rfl, .inl rfl, (cls E.set []).neg (seen_blue E.set (List.mem_of_getElem? hi) (.inl rfl)), -v, by rw [abs_le]; constructor <;> omega, h3.neg⟩
  · filter_upwards [central_ev E hi, E.set.legal.at hi] with j ⟨pair, d, d', hp, g1, g2, g3, g4, g5, g6⟩ hv k e hk
    obtain ⟨k1, k2, k3, -⟩ := central_read hi hv hp
    rw [rimB_eq g1] at hk
    refine ⟨_, List.mem_singleton_self _, ?_⟩
    have hle : ⌊(palmBlue (p.finite j z.1) : ℝ) * mosaicTime z.2 b⌋₊ ≤ d.disk.boundary.length := by
      rw [P656.boundary_length, g2, (P874.central_split _ hp).2.1]; exact k2
    exact ((fwd_rel (P656.boundary_nodup _ (disk_inj g1 g3)) hle (by rw [g2]; exact k3) k e).1 hk).2.2

theorem red_rimC : RimC p c z δ y 40 (fun j => chartInterface (p.finite j z.1) (p.scale j) c.key.requests z.2 (i, true, 1)) [0] := by
  have E := H.env
  have X := central_six H hδ hi
  obtain ⟨v, h1, h2, h3⟩ := X.ilo
  obtain ⟨w, h4, h5⟩ := X.tot
  refine rimC_of (red_rim E hi).1 (.inr rfl) [(fun j => (palmRed (p.finite j z.1) : ℤ) - innerBefore (centralPanel (p.finite j z.1)) ⌊(palmBlue (p.finite j z.1) : ℝ) * mosaicTime z.2 a⌋₊, -1),
    (fun _ => 0, -1)] ?_ ?_
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact ⟨rfl, .inr rfl, seen_red E.set (List.mem_of_getElem? hi) (.inl rfl), w - v, by rw [abs_le]; constructor <;> omega, h5.sub h3⟩
    · exact ⟨rfl, .inr rfl, (cls E.set [0]).const 0, 0, by simp, .const 0⟩
  · filter_upwards [central_ev E hi, E.set.legal.at hi, palm_blue E.set.ready] with j ⟨pair, d, d', hp, g1, g2, g3, g4, g5, g6⟩ hv hb k e hk
    obtain ⟨k1, k2, -, k3, -⟩ := central_read hi hv hp
    rw [rimB_eq g4] at hk
    rcases (back_rel (P656.boundary_nodup _ (disk_inj g4 g6)) (by rw [P656.boundary_length, g5, (P874.central_split _ hp).2.2.1]) ((inner_mono _ k2).trans hb.2.2.le)
      (by rw [g5]; exact k3) k e).1 hk with h | h
    · exact ⟨_, .head _, h.2.2⟩
    · exact ⟨_, .tail _ (.head _), h.2.2⟩
end central

/-- **The inner side of a slice**, on the rim of the inside. -/
theorem inner_rimC (H : Ctx p c z δ y) (hδ : UnitPoint c δ) {i : ℕ} {r : MosaicRequest} (hi : (mosaicRequests c.key.requests)[i]? = some r) (hr : isRing r = true)
    (hn' : Named (mosaicRequests c.key.requests) n')
    (hb : ∀ᶠ j in atTop, ∃ x e, BornAt (p.finite j z.1) (p.scale j) c.key.requests z.2 r.address n' i x e) :
    RimC p c z δ y 40 (fun j => chartInterface (p.finite j z.1) (p.scale j) c.key.requests z.2 (i, true, 1)) n' := by
  have E := H.env
  have C := cls E.set n'
  obtain ⟨s, hs⟩ := ring_side E hi hr
  obtain ⟨c1, c2, hcut⟩ := ring_times (m := z.2) hi hr
  obtain ⟨N, u, w, M, I, J, X, hX⟩ := face_six H hδ hi hr
  have G : ∀ᶠ j in atTop, ∃ x e runs, BornAt (p.finite j z.1) (p.scale j) c.key.requests z.2 r.address n' i x e ∧ e.step = .face s runs ∧ M j = runs.sum ∧
      I j = innerBefore (facePanel (p.finite j z.1).2.1 x e) ⌊(runs.length : ℝ) * mosaicTime z.2 (ringTimes r).1⌋₊ ∧
      J j = innerBefore (facePanel (p.finite j z.1).2.1 x e) ⌊(runs.length : ℝ) * mosaicTime z.2 (ringTimes r).2⌋₊ ∧
      I j ≤ J j ∧ J j ≤ M j ∧ (rimB (p.finite j z.1) n').Nodup ∧ (rimB (p.finite j z.1) n').length = M j ∧
      chartInterface (p.finite j z.1) (p.scale j) c.key.requests z.2 (i, true, 1) = (arc (rimB (p.finite j z.1) n') (fun k => (M j - k) % M j)
        (if s = .left then I j else M j - J j) (if s = .left then J j else M j - I j)).zipIdx := by
    filter_upwards [hb, hs, E.set.legal.at hi, trace_pos E hn', hX] with j ⟨x, e, h1⟩ h2 hv ⟨d, h3, h4⟩ h6
    obtain ⟨runs, h5⟩ := h2 x e h1.1
    obtain ⟨-, m2, m3, m4, m5, m6⟩ := h6 x e s runs h1.1 h5
    obtain ⟨x', e', s', runs', k1, k2, k3, k4, k5, -, k6, -⟩ := face_read hi hr hv
    cases h1.1.1.symm.trans k1.1; cases h1.1.2.symm.trans k1.2
    cases h5.symm.trans k3
    obtain ⟨-, hc⟩ := h1
    obtain ⟨c0, hc0, hc⟩ := hc
    cases h3.symm.trans hc
    have hd : (detachedCaller (p.finite j z.1).2.1 c0 e).disk = e.child := P505.detachedCaller_disk _ _ _
    have hsum := ((step_lengths k1.1 k1.2).2 s runs h5).1
    have hall := (P1646.Gap5_of.2 _ _ _ x e s runs k1.1 k1.2 h5).2.1
    rw [m2] at m5
    rw [m3] at m6
    rw [← m4, ← m5, ← m6] at k6
    have a1 : I j ≤ J j := by rw [m5, m6]; exact inner_mono _ k4.le
    have a2 : J j ≤ M j := by rw [m6, m4]; exact (inner_mono _ k5).trans hall.le
    rw [hcut] at m5 m6
    refine ⟨x, e, runs, ⟨k1, c0, hc0, hc⟩, h5, m4, m5, m6, a1, a2, ?_, ?_, ?_⟩
    · rw [rimB_eq hc]; exact P656.boundary_nodup _ (disk_inj hc h4)
    · rw [rimB_eq hc, P656.boundary_length, hd, hsum, m4]
    · rw [rimB_eq hc, hd]; exact k6
  have kN : KK p z.1 c.key.requests z.2 n' fun j => (M j : ℤ) := by
    have hh : Here p z.1 n' := (trace_pos E hn').mono fun j ⟨c, h1, _⟩ => ⟨c, h1⟩
    refine C.congr (seen_rim E.set hh) ?_
    filter_upwards [G, trace_pos E hn'] with j ⟨x, e, runs, _, _, _, _, _, _, _, _, h1, _⟩ ⟨c, h2, _⟩
    rw [rimLen_eq h2, ← P656.boundary_length, ← rimB_eq h2, h1]
  have k1 : KK p z.1 c.key.requests z.2 n' fun j => (M j : ℤ) - I j := by
    refine seen_ring E.set c1 ?_
    filter_upwards [G] with j ⟨x, e, runs, h1, h2, h3, h4, _⟩
    exact ⟨x, e, s, runs, h1, h2, by rw [h3, h4]⟩
  have k2 : KK p z.1 c.key.requests z.2 n' fun j => (M j : ℤ) - J j := by
    refine seen_ring E.set c2 ?_
    filter_upwards [G] with j ⟨x, e, runs, h1, h2, h3, _, h4, _⟩
    exact ⟨x, e, s, runs, h1, h2, by rw [h3, h4]⟩
  obtain ⟨v1, a1, a2, a3⟩ := X.ilo
  obtain ⟨v2, b1, b2, b3⟩ := X.ihi
  obtain ⟨v3, d1, d2⟩ := X.tot
  have A := inner_rim E hi hr hn' hb
  have main : ElR p c z δ y n' 40 (fun j => if s = .left then (M j : ℤ) - I j else J j, -1) := by
    by_cases h0 : s = .left
    · simp only [h0, ite_true]
      exact ⟨.inr rfl, k1, v3 - v1, by rw [abs_le]; constructor <;> omega, d2.sub a3⟩
    · simp only [h0, ite_false]
      exact ⟨.inr rfl, C.congr (C.sub kN k2) (.of_forall fun j => by ring), v2, by rw [abs_le]; constructor <;> omega, b3⟩
  refine rimC_of A (.inr rfl) [(fun j => if s = .left then (M j : ℤ) - I j else J j, -1), (fun _ => 0, -1)] (fun x hx => ?_) ?_
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact ⟨rfl, main⟩
    · exact ⟨rfl, .inr rfl, C.const 0, 0, by simp, .const 0⟩
  · filter_upwards [G] with j ⟨x, e, runs, _, _, _, _, _, h1, h2, h3, h4, h5⟩ k e' hk
    rcases (back_rel h3 h4 (by split_ifs <;> omega) h5 k e').1 hk with h | h
    · refine ⟨_, .head _, ?_⟩
      rw [h.2.2]
      by_cases h0 : s = .left
      · simp only [h0, ite_true]
      · simp only [h0, ite_false]; omega
    · exact ⟨_, .tail _ (.head _), h.2.2⟩

end CriticalFK.P1345
