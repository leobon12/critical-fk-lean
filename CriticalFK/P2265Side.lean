import CriticalFK.P2265Rim

/-! P2265, part 4: from the sides of a caller to the rim of a child (`rim_child`), and labels which stand on one side only, all in one run with the active slot (`Side1`: the outer side of a slice). -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P2265
open I01 S08 P799 P961 P965 P1153 P1374 P1645 P872 P1647 P1680 P2254

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {m : MosaicMarks} {n n' : S12.Address} {h : ℕ} {S : ℕ → List (ℕ × ℕ)}

/-- All labels are on one side s, or on the active slot, and the number is C + τ (height). -/
def Lone1 (b : SlotFrame) (S : List (ℕ × ℕ)) : Prop :=
  ∃ (s : F14.Side) (τ C : ℤ), (τ = 1 ∨ τ = -1) ∧ (∀ s' k d, Slot b s' S k d → s' = s ∧ 0 ≤ k ∧ d = C + τ * k) ∧ ∀ d, Has S b.active d → d = C + τ * (b.sideList s).length

theorem Lone1.nice {b : SlotFrame} {S : List (ℕ × ℕ)} (H : Lone1 b S) (w : ℤ) (s' : F14.Side) : Nice (fun o => o = 0) w (Lst b s' S) := by
  obtain ⟨s, τ, C, t, h1, h2⟩ := H
  refine ⟨τ, t, fun k d k' d' a a' => ⟨0, rfl, ?_, .inl rfl⟩⟩
  by_cases hs : s' = s
  · subst hs
    have : ∀ {k d}, Lst b s' S k d → d = C + τ * k := fun {k d} a => by
      rcases a with a | ⟨rfl, a⟩
      · exact (h1 _ _ _ a).2.2
      · exact h2 _ a
    rw [this a, this a']; ring
  · have : ∀ {k d}, Lst b s' S k d → k = (b.sideList s').length ∧ d = C + τ * (b.sideList s).length := fun {k d} a => by
      rcases a with a | ⟨rfl, a⟩
      · exact (hs (h1 _ _ _ a).1).elim
      · exact ⟨rfl, h2 _ a⟩
    rw [(this a).1, (this a').1, (this a).2, (this a').2]; ring

structure Side1 (p : PrimaryData Ω) (ω : Ω) (h : ℕ) (m : MosaicMarks) (S : ℕ → List (ℕ × ℕ)) (n : S12.Address) (t : MosaicTime) : Prop where
  live : Live p ω h m n t
  ev : ∀ᶠ j in atTop, AtS p ω h m n t j fun z => OldBoundary (Lb (S j)) z.disk ∧ Lone1 z.frame (S j)

theorem Side1.move {t t' : MosaicTime} (A : Side1 p ω h m S n t) (hl : Live p ω h m n t')
    (ho : (∀ᶠ j in atTop, stp p ω h m n t j < stp p ω h m n t' j) ∨ ∀ᶠ j in atTop, stp p ω h m n t j = stp p ω h m n t' j) : Side1 p ω h m S n t' := by
  refine ⟨hl, ?_⟩
  rcases ho with ho | ho
  · filter_upwards [A.live, hl, ho, A.ev] with j ⟨c, z, h1, h2, h3⟩ ⟨c', y, _, _, h4⟩ h5 h6
    obtain ⟨h6, s, τ, C, t, h7, h8⟩ := (AtS.iff h3).1 h6
    refine ⟨y, h4, old_state h1 h5.le h3 h4 h6, s, τ, C, t, fun s' k d a => ?_, fun d a => ?_⟩
    · refine h7 s' k d ?_
      rcases a with ⟨a1, a2⟩ | a
      · exact .inl ⟨a1, by rwa [← target_later h1 h3 h4]⟩
      · exact .inr ((side_later h1 h2 h5.le h3 h4 h6 s' k d).1 a).1
    · obtain ⟨r, -, r2⟩ := (active_later h1 h2 h5 h3 h4 h6 d).1 a
      obtain ⟨rfl, -, r3⟩ := h7 _ _ _ (.inr r2)
      rw [r3, sideLen_eq h4]
  · filter_upwards [A.ev, ho] with j h1 h2
    unfold AtS at h1 ⊢; rwa [← h2]

theorem Side1.look {t : MosaicTime} (A : Side1 p ω h m S n t) : Look p ω h m S n t := by
  obtain ⟨w, hw⟩ := Big.one (P := p.scale)
  refine ⟨w, hw, ?_⟩
  filter_upwards [A.ev] with j h1 z hz s
  exact (((AtS.iff hz).1 h1).2.nice (w j) s).mono (fun _ _ => trivial) le_rfl fun _ _ h => h

variable (E : Gen p ω h m)
include E

theorem Side1.cuts {t : MosaicTime} (A : Side1 p ω h m S n t) : Cuts p ω h m S n t := by
  obtain ⟨w, hw⟩ := Big.one (P := p.scale)
  refine ⟨A.ev.mono fun j ⟨z, h1, h2, _⟩ => ⟨z, h1, h2⟩, [fun _ => 0], w, hw, ?_, ?_, ?_⟩
  · simp only [List.mem_singleton, forall_eq]; exact .const n 0
  · simp only [List.mem_singleton, forall_eq]; exact fun n' H e he => rim_far E H.here.2 he
  · filter_upwards [A.ev] with j h1 z hz s
    exact (((AtS.iff hz).1 h1).2.nice (w j) s).mono (fun o ho => ⟨_, List.mem_singleton_self _, ho⟩) le_rfl fun _ _ h => .inl h

/-- **From a caller to the rim of a child**, as `P1647.Anch.child`. -/
theorem rim_child {i : ℕ} {r : MosaicRequest} (hr : (mosaicRequests h)[i]? = some r) (ha : r.address = n) (hj : r.isJump = true)
    (A : Cuts p ω h m S n (.beforeJump i)) (hb : ∀ᶠ j in atTop, ∃ z e, BornAt (p.finite j ω) (p.scale j) h m n n' i z e)
    (hl : ∀ᶠ j in atTop, 0 < (mosaicTrace (p.finite j ω) n').length)
    (hk : (∀ᶠ j in atTop, ∀ z e, jumpAt (p.finite j ω) (p.scale j) h m n i z e → ∃ s runs, e.step = .face s runs) ∨
      ∀ᶠ j in atTop, ∀ z e, jumpAt (p.finite j ω) (p.scale j) h m n i z e → ∃ s k, e.step = .bridge s k) : RL p ω h m S n' := by
  have both : ∀ᶠ j in atTop, ∃ c z e c', mosaicCaller (p.finite j ω) n = some c ∧ jumpAt (p.finite j ω) (p.scale j) h m n i z e ∧
      IsPeelEvent (p.finite j ω).2.1 z e ∧ mosaicCaller (p.finite j ω) n' = some c' ∧ c'.disk = e.child ∧
      0 < (mosaicTrace (p.finite j ω) n').length ∧ OldBoundary (Lb (S j)) z.disk ∧ OldBoundary (Lb (S j)) e.child := by
    filter_upwards [hb, hl, A.old] with j ⟨z, e, h1, c, h2, h3⟩ h4 h5
    obtain ⟨z', hz', hpe, -⟩ := step_data h2 h1.2
    cases h1.1.symm.trans hz'
    have h6 := (AtS.iff h1.1).1 h5
    obtain ⟨f, hf, he⟩ := (P659.event_sub hpe).1
    exact ⟨c, z, e, _, h2, h1, hpe, h3, P505.detachedCaller_disk _ _ _, h4, h6, oldBoundary_sub h6 hf he⟩
  rcases hk with hk | hk
  · refine .none E ?_
    filter_upwards [both, hk] with j ⟨c, z, e, c', h1, h2, h3, h4, h5, h6, h7, h8⟩ h9
    obtain ⟨s, runs, hs⟩ := h9 z e h2
    refine ⟨c', h4, h6, fun d hd hm => ?_⟩
    rw [h5] at hd
    exact face_child_new h3 h7 hs _ (old_mem h8 hm ⟨d, hd, rfl⟩) hm
  · have H : Parent p ω h m n n' := ⟨i, r, hr, ha, hj, by
      filter_upwards [hb, hk] with j ⟨z, e, h1⟩ h9
      obtain ⟨s, k, h3⟩ := h9 z e h1.1
      exact ⟨z, e, s, k, h1, h3⟩⟩
    obtain ⟨O, w, hw, up, far, ev⟩ := A.lay
    refine ⟨both.mono fun j ⟨c, z, e, c', h1, h2, h3, h4, h5, h6, h7, h8⟩ => ⟨c', h4, h6, h5 ▸ h8⟩, O, w, hw, fun o ho => .inr ⟨n, H, up o ho⟩, fun o ho => far o ho n' H, ?_⟩
    filter_upwards [both, hk, ev] with j ⟨c, z, e, c', h1, h2, h3, h4, h5, h6, h7, h8⟩ h9 h10 c'' z' hc R
    cases h4.symm.trans hc
    obtain ⟨s, k, hs⟩ := h9 z e h2
    refine turn_kid R ?_
    obtain ⟨τ, t, T⟩ := h10 z h2.1 s
    have place : ∀ {q d}, Rel c'.disk.boundary (S j) q d → Slot z.frame s (S j) (start (z.frame.sideList s).length k s + dir s * q) d := fun {q d} a => by
      rw [h5] at a
      exact .inr ((child_rel h3 hs _ _ _).1 a).1.1
    refine ⟨τ * dir s, by cases s <;> rcases t with rfl | rfl <;> simp [dir], fun q d q' d' a b => ?_⟩
    obtain ⟨o, o1, o2, o3⟩ := T _ _ _ _ (place a) (place b)
    exact ⟨o, o1, by rw [o2]; ring, o3⟩

end CriticalFK.P2265
