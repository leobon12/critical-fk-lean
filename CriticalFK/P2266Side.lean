import CriticalFK.P2266Inner
import CriticalFK.P2266Outer

/-! P2266, part 9. The outer side of a slice of a ring against the rim of a fresh caller A (`outer_facts`). Its labels are new just after the jump, so A sees some of them only if it lies behind a later bridge; there they are one arc (`Track.down`, `outer_strip`). -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P2266
open I01 S08 P799 P965 P1645 P872 P865 P1514 P1647 P1648 P2254
open P873 (IsCentral child nameDarts)

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {m : MosaicMarks} {n A : S12.Address} {h i j0 : ℕ} {ε : ℚ} {a b : MosaicTime} {F G : ℕ → List (ℕ × ℕ)}

/-- **The sides just after the jump**: the new labels are one arc on the side of the ring. -/
theorem born_side (E : Gen p ω h m) (hi : (mosaicRequests h)[i]? = some (.chunk n ε a b)) (s₀ s : F14.Side) : Side p ω h m (Born p ω h m n i s₀) (way s₀) n (.afterJump i) s := by
  have hr : isRing (.chunk n ε a b) = true := rfl
  have hj : (MosaicRequest.chunk n ε a b).isJump = true := rfl
  have st := ring_state E.env hi hr
  dsimp only [MosaicRequest.address] at st
  have hn : Here p ω n := st.mono fun j ⟨c, z, e, s, runs, h1, _⟩ => ⟨c, h1⟩
  have cu : IsCut h n (.afterJump i) := .after hi rfl hj
  have V : Wn p ω h m n (.beforeJump i) (.afterJump i) := ⟨.before hi rfl hj, cu, (jump_vl E.env hi hj).mono fun j ⟨_, _, h3⟩ => by dsimp only [MosaicRequest.address] at h3; omega⟩
  have C := cls0 E n
  by_cases hs : s = s₀
  · subst hs
    refine ⟨_, _, fun j => lw p ω h m n s (.afterJump i) (.afterJump i) j + 1, QS.sweep E hn s V, C.addc (.low cu cu) 1, ?_⟩
    filter_upwards [st, V.le] with j ⟨c, z, e, s', runs, h1, h2, h3, h4, h5, h6, h7, h8⟩ hl
    have hS : Born p ω h m n i s j = _ := newLabels_eq (s0 := s) h3.1 h5
    refine (AtS.iff h5).2 ⟨(sweep_side h1 h2 hl h3.1 h5 s hS).1, fun k d => ?_⟩
    rw [ext_sweep h1 h2 hl h3.1 h5 s hS s k d]
    simp only [lw, lowAt, low_self, true_and]
    refine and_congr_right fun _ => and_congr_right fun _ => ?_
    have : way s * dir s = -1 := by cases s <;> simp [way, dir]
    rw [this]
  · refine ⟨_, _, fun _ => 0, QS.empty E hn s, .const n 0, ?_⟩
    filter_upwards [st, V.le] with j ⟨c, z, e, s', runs, h1, h2, h3, h4, h5, h6, h7, h8⟩ hl
    have hS : Born p ω h m n i s₀ j = _ := newLabels_eq (s0 := s₀) h3.1 h5
    refine (AtS.iff h5).2 ⟨(sweep_side h1 h2 hl h3.1 h5 s₀ hS).1, fun k d => ?_⟩
    rw [ext_sweep h1 h2 hl h3.1 h5 s₀ hS s k d]
    constructor
    · rintro ⟨h9, _⟩; exact (hs h9).elim
    · rintro ⟨h9, h10, _⟩; omega

/-- **The outer side.** -/
theorem outer_facts (W : Goal p ω h m A j0 G) (hi : (mosaicRequests h)[i]? = some (.chunk n ε a b)) :
    Facts p.scale (fun j => chartInterface (p.finite j ω) (p.scale j) h m (i, true, 0)) G (Turn p.scale (fun j => chartInterface (p.finite j ω) (p.scale j) h m (i, true, 0)) G) := by
  have E := W.gen.env
  have hr : isRing (.chunk n ε a b) = true := rfl
  have hj : (MosaicRequest.chunk n ε a b).isJump = true := rfl
  have hF := (P2181.slice_full E W.marks.slice hi (.inr ⟨n, ε, a, b, rfl⟩) (k := 0) (by omega)).1
  have T := typ_of E.set
  have hn : Named (mosaicRequests h) n := jump_named E hi hj
  have w0 : IsLab (mosaicRequests h) n (.last i) := ⟨_, hi, rfl, .inr (.inl hj)⟩
  have V := jump_vl E hi hj
  have mem := outer_mem E hi hr
  dsimp only [MosaicRequest.address] at V mem
  by_cases e2 : ∃ s, Under (child n s) A
  · obtain ⟨s, hu⟩ := e2
    have hoc : Occurs (mosaicRequests h) (child n s) := W.occurs.up hu
    obtain ⟨s₀, hs⟩ := ring_side E hi hr
    have near : (∀ᶠ j in atTop, stp p ω h m n (.afterJump i) j ≤ birthStep (p.finite j ω) n s) →
        Facts p.scale (fun j => chartInterface (p.finite j ω) (p.scale j) h m (i, true, 0)) G (Turn p.scale (fun j => chartInterface (p.finite j ω) (p.scale j) h m (i, true, 0)) G) := by
      intro k
      have hf : ∀ a, MosaicRequest.terminal A .start ≠ .fresh a := by rintro a h; cases h
      have K : Track p ω h m (Born p ω h m n i s₀) (way s₀) A :=
        Track.down W.gen hu (Side.kid W.gen (.after hi rfl hj) (born_side W.gen hi s₀) W.get term_cen hf hu k) W.get term_cen hf .refl
      rcases K with ⟨n₁, _, K⟩ | K
      · exact outer_strip W.gen W.marks hi ((trace_pos E hn).mono fun j ⟨c, h1, _⟩ => ⟨c, h1⟩) hs K W.list
      · refine W.off hF ?_
        filter_upwards [K, W.fresh, outer_num E hi hs, trace_pos E W.named] with j ⟨_, h1⟩ h2 ⟨_, h3⟩ ⟨c, h4, _⟩ v hv
        obtain ⟨⟨v', d⟩, h5, rfl⟩ := List.mem_map.1 hv
        obtain ⟨d0, ⟨d1, _, h6⟩, _⟩ := ((h3 v' d).1).1 ⟨d, rfl, h5⟩
        rw [rimB_eq h4]
        exact h1 c h4 (h2 c h4) v' (List.mem_map.2 ⟨_, h6, rfl⟩)
    rcases order T hn (u := .last i) (w := .birth s) w0 hoc with k | k | k
    · exact near (by filter_upwards [k, V] with j a b; change _ < birthStep _ _ _ at a; omega)
    · exact near (by filter_upwards [k, V] with j a b; change _ = birthStep _ _ _ at a; omega)
    · refine W.none_down hF hu ?_
      filter_upwards [mem, k, V] with j ⟨c, z, w, h1, h2, h3, h4, h5⟩ h6 h9 c' h7 v hv d hd e
      obtain ⟨e', c1, -, -, -, k1, k2, -⟩ := birth_data h7
      rw [← nameDarts_eq h7, k1] at hd
      obtain ⟨d', hd', h10⟩ := slot_of (h5 _ hv).1
      obtain rfl := P656.sideNumber_injective (h10.trans e.symm)
      change birthStep _ _ _ < _ at h6
      exact Set.disjoint_left.mp (at_st h1 (by omega)) (k2 hd) ⟨w, h3, hd'⟩
  · refine W.off hF ?_
    filter_upwards [mem, sit_ev T, E.adm, trace_pos E W.named] with j ⟨c, z, w, h1, h2, h3, h4, h5⟩ S hA ⟨c', h6, _⟩ v hv hm
    rw [rimB_eq h6] at hm
    have hy := P874.requestState_zero h6
    rcases nest S (births_of S (adm_of hA).unique) hn W.named with k | k | k | k
    · exact (h5 v hv).2 (none_above S W.named h1 h2 h3 (by omega) hy (.inl ⟨k.symm, Nat.zero_le _⟩) (h5 v hv).1 hm)
    · exact e2 k
    · exact (h5 v hv).2 (none_above S W.named h1 h2 h3 (by omega) hy (.inr k) (h5 v hv).1 hm)
    · obtain ⟨d, hd, e⟩ := mem_name h1 h3 (h5 v hv).1
      obtain ⟨d', hd', e'⟩ := mem_name h6 hy hm
      obtain rfl := P656.sideNumber_injective (e.trans e'.symm)
      exact Set.disjoint_left.mp k hd hd'

end CriticalFK.P2266
