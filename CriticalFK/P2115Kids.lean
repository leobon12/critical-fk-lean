import CriticalFK.P2115Ctx
import CriticalFK.P1926Red
import CriticalFK.P1926Limit

/-! P2115: the roots and the disks cut off at designated jumps are callers of both lists; sweeps and terminals, both sequences at once. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical
namespace CriticalFK.P2115.Duo
open I01 S08 P965 P873 P1514 P1649 P1995
open P2069 (Stage Tick Loc Spot)
open P865 (isRing)

variable {D : Duo} {n : Bool × ℕ → S12.Address}

/-- The request number i on each side, with its address. -/
theorem req_at {i : ℕ} {r : MosaicRequest} (hr : (mosaicRequests (D.A false).h)[i]? = some r) (b : Bool) : ∃ r', (mosaicRequests (D.A b).h)[i]? = some r' ∧
    (∀ j, D.name i r.address.length (b,j) = r'.address) ∧ r'.isJump = r.isJump ∧ P866.moves r' = P866.moves r ∧ isRing r' = isRing r ∧ P866.explores r' = P866.explores r ∧
    r'.isChunk = r.isChunk ∧ r'.isSweep = r.isSweep := by
  obtain ⟨r', hr'⟩ := partner false b hr
  exact ⟨r', hr', name_full hr hr', (same_kind false b hr hr').2⟩

theorem cal_name {i k : ℕ} {r : MosaicRequest} (hr : (mosaicRequests (D.A false).h)[i]? = some r) (hk : k ≤ r.address.length) : D.Cal (D.name i k) := ⟨i, k, r, hr, hk, rfl⟩

/-- A request which explores its caller makes it a reader. -/
theorem rd_of {i : ℕ} {r : MosaicRequest} (hr : (mosaicRequests (D.A false).h)[i]? = some r) (he : P866.explores r = true) : D.Rd (D.name i r.address.length) :=
  ⟨cal_of hr, D.ev.2 fun b => .of_forall fun j => let ⟨r', h1, h2, _, _, _, h3, _⟩ := req_at hr b; ⟨i, r', h1, (h2 j).symm, h3.trans he⟩⟩

/-- A request with a place on the clock gives two cuts. -/
theorem ticks_of {i : ℕ} {r : MosaicRequest} (hr : (mosaicRequests (D.A false).h)[i]? = some r) (he : P866.moves r = true) :
    D.Cut (D.name i r.address.length) (D.tick (.first i)) ∧ D.Cut (D.name i r.address.length) (D.tick (.last i)) :=
  ⟨⟨_, rfl, D.ev.2 fun b => .of_forall fun j => let ⟨r', h1, h2, _, h3, _⟩ := req_at hr b; ⟨r', h1, (h2 j).symm, h3.trans he⟩⟩,
    ⟨_, rfl, D.ev.2 fun b => .of_forall fun j => let ⟨r', h1, h2, _, h3, _⟩ := req_at hr b; ⟨r', h1, (h2 j).symm, h3.trans he⟩⟩⟩

theorem cal_blue {i : ℕ} {r : MosaicRequest} (hr : (mosaicRequests (D.A false).h)[i]? = some r) : D.Cal fun _ => [] := by
  have : D.name i 0 = fun _ => [] := funext fun ⟨b, j⟩ => by
    obtain ⟨r', h, -⟩ := req_at hr b
    rw [name_at, nm_eq h]; rfl
  exact this ▸ cal_name hr (Nat.zero_le _)

/-- **The red root is a caller.** -/
theorem cal_red (D : Duo) : D.Cal fun _ => [0] := by
  obtain ⟨c, hc, hR⟩ := D.real
  have L := (D.E false).late
  obtain ⟨j, h1, h2⟩ := ((P1926.red_ev (m := (D.A false).m) L.set.ready.base L.set.ready.conv.good c).and hR).exists
  obtain ⟨r, hr, h3⟩ := P1596.mem_callers.1 (h1 h2)
  replace hr : r ∈ mosaicRequests (D.A false).h := hc ▸ hr
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hr
  have h4 := (P1596.mem_ancestors.1 h3).1
  have hl : 1 ≤ r.address.length := h4.length_le
  have h5 : D.nm false i 1 = [0] := by rw [nm_eq hi]; exact P1596.prefix_take h4
  have : D.name i 1 = fun _ => [0] := funext fun ⟨b, j⟩ => root_name false b hi hl h5
  exact this ▸ cal_name hi hl

/-- **Every designated jump cuts off a caller of both lists.** -/
theorem kid_at (hn : D.Cal n) {i : ℕ} (H : D.Jmp n i) : ∃ s, D.Cal (kid n s) ∧ ∀ᶠ z in D.F, D.tick (.first i) z = birthStep (D.Z z).x (n z) (s z) := by
  obtain ⟨c, hc, hR⟩ := D.real
  have L := (D.E false).late
  obtain ⟨r, hr, ha, hj⟩ := H (false,0)
  have hr : (mosaicRequests (D.A false).h)[i]? = some r := hr
  have ev : ∀ᶠ j in (D.U : Filter ℕ), ∃ b ∈ P1302.callers c, (b ≠ [] ∧ b ≠ [0] ∧ b.dropLast = r.address) ∧ P1302.childStep ((D.A false).stage j).x b = some (((D.A false).stage j).first i) := by
    filter_upwards [D.up (P1926.entered_ev (m := (D.A false).m) L.set.ready.base L.set.ready.conv.good L.set.ready.quiet c), D.up hR] with j h1 h2
    have hp := P2110.piece_eq (S := (D.A false).stage j) hr
    have h3 := h1 h2 _ (List.mem_of_getElem? (l := finiteMosaicPieces ((D.A false).p.finite j (D.A false).ω) ((D.A false).p.scale j) c.key.requests (D.A false).m) (i := i) (by rw [hc]; exact hp))
      (by rw [P865.request_eq]; exact hj)
    rw [P865.request_eq] at h3
    obtain ⟨b, h4, h5, h6⟩ := P1596.mem_entered.1 h3
    refine ⟨b, h4, h5, h6.trans ?_⟩
    unfold Stage.first; rw [hp]; rfl
  -- one name for all sizes
  obtain ⟨b, hb, ev⟩ : ∃ b ∈ P1302.callers c, ∀ᶠ j in (D.U : Filter ℕ), (b ≠ [] ∧ b ≠ [0] ∧ b.dropLast = r.address) ∧ P1302.childStep ((D.A false).stage j).x b = some (((D.A false).stage j).first i) := by
    have := (Ultrafilter.eventually_exists_mem_iff (f := D.U) (List.finite_toSet (P1302.callers c)) (P := fun b j => (b ≠ [] ∧ b ≠ [0] ∧ b.dropLast = r.address) ∧
      P1302.childStep ((D.A false).stage j).x b = some (((D.A false).stage j).first i))).1 ev
    exact this
  obtain ⟨r₁, h1, h2⟩ := P1596.mem_callers.1 hb
  replace h1 : r₁ ∈ mosaicRequests (D.A false).h := hc ▸ h1
  obtain ⟨i₁, hi₁⟩ := List.mem_iff_getElem?.1 h1
  have h4 := (P1596.mem_ancestors.1 h2).1
  have hl := h4.length_le
  have h5 : D.nm false i₁ b.length = b := by rw [nm_eq hi₁]; exact P1596.prefix_take h4
  obtain ⟨_, ⟨b1, b2, b3⟩, -⟩ := ev.exists
  have hm : D.Cal (D.name i₁ b.length) := cal_name hi₁ hl
  rcases parent hm with h | h | ⟨n', hn', s, h⟩
  · exact absurd (h5.symm.trans (congrFun h (false,0))) b1
  · exact absurd (h5.symm.trans (congrFun h (false,0))) b2
  have e1 : ∀ j, b = P873.child (n' (false,j)) (s (false,j)) := fun j => h5.symm.trans (congrFun h (false,j))
  -- the mother is n
  have e2 : n' = n := by
    have h6 : n' (false,0) = n (false,0) := by rw [← P1596.child_drop (n' (false,0)) (s (false,0)), ← e1 0, b3, ha]
    obtain ⟨i₂, k₂, r₂, g1, g2, rfl⟩ := hn'.1
    obtain ⟨i₃, k₃, r₃, g3, g4, rfl⟩ := hn
    funext ⟨b', j⟩
    exact (names_iff false b' g1 g3 g2 g4).2 h6
  subst e2
  refine ⟨s, h ▸ hm, ?_⟩
  obtain ⟨i', H', hb'⟩ := birth hn (h ▸ hm)
  have h7 : ∀ᶠ j in (D.U : Filter ℕ), D.tick (.first i) (false,j) = D.tick (.first i') (false,j) := by
    filter_upwards [ev, D.ev.1 hb' false] with j g1 g2
    rw [g2]
    have := g1.2
    rw [e1 j] at this
    exact (childStep_birth this).symm
  have h8 : ∀ᶠ z in D.F, D.tick (.first i) z = D.tick (.first i') z := by
    rcases (tick_le hn H.ticks.1 H'.ticks.1).and (tick_le hn H'.ticks.1 H.ticks.1) with q | q
    · exact q.mono fun z h => le_antisymm h.1 h.2
    · obtain ⟨j, g1, g2⟩ := (h7.and (D.ev.1 q false)).exists
      exact absurd ⟨g1.le, g1.ge⟩ g2
  exact (h8.and hb').mono fun z h => h.1.trans h.2

end CriticalFK.P2115.Duo
