import CriticalFK.P2133Plan
import CriticalFK.P2129Ports
import CriticalFK.P1291Resume

/-! P2238: tree runs seen in the list of labels on the rim (`run_of`), and the slots of a sweep or of a terminal disk as consecutive places on the rim of ONE disk of the
exploration (`reads`). -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2238
open I01 S03 S08 P1856 P2051 P2129 P2133 P656
open P865 (request_eq)

section disk
variable {n : ℕ+} {M : ST1.Decorated n}

/-- A stretch of the rim whose labels have their other sides on the rim too. -/
theorem run_of {D : EmbeddedDisk M} (f : P1118.Fit D) {L i : ℕ} (h0 : 0 < D.filling.1) (hL : L ≤ D.filling.1)
    (h : ∀ r < L, ∃ t, D.boundary[(r+i) % D.filling.1]? = some (sideNumber (bs M t)) ∧ sideNumber (bs M (op M t)) ∈ D.boundary) : D.filling ∈ TreeRun L := by
  refine ⟨hL, i % D.filling.1, Nat.mod_lt _ h0, fun r hr => ?_⟩
  rw [Nat.add_mod_mod]
  obtain ⟨t, h1, h2⟩ := h r hr
  obtain ⟨a, ha⟩ := P490.bd_exists D.filling.2 h0 ((r+i) % D.filling.1)
  refine ⟨a, ha, ?_⟩
  rw [boundary_get_eq D (Nat.mod_lt _ h0) ha] at h1
  have h3 : D.dart a = bs M t := sideNumber_injective (Option.some.inj h1)
  obtain ⟨d, hd, h4⟩ := P1312.mem_boundary.1 h2
  have h5 : D.dart (diskFlip D.filling.2 a) = D.dart d := by
    rw [f.exact.1 a, h3, flip_bs]; exact (sideNumber_injective h4).symm
  rw [f.injective h5]; exact hd

/-- Change of the root turns the rim, whatever the number. -/
theorem reroot_rotate (D : EmbeddedDisk M) (i : ℕ) : ∃ j, (D.rerootAt i).boundary = D.boundary.rotate j := by
  have hit : ∀ {u}, boundaryDart D.filling.2 i = some u → ∀ j, boundaryDart D.filling.2 (j + i) = some ((diskNext D.filling.2)^[j] u) := by
    intro u hu j
    induction j with
    | zero => rw [Nat.zero_add]; exact hu
    | succ j ih => rw [show j + 1 + i = j + i + 1 by omega, (P160.boundary_some ih).2, Function.iterate_succ_apply']
  unfold EmbeddedDisk.rerootAt
  split
  · next h =>
    refine ⟨i, atRoot_boundary D (E := ⟨D.filling.1, h.choose⟩) (r := h.choose_spec.choose) ?_⟩
    obtain ⟨u, hu, hf, hn, hc, hb⟩ := h.choose_spec.choose_spec
    exact ⟨rfl, hf, hn, hc, fun j hj => (hb j hj).trans (by rw [P160.boundary_mod, hit hu])⟩
  · exact ⟨0, by simp⟩
end disk

/-! ### Frames -/

theorem rim_left {b : SlotFrame} {m v : ℕ} (h : (v,m) ∈ sideLabels b .left) : m < (frameRim b).length ∧ (frameRim b)[m]? = some v := by
  have h1 := List.mem_zipIdx_iff_getElem?.1 h
  dsimp only [SlotFrame.sideList] at h1
  have h2 := (List.getElem?_eq_some_iff.1 h1).1
  refine ⟨by simp [frameRim] at h2 ⊢; omega, ?_⟩
  unfold frameRim
  rw [← List.cons_append, List.getElem?_append_left h2]; exact h1

theorem rim_right {b : SlotFrame} {m v : ℕ} (h : (v,m) ∈ sideLabels b .right) :
    m < (frameRim b).length ∧ (frameRim b)[((frameRim b).length - m) % (frameRim b).length]? = some v := by
  have h1 := List.mem_zipIdx_iff_getElem?.1 h
  dsimp only [SlotFrame.sideList] at h1
  have h2 := (List.getElem?_eq_some_iff.1 h1).1
  have hN : (frameRim b).length = b.left.length + b.right.length + 2 := by simp [frameRim]; omega
  simp only [List.length_cons, List.length_reverse] at h2
  refine ⟨by omega, ?_⟩
  rcases m with _ | m
  · rw [Nat.sub_zero, Nat.mod_self]; exact h1
  · rw [Nat.mod_eq_of_lt (by omega), hN]
    rw [List.getElem?_cons_succ, List.getElem?_reverse (by omega)] at h1
    rw [show b.left.length + b.right.length + 2 - (m+1) = (b.left.length + (b.right.length - 1 - m) + 1) + 1 by omega]
    unfold frameRim
    rw [List.getElem?_cons_succ, List.getElem?_append_right (by rw [List.length_reverse]; omega), List.length_reverse,
      show b.left.length + (b.right.length - 1 - m) + 1 - b.left.length = (b.right.length - 1 - m) + 1 by omega, List.getElem?_cons_succ]
    exact h1

/-! ### One piece -/
section scene
variable {S : Scene}

/-- The slots of the piece k on the side y stand at consecutive places of the rim of the disk of z, in one of the two directions. -/
structure Reads (S : Scene) (k y : ℕ) (z : PeelState S.map) : Prop where
  fit : P1118.Fit z.disk
  on : ∀ y' b v, Slot S k y' b v → v ∈ z.disk.boundary
  both : (∀ m v, Slot S k y m v → m < z.disk.filling.1) ∧
     ∀ a L, (∃ v, Slot S k y (a + L - 1) v) → ∃ i, ∀ r < L, ∃ m, a ≤ m ∧ m < a + L ∧ ∀ v, Slot S k y m v → z.disk.boundary[(r+i) % z.disk.filling.1]? = some v

theorem Reads.lt {k y z} (R : Reads S k y z) {m v} (h : Slot S k y m v) : m < z.disk.filling.1 := R.both.1 m v h

theorem mem_addrs {r : MosaicRequest} {i : ℕ} (h : (rq S)[i]? = some r) : r.address ∈ addrs S.code := by
  unfold addrs
  exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨r, List.mem_of_getElem? h, (List.mem_inits _ _).2 (List.prefix_refl _)⟩))

theorem reads (hF : S.Fit) {k y b v : ℕ} (h : Slot S k y b v) : ∃ a ∈ addrs S.code, ∃ l z, mosaicState S.real.sample a l = some z ∧ Reads S k y z := by
  obtain ⟨i, r, H, ⟨n, t, u, rfl⟩ | ⟨n, t, rfl⟩⟩ := num_of_slot h
  · obtain ⟨z, w, W⟩ := H.swept hF
    refine ⟨n, mem_addrs H.2, _, z, W.before, P1118.state_fit W.before, fun y' b' v' h' => ?_, ?_⟩
    · exact label_on W.before W.alive ((W.inp _ _ _).1 ((H.slot_sweep _ _ _).1 h')).2.1
    obtain ⟨i₀, hi⟩ := valid_frameRim (W.alive.valid W.before)
    have hN : (frameRim z.frame).length = z.disk.filling.1 := by rw [← hi, List.length_rotate, boundary_length]
    have get : ∀ j < z.disk.filling.1, (frameRim z.frame)[j]? = z.disk.boundary[(j + i₀) % z.disk.filling.1]? := fun j hj => by
      rw [← hi, List.getElem?_rotate (by rwa [boundary_length]), boundary_length]
    have inp : ∀ m v, Slot S k y m v → (v,m) ∈ sideLabels z.frame (P1793.sd y) := fun m v h' => ((W.inp _ _ _).1 ((H.slot_sweep _ _ _).1 h')).2.1
    generalize P1793.sd y = s at inp
    cases s with
    | left =>
      have hl : ∀ m v, Slot S k y m v → m < z.disk.filling.1 := fun m v h' => hN ▸ (rim_left (inp m v h')).1
      refine ⟨hl, fun a L _ => ⟨a + i₀, fun r hr => ⟨a + r, by omega, by omega, fun v' h' => ?_⟩⟩⟩
      rw [show r + (a + i₀) = a + r + i₀ by omega, ← get _ (hl _ _ h')]
      exact (rim_left (inp _ _ h')).2
    | right =>
      have hl : ∀ m v, Slot S k y m v → m < z.disk.filling.1 := fun m v h' => hN ▸ (rim_right (inp m v h')).1
      refine ⟨hl, fun a L ⟨v₁, h₁⟩ => ⟨z.disk.filling.1 - (a + L - 1) + i₀, fun r hr => ⟨a + L - 1 - r, by omega, by omega, fun v' h' => ?_⟩⟩⟩
      have h2 := hl _ _ h₁
      have h3 := (rim_right (inp _ _ h')).2
      rw [hN, get _ (Nat.mod_lt _ (by omega)), Nat.mod_add_mod] at h3
      rw [show r + (z.disk.filling.1 - (a + L - 1) + i₀) = z.disk.filling.1 - (a + L - 1 - r) + i₀ by omega]
      exact h3
  · obtain ⟨D, hD, f, -⟩ := H.term hF
    obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 ((adm hF).valid i _ H.2).2.2.1
    have hz' : mosaicState S.real.sample n (pc S i (.terminal n t)).first = some z := hz
    obtain ⟨j, hj⟩ : ∃ j, D.boundary = z.disk.boundary.rotate j := by
      have h1 := hD
      unfold MosaicPiece.terminalCell at h1
      rw [hz, Option.map_some] at h1
      split_ifs at h1
      · exact ⟨0, by rw [← Option.some.inj h1]; simp⟩
      · rw [← Option.some.inj h1]; exact reroot_rotate _ _
    have hl : ∀ m v, Slot S k y m v → m < z.disk.filling.1 := fun m v h' => by
      have := (List.getElem?_eq_some_iff.1 ((H.slot_term hD _ _ _).1 h').2).1
      rwa [hj, List.length_rotate, boundary_length] at this
    refine ⟨n, mem_addrs H.2, _, z, hz', P1118.state_fit hz', fun y' b' v' h' => ?_, hl, fun a L _ => ⟨a + j, fun r hr => ⟨a + r, by omega, by omega, fun v' h' => ?_⟩⟩⟩
    · have := List.mem_of_getElem? ((H.slot_term hD _ _ _).1 h').2
      rwa [hj, List.mem_rotate] at this
    · have h1 := ((H.slot_term hD _ _ _).1 h').2
      rw [hj, List.getElem?_rotate (by rw [boundary_length]; exact hl _ _ h'), boundary_length] at h1
      rw [show r + (a + j) = a + r + j by omega]; exact h1

/-- **Behind a slot lies a triangle of the piece, or the other side of the edge is at a slot too.** -/
theorem behind_or (hF : S.Fit) {t : Fl S} {k y b : ℕ} (hs : Slot S k y b (label S t)) :
    (∃ c, Behind S c k y b) ∨ ∃ y' b', Slot S k y' b' (label S (opp S t)) := by
  obtain ⟨i, r, H, hr⟩ := num_of_slot hs
  obtain ⟨h2, h3⟩ := (H.slot_iff hF hr t).1 ⟨y, b, hs⟩
  have h4 : bs S.map (opp S t) ∈ Cs S i r := by rw [opp_bs]; exact cons_flip.2 h2
  by_cases h5 : .inl (opp S t) ∈ Cs S i r
  · obtain ⟨c, h6, h7⟩ := (H.place _).2 (H.cons_side hF hr h5)
    exact .inl ⟨c, h6, _, h7, by rwa [opp_opp]⟩
  · exact .inr ((H.slot_iff hF hr _).2 ⟨h4, h5⟩)
end scene
end CriticalFK.P2238
