import CriticalFK.P1884Slice

/-! P1884: the rims of the two roots (`rim_blue`, `rim_red`) and of the disk behind a designated ring (`rim_ring`), by `rim_of_sl`. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1884
open I01 S08 P1649 P872 P873 P1514 P1801
open P866 hiding sideLen sourceAt
open P965 (allEnds endOf sideLen innerBefore)
open P1800 (labels labels_mem port_mem)
open P1804 (st sp st_eq sp_eq)
open P865 (firstAt firstAt_eq request_eq adm_of isRing ring_jump)

variable {c : FiniteChartCode} {A B : Smp c} {v v' w w' e e' δ k : ℕ} {n a : S12.Address} {i j : ℕ} {r r' : MosaicRequest} {s : BoundaryPort} {x : PalmSample}

/-- The makers of a slot. -/
theorem source_cases (A : Smp c) (hs : s ∈ prts c) (ho : s.2.1 = true) (hv : (v, δ) ∈ A.I s) :
    (∃ t u, (P865.reqs c)[s.1]? = some (.central t u)) ∨
    (∃ n r, Op c n s.1 r ∧ ¬ Bd A.x n (A.T s.1) v ∧ Bd A.x n (A.U s.1) v) ∨
    ∃ r, (P865.reqs c)[s.1]? = some r ∧ isRing r = true ∧ s.2.2 = 1 := by
  obtain ⟨j, o, k⟩ := s
  obtain rfl : o = true := ho
  obtain ⟨jl, hk⟩ := port_shape hs
  obtain ⟨r, hj⟩ : ∃ r, (P865.reqs c)[j]? = some r := ⟨_, List.getElem?_eq_getElem jl⟩
  dsimp only at hk ⊢
  have ring : isRing r = true → (∃ n r, Op c n j r ∧ ¬ Bd A.x n (A.T j) v ∧ Bd A.x n (A.U j) v) ∨ ∃ r, (P865.reqs c)[j]? = some r ∧ isRing r = true ∧ k = 1 := by
    intro hr
    rcases hk with rfl | rfl
    · have h : Op c r.address j r := ⟨hj, rfl, .inr (ring_jump hr).1⟩
      obtain ⟨_, _, _, -, -, h1, h2, -⟩ := ring_new A h hr hv
      exact .inl ⟨_, r, h, h1, h2⟩
    · exact .inr ⟨r, hj, hr, rfl⟩
  have hin := hv
  unfold Smp.I at hin
  cases hr : r with
  | central t u => exact .inl ⟨t, u, hr ▸ hj⟩
  | sweep a t u =>
    have h : Op c a j r := ⟨hj, by rw [hr]; rfl, .inl (by rw [hr]; rfl)⟩
    have := sweep_new A h (by rw [hr]; rfl) hk hv
    exact .inr (.inl ⟨a, r, h, this.1, this.2.1⟩)
  | face a ε => exact .inr (ring (by rw [hr]; rfl))
  | chunk a ε t u => exact .inr (ring (by rw [hr]; rfl))
  | bridge a ε => subst hr; rw [P1647.interface_eq A.x A.P hj] at hin; unfold MosaicPiece.outputs at hin; rw [request_eq] at hin; simp at hin
  | fresh a => subst hr; rw [P1647.interface_eq A.x A.P hj] at hin; unfold MosaicPiece.outputs at hin; rw [request_eq] at hin; simp at hin
  | terminal a t => subst hr; rw [P1647.interface_eq A.x A.P hj] at hin; unfold MosaicPiece.outputs at hin; rw [request_eq] at hin; simp at hin

/-! ### Roots -/

def Mc (c : FiniteChartCode) (k : ℕ) (s : BoundaryPort) : Prop := (∃ t u, (P865.reqs c)[s.1]? = some (.central t u)) ∧ s.2.2 = k

theorem root_loc (hN : P1629.Normal c) (A : Smp c) (hs : s ∈ prts c) (ho : s.2.1 = true) (hv : v ∈ A.L s) :
    (v ∈ rim A.x [] → Mc c 0 s) ∧ (v ∈ rim A.x [0] → Mc c 1 s) := by
  have hp := cut_ex hN A.hx
  obtain ⟨δ, hd⟩ := unlab hv
  rcases source_cases A hs ho hd with ⟨t, u, hj⟩ | ⟨n, r, h, h1, h2⟩ | ⟨r, hj, hr, hk⟩
  · obtain ⟨j, o, k⟩ := s
    obtain rfl : o = true := ho
    obtain ⟨g1, g2⟩ := central_slot A hp hj
    have dis : v ∈ rim A.x [] → v ∉ rim A.x [0] := fun h h' => by
      obtain ⟨d, hd, hm⟩ := P1804.caller_of_rim h
      obtain ⟨d1, h1, h2⟩ := P1647.slot_of hm
      exact Set.disjoint_left.1 (P1804.roots_disjoint hd) (P1804.dart_of_rim h h2) (P1804.dart_of_rim h' h2)
    rcases (port_shape hs).2 with hk | hk <;> dsimp only at hk <;> subst hk
    · exact ⟨fun _ => ⟨⟨t, u, hj⟩, rfl⟩, fun h => (dis (g1 _ _ hd).mem h).elim⟩
    · exact ⟨fun h => (dis h (g2 _ _ hd).mem).elim, fun _ => ⟨⟨t, u, hj⟩, rfl⟩⟩
  · obtain ⟨H, hlt, sT, -⟩ := h.states A
    obtain ⟨n1, n2⟩ := P1793.central_no H h2 (off_new H hlt.le sT h2 h1)
    exact ⟨fun h => (n1 h).elim, fun h => (n2 h).elim⟩
  · obtain ⟨j, o, k⟩ := s
    obtain rfl : o = true := ho
    dsimp only at hk hj; subst hk
    obtain ⟨z, e, s, runs, k1, k2, -, k4, k5⟩ := inner_slot A hj hr
    have hm := (k5 _ _ hd).mem
    obtain ⟨-, n1, n2⟩ := inner_off k1 k2 hm (k4 _ hm)
    exact ⟨fun h => (n1 h).elim, fun h => (n2 h).elim⟩

/-- Begin and end of a slice. -/
abbrev Smp.st (A : Smp c) (j : ℕ) : ℕ := P1804.st A.x A.P A.m (P865.reqs c) j
abbrev Smp.sp (A : Smp c) (j : ℕ) : ℕ := P1804.sp A.x A.P A.m (P865.reqs c) j

theorem root_sep (hS : Steady c) (hN : P1629.Normal c) (A B : Smp c) {s t : BoundaryPort} (hs : s.2.1 = true) (ht : t.2.1 = true) (Ms : Mc c k s) (Mt : Mc c k t) (hne : s ≠ t) :
    A.sp s.1 ≤ A.st t.1 ∧ B.sp s.1 ≤ B.st t.1 ∨ A.sp t.1 ≤ A.st s.1 ∧ B.sp t.1 ≤ B.st s.1 := by
  obtain ⟨j, o, k1⟩ := s
  obtain ⟨j', o', k2⟩ := t
  obtain ⟨⟨t, u, hj⟩, h1⟩ := Ms
  obtain ⟨⟨t', u', hj'⟩, h2⟩ := Mt
  dsimp only at hs ht h1 h2 hj hj' ⊢
  subst hs; subst ht; subst h1; subst h2
  have hjj : j ≠ j' := by rintro rfl; exact hne rfl
  have one : ∀ A : Smp c, (A.sp j ≤ A.st j' ∨ A.sp j' ≤ A.st j) ∧ A.st j < A.sp j ∧ A.st j' < A.sp j' := by
    intro A
    have hs := A.adm.separate j _ j' _ hj hj' hjj
    unfold MosaicPiece.Separate at hs
    rw [request_eq, request_eq] at hs
    unfold Smp.st Smp.sp
    obtain ⟨pair, hp⟩ := cut_ex hN A.hx
    refine ⟨by rw [st_eq hj, st_eq hj', sp_eq hj, sp_eq hj']; exact hs, ?_, ?_⟩
    · rw [st_eq hj, sp_eq hj]; exact (P1648.central_read hj (A.valid hj) hp).1
    · rw [st_eq hj', sp_eq hj']; exact (P1648.central_read hj' (A.valid hj') hp).1
  have f0 : ∀ {i t u}, (P865.reqs c)[i]? = some (.central t u) → firstStep c A.x A.P A.m i = 0 := fun h => by rw [P1803.firstStep_eq h, firstAt_eq h]; rfl
  have a1 := (walk hS A B).ring j j' _ _ hj hj' rfl rfl rfl rfl (by rw [f0 hj, f0 hj'])
  simp only [← P1804.st_slice] at a1
  have a1 : A.st j ≤ A.st j' ↔ B.st j ≤ B.st j' := a1
  have := one A; have := one B
  omega

theorem rim_blue (hS : Steady c) (hN : P1629.Normal c) (hC : Cover c) (hK : Known c []) (A B : Smp c) : RimS A B [] := by
  refine rim_of_sl (rev := false) (M := Mc c 0) (o := fun s => A.st s.1) (h := fun s => A.sp s.1) (o' := fun s => B.st s.1) (h' := fun s => B.sp s.1)
    ⟨fun s hs ho v hv => (root_loc hN A hs ho hv).1, fun s hs ho v hv => (root_loc hN B hs ho hv).1, ?_, ?_, fun s t h1 h2 h3 h4 h5 => root_sep hS hN A B h1 h2 h3 h4 h5⟩ hC hK
  · rintro ⟨j, o, k⟩ ho ⟨⟨t, u, hj⟩, hk⟩
    dsimp only at ho hk hj; subst ho; subst hk
    exact (central_slot A (cut_ex hN A.hx) hj).1
  · rintro ⟨j, o, k⟩ ho ⟨⟨t, u, hj⟩, hk⟩
    dsimp only at ho hk hj; subst ho; subst hk
    exact (central_slot B (cut_ex hN B.hx) hj).1

theorem rim_red (hS : Steady c) (hN : P1629.Normal c) (hC : Cover c) (hK : Known c [0]) (A B : Smp c) : RimS A B [0] := by
  refine rim_of_sl (rev := true) (M := Mc c 1) (o := fun s => innerBefore (centralPanel A.x) (A.st s.1)) (h := fun s => innerBefore (centralPanel A.x) (A.sp s.1))
    (o' := fun s => innerBefore (centralPanel B.x) (B.st s.1)) (h' := fun s => innerBefore (centralPanel B.x) (B.sp s.1))
    ⟨fun s hs ho v hv => (root_loc hN A hs ho hv).2, fun s hs ho v hv => (root_loc hN B hs ho hv).2, ?_, ?_, fun s t h1 h2 h3 h4 h5 =>
      (root_sep hS hN A B h1 h2 h3 h4 h5).imp (fun h => ⟨P1648.inner_mono _ h.1, P1648.inner_mono _ h.2⟩) fun h => ⟨P1648.inner_mono _ h.1, P1648.inner_mono _ h.2⟩⟩ hC hK
  · rintro ⟨j, o, k⟩ ho ⟨⟨t, u, hj⟩, hk⟩
    dsimp only at ho hk hj; subst ho; subst hk
    exact (central_slot A (cut_ex hN A.hx) hj).2
  · rintro ⟨j, o, k⟩ ho ⟨⟨t, u, hj⟩, hk⟩
    dsimp only at ho hk hj; subst ho; subst hk
    exact (central_slot B (cut_ex hN B.hx) hj).2

/-! ### The disk behind a ring -/

/-- The inner sides of the slices of the ring at the operation `i0`. -/
def Mr (A : Smp c) (n : S12.Address) (i0 : ℕ) (s : BoundaryPort) : Prop :=
  s.2.2 = 1 ∧ ∃ r, (P865.reqs c)[s.1]? = some r ∧ isRing r = true ∧ r.address = n ∧ A.T s.1 = A.T i0

/-- What is known of the ring at one sample. -/
structure Behind (A : Smp c) (n a : S12.Address) (i0 : ℕ) (σ : F14.Side) (runs : List ℕ) : Prop where
  ev : ∃ z e, mosaicState A.x n (A.T i0) = some z ∧ (mosaicTrace A.x n)[A.T i0]? = some e ∧ e.step = .face σ runs ∧
    rim A.x a = e.child.boundary ∧ ∀ v ∈ e.child.boundary, v ∉ z.disk.boundary

theorem ring_loc (A : Smp c) {i0 : ℕ} {σ : F14.Side} {runs : List ℕ} (hn : P865.Occurs (P865.reqs c) n) (R : Behind A n a i0 σ runs) (hs : s ∈ prts c) (ho : s.2.1 = true) (hv : v ∈ A.L s)
    (hr : v ∈ rim A.x a) : Mr A n i0 s := by
  obtain ⟨z, e, k1, k2, k3, k4, k5⟩ := R.ev
  rw [k4] at hr
  have hv0 := k5 _ hr
  obtain ⟨δ, hd⟩ := unlab hv
  rcases source_cases A hs ho hd with ⟨t, u, hj⟩ | ⟨n', r, h, h1, h2⟩ | ⟨r, hj, hr', hk⟩
  · obtain ⟨-, n1, n2⟩ := inner_off k1 k2 hr hv0
    have hp : ∃ pair, embeddedCut (markedLoop A.x) = some pair := by obtain ⟨d, hd⟩ := (P1793.alive_step k2).1; exact P865.cut_of hd
    obtain ⟨j, o, k⟩ := s
    obtain rfl : o = true := ho
    obtain ⟨g1, g2⟩ := central_slot A hp hj
    rcases (port_shape hs).2 with hk | hk <;> dsimp only at hk <;> subst hk
    · exact (n1 (g1 _ _ hd).mem).elim
    · exact (n2 (g2 _ _ hd).mem).elim
  · obtain ⟨H, hlt, sT, -⟩ := h.states A
    exact (P1793.inner_no A.adm h.occ hn H h2 (off_new H hlt.le sT h2 h1) k1 k2 hv0 hr).elim
  · obtain ⟨j, o, k⟩ := s
    obtain rfl : o = true := ho
    dsimp only at hk hj; subst hk
    obtain ⟨z', e', s, runs, q1, q2, -, q4, q5⟩ := inner_slot A hj hr'
    have hm := (q5 _ _ hd).mem
    have hop : Op c r.address j r := ⟨hj, rfl, .inr (ring_jump hr').1⟩
    obtain ⟨h1, h2⟩ := inner_only A.adm hn hop.occ k1 k2 hr hv0 q1 q2 hm (q4 _ hm)
    exact ⟨rfl, r, hj, hr', h1, h2⟩

theorem ring_spot (A : Smp c) {i0 : ℕ} {σ : F14.Side} {runs : List ℕ} (R : Behind A n a i0 σ runs) (ho : s.2.1 = true) (Ms : Mr A n i0 s) :
    ∀ v δ, (v, δ) ∈ A.I s → Spot (rim A.x a) true (lowIn A s.1 σ runs) (topIn A s.1 σ runs) v δ := by
  obtain ⟨z, e, k1, k2, k3, k4, k5⟩ := R.ev
  obtain ⟨j, o, k⟩ := s
  obtain ⟨hk, r, hj, hr, rfl, hT⟩ := Ms
  dsimp only at ho hk hj hT; subst ho; subst hk
  obtain ⟨z', e', s, runs', q1, q2, q3, -, q5⟩ := inner_slot A hj hr
  rw [hT] at q1 q2
  cases k2.symm.trans q2
  cases k3.symm.trans q3
  rw [k4]; exact q5

theorem rim_ring (hS : Steady c) (hC : Cover c) (hK : Known c a) (hn : P865.Occurs (P865.reqs c) n) {i0 : ℕ} (h0 : Op c n i0 r) (hr0 : isRing r = true)
    {σ : F14.Side} {runs runs' : List ℕ} (R : Behind A n a i0 σ runs) (R' : Behind B n a i0 σ runs') : RimS A B a := by
  have pass : ∀ {s}, Mr A n i0 s ↔ Mr B n i0 s := fun {s} => by
    refine and_congr_right fun _ => exists_congr fun r' => and_congr_right fun h1 => and_congr_right fun h2 => and_congr_right fun h3 => ?_
    exact time_eq hS h1 h0.1 h3 h0.2.1 (P1803.moves_of (.inr (ring_jump h2).1)) h0.moves
  refine rim_of_sl (rev := true) (M := Mr A n i0) (o := fun s => lowIn A s.1 σ runs) (h := fun s => topIn A s.1 σ runs) (o' := fun s => lowIn B s.1 σ runs')
    (h' := fun s => topIn B s.1 σ runs') ⟨fun s hs ho v hv => ring_loc A hn R hs ho hv, fun s hs ho v hv h => pass.2 (ring_loc B hn R' hs ho hv h),
      fun s ho Ms => ring_spot A R ho Ms, fun s ho Ms => ring_spot B R' ho (pass.1 Ms), ?_⟩ hC hK
  rintro ⟨j, o, k⟩ ⟨j', o', k'⟩ ho ho' Ms Mt hne
  have Ms' := pass.1 Ms
  have Mt' := pass.1 Mt
  obtain ⟨hk, r1, h1, h2, h3, h4⟩ := Ms
  obtain ⟨hk', r2, h1', h2', h3', h4'⟩ := Mt
  obtain ⟨-, _, -, -, -, h5⟩ := Ms'
  obtain ⟨-, _, -, -, -, h5'⟩ := Mt'
  dsimp only at ho ho' hk hk' h1 h1' h4 h4' h5 h5' ⊢
  subst ho; subst ho'; subst hk; subst hk'
  have hjj : j ≠ j' := by rintro rfl; exact hne rfl
  have i1 : j ∈ P865.rings (P865.reqs c) n := P865.mem_rings.2 ⟨_, h1, h2, h3⟩
  have i2 : j' ∈ P865.rings (P865.reqs c) n := P865.mem_rings.2 ⟨_, h1', h2', h3'⟩
  have w : (A.st j' < A.st j ↔ B.st j' < B.st j) ∧ (A.st j < A.st j' ↔ B.st j < B.st j') := P1804.same_start (walk hS A B) i1 i2 (h4'.trans h4.symm)
  have w1 : A.sp j ≤ A.st j' ∨ A.sp j' ≤ A.st j := P1883.slice_apart A.adm i1 i2 hjj (h4.trans h4'.symm)
  have w2 : B.sp j ≤ B.st j' ∨ B.sp j' ≤ B.st j := P1883.slice_apart B.adm i1 i2 hjj (h5.trans h5'.symm)
  obtain ⟨_, e, -, k2, k3, -⟩ := R.ev
  obtain ⟨_, e', -, k2', k3', -⟩ := R'.ev
  have f1 : A.st j < A.sp j := (P1883.slice_facts A.adm i1 (by rw [show firstAt A.x A.P A.m (P865.reqs c) j = _ from h4]; exact k2) k3).1
  have f2 : A.st j' < A.sp j' := (P1883.slice_facts A.adm i2 (by rw [show firstAt A.x A.P A.m (P865.reqs c) j' = _ from h4']; exact k2) k3).1
  have f3 : B.st j < B.sp j := (P1883.slice_facts B.adm i1 (by rw [show firstAt B.x B.P B.m (P865.reqs c) j = _ from h5]; exact k2') k3').1
  have f4 : B.st j' < B.sp j' := (P1883.slice_facts B.adm i2 (by rw [show firstAt B.x B.P B.m (P865.reqs c) j' = _ from h5']; exact k2') k3').1
  have mono : ∀ (A : Smp c) (runs : List ℕ) {j j'}, A.sp j ≤ A.st j' → (σ = .left → topIn A j σ runs ≤ lowIn A j' σ runs) ∧ (σ ≠ .left → topIn A j' σ runs ≤ lowIn A j σ runs) := by
    intro A runs j j' h
    have := take_mono runs h
    unfold topIn lowIn
    refine ⟨fun hs => by rw [ite_eq_left hs, ite_eq_left hs]; exact this, fun hs => by rw [ite_eq_right hs, ite_eq_right hs]; exact Nat.sub_le_sub_left this _⟩
  have two : A.sp j ≤ A.st j' ∧ B.sp j ≤ B.st j' ∨ A.sp j' ≤ A.st j ∧ B.sp j' ≤ B.st j := by omega
  by_cases hs : σ = .left
  · exact two.imp (fun h => ⟨(mono A runs h.1).1 hs, (mono B runs' h.2).1 hs⟩) fun h => ⟨(mono A runs h.1).1 hs, (mono B runs' h.2).1 hs⟩
  · exact two.symm.imp (fun h => ⟨(mono A runs h.1).2 hs, (mono B runs' h.2).2 hs⟩) fun h => ⟨(mono A runs h.1).2 hs, (mono B runs' h.2).2 hs⟩

end CriticalFK.P1884
