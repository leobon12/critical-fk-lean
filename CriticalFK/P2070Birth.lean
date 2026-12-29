import CriticalFK.P2070Start
import CriticalFK.P1884Birth

/-! P2070: from a caller to its children in both codes: the disk behind a designated ring (`rim_ring2`) and behind a designated bridge (`rim_bridge2`), and the second finite piece `childStep`. After P1884Rims, P1884Birth. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2070
open I01 S08 P1649 P872 P873 P1514
open P866 hiding sideLen sourceAt
open P1801 (prts Work IsEnd Cover)
open P1884 (Smp End Op Mr Behind ring_loc ring_spot lowIn topIn take_mono bridge_low inner_slot Smp.st Smp.sp)
open P965 (endOf sideLen)
open P865 (firstAt isRing ring_jump)

variable {c c' : FiniteChartCode} {A : Smp c} {B : Smp c'} {v v' w w' e e' δ k : ℕ} {n n' a a' : S12.Address} {i j b b' : ℕ} {r r' : MosaicRequest} {s : BoundaryPort}

theorem mr_two (K : Kin c c') (hM : Mate c c' n n') {i0 : ℕ} (h0 : Op c n i0 r) (A : Smp c) (B : Smp c') (H : Mr A n i0 s) : Mr B n' i0 s := by
  obtain ⟨h, r1, h1, h2, h3, h4⟩ := H
  have hj : Op c n s.1 r1 := ⟨h1, h3, .inr (ring_jump h2).1⟩
  obtain ⟨r1', hj', s1⟩ := op_two K hM hj
  exact ⟨h, r1', hj'.1, ring_same s1 h2, hj'.2.1, (time_eq2 K A B hj.work h0.work).1 h4⟩

theorem behind_lt (A : Smp c) {i0 : ℕ} {σ : F14.Side} {runs : List ℕ} (R : Behind A n a i0 σ runs) (h : j ∈ P865.rings (P865.reqs c) n) (hT : A.T j = A.T i0) : A.st j < A.sp j := by
  obtain ⟨_, e, -, k2, k3, -⟩ := R.ev
  exact (P1883.slice_facts A.adm h (by rw [show firstAt A.x A.P A.m (P865.reqs c) j = _ from hT]; exact k2) k3).1

theorem fan_mono (A : Smp c) (σ : F14.Side) (runs : List ℕ) {j j'} (h : A.sp j ≤ A.st j') :
    (σ = .left → topIn A j σ runs ≤ lowIn A j' σ runs) ∧ (σ ≠ .left → topIn A j' σ runs ≤ lowIn A j σ runs) := by
  have := take_mono runs h
  unfold topIn lowIn
  exact ⟨fun hs => by rw [ite_eq_left hs, ite_eq_left hs]; exact this, fun hs => by rw [ite_eq_right hs, ite_eq_right hs]; exact Nat.sub_le_sub_left this _⟩

theorem rim_ring2 (K : Kin c c') (hC : Cover c) (hC' : Cover c') (hK : Known c a) (hK' : Known c' a') (hM : Mate c c' n n') {i0 : ℕ} (h0 : Op c n i0 r) (h0' : Op c' n' i0 r')
    {σ : F14.Side} {runs runs' : List ℕ} (R : Behind A n a i0 σ runs) (R' : Behind B n' a' i0 σ runs') : Rm2 A B a a' := by
  have hM' := mate_symm K.form hM
  refine rim_of_sl2 K (rev := true) (M := Mr A n i0) (o := fun s => lowIn A s.1 σ runs) (h := fun s => topIn A s.1 σ runs) (o' := fun s => lowIn B s.1 σ runs')
    (h' := fun s => topIn B s.1 σ runs') ⟨fun s hs ho v hv => ring_loc A h0.occ R hs ho hv, fun s hs ho v hv h => mr_two K.symm hM' h0' B A (ring_loc B h0'.occ R' hs ho hv h),
      fun s ho Ms => ring_spot A R ho Ms, fun s ho Ms => ring_spot B R' ho (mr_two K hM h0 A B Ms), ?_⟩ hC hC' hK hK'
  rintro ⟨j, o, k⟩ ⟨j', o', k'⟩ ho ho' Ms Mt hne
  have Ms' := mr_two K hM h0 A B Ms
  have Mt' := mr_two K hM h0 A B Mt
  obtain ⟨hk, r1, h1, h2, h3, h4⟩ := Ms
  obtain ⟨hk', r2, h1', h2', h3', h4'⟩ := Mt
  obtain ⟨-, _, -, -, -, h5⟩ := Ms'
  obtain ⟨-, _, -, -, -, h5'⟩ := Mt'
  dsimp only at ho ho' hk hk' h1 h1' h4 h4' h5 h5' ⊢
  subst ho; subst ho'; subst hk; subst hk'
  have hjj : j ≠ j' := by rintro rfl; exact hne rfl
  have i1 : j ∈ P865.rings (P865.reqs c) n := P865.mem_rings.2 ⟨_, h1, h2, h3⟩
  have i2 : j' ∈ P865.rings (P865.reqs c) n := P865.mem_rings.2 ⟨_, h1', h2', h3'⟩
  have w : (A.st j' < A.st j ↔ B.st j' < B.st j) ∧ (A.st j < A.st j' ↔ B.st j < B.st j') := start_two (walk_two K A B) i1 i2 (h4'.trans h4.symm)
  have w1 : A.sp j ≤ A.st j' ∨ A.sp j' ≤ A.st j := P1883.slice_apart A.adm i1 i2 hjj (h4.trans h4'.symm)
  have w2 : B.sp j ≤ B.st j' ∨ B.sp j' ≤ B.st j := P1883.slice_apart B.adm (ring_mate K hM i1) (ring_mate K hM i2) hjj (h5.trans h5'.symm)
  have f1 := behind_lt A R i1 h4
  have f2 := behind_lt A R i2 h4'
  have f3 := behind_lt B R' (ring_mate K hM i1) h5
  have f4 := behind_lt B R' (ring_mate K hM i2) h5'
  have two : A.sp j ≤ A.st j' ∧ B.sp j ≤ B.st j' ∨ A.sp j' ≤ A.st j ∧ B.sp j' ≤ B.st j := by omega
  by_cases hs : σ = .left
  · exact two.imp (fun h => ⟨(fan_mono A σ runs h.1).1 hs, (fan_mono B σ runs' h.2).1 hs⟩) fun h => ⟨(fan_mono A σ runs h.1).1 hs, (fan_mono B σ runs' h.2).1 hs⟩
  · exact two.symm.imp (fun h => ⟨(fan_mono A σ runs h.1).2 hs, (fan_mono B σ runs' h.2).2 hs⟩) fun h => ⟨(fan_mono A σ runs h.1).2 hs, (fan_mono B σ runs' h.2).2 hs⟩

/-- The slots which a bridge gives to its child: those above the paired slot. One sample. -/
theorem bridge_rim (A : Smp c) {T σ k}
    (g2 : ∀ p v, Rim A.x a p v ↔ p < k ∧ On A.x n T σ (if σ = .left then sideLen A.x n T σ - 1 - p else sideLen A.x n T σ - k + p) v) (g1 : k + 2 ≤ sideLen A.x n T σ) :
    (∀ v, v ∈ rim A.x a → ∃ g, On A.x n T σ g v ∧ sideLen A.x n T σ - k ≤ g ∧ g < sideLen A.x n T σ ∧
      rimPos A.x a v = if σ = .left then (sideLen A.x n T σ : ℤ) - 1 - g else (g : ℤ) - (sideLen A.x n T σ - k)) ∧
    ∀ v g, On A.x n T σ g v → sideLen A.x n T σ - k ≤ g → v ∈ rim A.x a ∧
      rimPos A.x a v = if σ = .left then (sideLen A.x n T σ : ℤ) - 1 - g else (g : ℤ) - (sideLen A.x n T σ - k) := by
  set L := sideLen A.x n T σ with hL
  refine ⟨fun v hv => ?_, fun v g hg hle => ?_⟩
  · obtain ⟨p, hp⟩ := P1805.place_rim hv
    obtain ⟨h1, h2⟩ := (g2 _ _).1 hp
    refine ⟨_, h2, ?_, ?_, ?_⟩
    · split_ifs <;> omega
    · split_ifs <;> omega
    · rw [P1804.rimPos_eq hp]; split_ifs <;> omega
  · have hl : g < L := hg.len
    have key : ∀ p, p < k → (if σ = .left then L - 1 - p else L - k + p) = g → Rim A.x a p v := fun p hp he => (g2 _ _).2 ⟨hp, by rw [he]; exact hg⟩
    by_cases hs : σ = .left
    · have := P1805.rim_place (key (L - 1 - g) (by omega) (by rw [ite_eq_left hs]; omega))
      refine ⟨this.1, ?_⟩
      rw [this.2, ite_eq_left hs]; omega
    · have := P1805.rim_place (key (g - (L - k)) (by omega) (by rw [ite_eq_right hs]; omega))
      refine ⟨this.1, ?_⟩
      rw [this.2, ite_eq_right hs]; omega

theorem rim_bridge2 (K : Kin c c') (hC : Cover c) (hM : Mate c c' n n') (h : Op c n i r) (h' : Op c' n' i r') (sr : P1995.SameRequest r r') (hr : r.isJump = true) (hb : ¬ isRing r = true)
    (hA : (∃ d, mosaicCaller A.x (child n b) = some d) ∧ A.T i = birthStep A.x n b) (hB : (∃ d, mosaicCaller B.x (child n' b') = some d) ∧ B.T i = birthStep B.x n' b')
    (S : Sm2 A B n n' (A.T i) (B.T i)) (S' : Sm2 B A n' n (B.T i) (A.T i)) : Rm2 A B (child n b) (child n' b') := by
  have hr' : r'.isJump = true := (SR.jump sr).trans hr
  obtain ⟨e1, σ, k, p1, q1, g1, g2, ⟨u, u1, u2⟩, ⟨w, w1, w2⟩⟩ := bridge_low A h hA.2 hA.1 hr hb
  obtain ⟨e2, σ', k', p2, q2, g1', g2', ⟨u', u1', u2'⟩, ⟨w', w1', w2'⟩⟩ := bridge_low B h' hB.2 hB.1 hr' fun h => hb (ring_same (sameRequest_symm sr) h)
  obtain rfl : σ = σ' := by rw [← q1, ← q2]; exact side_op K h h' hr hr' A B p1 p2
  have H := (h.states A).1
  have H' := (h'.states B).1
  obtain ⟨-, h2⟩ | ⟨ℓ, ℓ', m, m', hℓ, tℓ, k1, k2, k3, k4⟩ := cuts_two K hC hM h h' sr A B σ
  · exact (w2' (h2 _ _ w1')).elim
  have a1 := (k3 _ _ w1).1 w2
  have a2 := (k3 _ _ u1).not.1 (not_not_intro u2)
  have a3 := (k4 _ _ w1').1 w2'
  have a4 := (k4 _ _ u1').not.1 (not_not_intro u2')
  obtain ⟨fwd, -⟩ := bridge_rim A g2 g1
  obtain ⟨-, bwd⟩ := bridge_rim B g2' g1'
  set L := sideLen A.x n (A.T i) σ
  set L' := sideLen B.x n' (B.T i) σ
  have img : ∀ {v v' g}, Tw2 A B v v' → On A.x n (A.T i) σ g v → L - k ≤ g → ∃ g', On B.x n' (B.T i) σ g' v' ∧ L' - k' ≤ g' := by
    intro v v' g tv hg hle
    obtain ⟨g', hg'⟩ := S.side _ _ tv _ _ hg
    have := S.order _ _ _ _ hℓ tℓ tv _ _ _ _ _ k1 k2 hg hg' (by omega)
    exact ⟨g', hg', by omega⟩
  intro v v' tv hv
  obtain ⟨g, hg, c1, c2, c3⟩ := fwd _ hv
  obtain ⟨g', hg', d1⟩ := img tv hg c1
  obtain ⟨d2, d3⟩ := bwd _ _ hg' d1
  refine ⟨d2, fun e e' he te hm hlt => ?_⟩
  obtain ⟨f, hf, x1, x2, x3⟩ := fwd _ hm
  obtain ⟨f', hf', y1⟩ := img te hf x1
  obtain ⟨-, y3⟩ := bwd _ _ hf' y1
  have o1 := S.order _ _ _ _ he te tv _ _ _ _ _ hf hf' hg hg'
  have o2 := S'.order _ _ _ _ (tw_end2 K te he) (K.twin_symm te) (K.twin_symm tv) _ _ _ _ _ hf' hf hg' hg
  have o3 : f' = g' → f = g := fun h => by
    subst h
    have := (tw_uniq2 K te he tv).2 (hg'.val hf')
    subst this
    exact (hf.uniq H hg).2
  rw [c3, x3] at hlt
  rw [d3, y3]
  split_ifs at hlt ⊢ <;> omega

/-- The operation at which a known child is born: its step, in one sample. -/
theorem born_step (hN : P865.Chains c) (hK : P865.Occurs (P865.reqs c) (child n b)) (hn : P865.Occurs (P865.reqs c) n) (B : Smp c) (hi : (P865.reqs c)[i]? = some r) (hr : r.isJump = true)
    (hB : P866.Born c B.x B.P B.m i (child n b)) : (∃ d, mosaicCaller B.x (child n b) = some d) ∧ B.T i = birthStep B.x n b := by
  obtain ⟨_, d, -, hd, -⟩ := id hB
  refine ⟨⟨d, hd⟩, ?_⟩
  obtain ⟨e0, c0, -, he0, hdisk, -⟩ := birth_data hd
  obtain ⟨_, _, i0, t0, k0, -⟩ := hN _ hK
  obtain ⟨_, _, i1, t1, k1, -⟩ := hN _ hn
  exact ((P1800.born_iff B.hx k0 ⟨i1, t1, k1⟩ hd he0 hdisk hi hr).1 hB).2

theorem occurs_child (hK : Known c (child n b)) : P865.Occurs (P865.reqs c) (child n b) := (P1800.known_cases hK).resolve_left (by unfold child; split_ifs <;> simp)

theorem behind_of (A : Smp c) (h : Op c n i r) (hb : isRing r = true) (hB : (∃ d, mosaicCaller A.x (child n b) = some d) ∧ A.T i = birthStep A.x n b) :
    ∃ σ runs, Behind A n (child n b) i σ runs ∧ ∀ e, (mosaicTrace A.x n)[A.T i]? = some e → e.step.side = σ := by
  obtain ⟨⟨d, hd⟩, hT⟩ := hB
  obtain ⟨z, e, σ, runs, k1, k2, k3, k4, -⟩ := inner_slot A h.1 hb
  rw [h.2.1] at k1 k2
  obtain ⟨e', _, -, h1, h2, -⟩ := birth_data hd
  rw [← hT, k2] at h1
  cases h1
  exact ⟨σ, runs, ⟨z, e, k1, k2, k3, by rw [P1804.rim_eq hd, h2], k4⟩, fun e' he' => by cases k2.symm.trans he'; rw [k3]; rfl⟩

/-- **The rim of a child.** -/
theorem child_two (K : Kin c c') (hC : Cover c) (hC' : Cover c') (hM : Mate c c' n n') (hc : Mate c c' (child n b) (child n' b')) (A : Smp c) (B : Smp c')
    (S : Sm2 A B n n' 0 0) (S' : Sm2 B A n' n 0 0) : Rm2 A B (child n b) (child n' b') := by
  have hc' := mate_symm K.form hc
  have hoc := occurs_child hc.known
  have hoc' := occurs_child hc'.known
  have hon : P865.Occurs (P865.reqs c) n := hoc.up (Relation.ReflTransGen.single ⟨b, rfl⟩)
  have hon' : P865.Occurs (P865.reqs c') n' := hoc'.up (Relation.ReflTransGen.single ⟨b', rfl⟩)
  obtain ⟨i, r, hi, hr, ha, hA⟩ := P1805.first_born A.hx K.normal.chains hoc hon
  have h : Op c n i r := ⟨hi, ha, .inr hr⟩
  obtain ⟨r', h', sr⟩ := op_two K hM h
  have hr' : r'.isJump = true := (SR.jump sr).trans hr
  have hB : P866.Born c' B.x B.P B.m i (child n' b') := by
    obtain ⟨j, t, t', l, q1, q2, q3, q4, q5⟩ := id hc
    have := ((walk_two K A B).born i r j t t' l hi hr q1 q2 q3).1 (q4 ▸ hA)
    rwa [← q5] at this
  have sA := born_step K.normal.chains hoc hon A hi hr hA
  have sB := born_step K.normal'.chains hoc' hon' B h'.1 hr' hB
  by_cases hb : isRing r = true
  · have hb' := ring_same sr hb
    obtain ⟨σ, runs, R, hs⟩ := behind_of A h hb sA
    obtain ⟨σ', runs', R', hs'⟩ := behind_of B h' hb' sB
    obtain rfl : σ = σ' := by
      obtain ⟨_, e, -, k2, -⟩ := R.ev
      obtain ⟨_, e', -, k2', -⟩ := R'.ev
      rw [← hs e k2, ← hs' e' k2']; exact side_op K h h' hr hr' A B k2 k2'
    exact rim_ring2 K hC hC' hc.known hc'.known hM h h' R R'
  · obtain ⟨S1, S2⟩ := ops_two K hC hC' hM S S' (h.work (x := A.x))
    exact rim_bridge2 K hC hM h h' sr hr hb sA sB S1 S2

/-- **From the first step through all operations, and to the children.** -/
theorem childStep : ChildStep := by
  intro c c' K hC hC' x P m x' P' m' hx hx' n n' hM S S'
  let A : Smp c := smp K.once hx
  let B : Smp c' := smp K.once' hx'
  exact ⟨fun i r hw => (ops_two (A := A) (B := B) K hC hC' hM S S' hw).1, fun s s' hc => child_two K hC hC' hM hc A B S S'⟩

end CriticalFK.P2070
#print axioms CriticalFK.P2070.childStep
