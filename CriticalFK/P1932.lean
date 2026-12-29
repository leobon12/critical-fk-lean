import CriticalFK.P1932Read
import CriticalFK.P1885Plan

/-! P1932: **`P1885.Gap1`, neighbours stay neighbours** (`Keep`). `Near2`: what is claimed at one step of a caller; it passes through an operation (`step`), begins on the rim (`start`),
and passes from a caller to its children (`rim_child`). -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1932
open I01 S08 P1649 P872 P873 P1514 P1801 P1884 P1885
open P866 hiding sideLen sourceAt
open P965 (endOf sideLen innerBefore)
open P1800 (labels)
open P1793 (sd)
open P865 (firstAt firstAt_eq request_eq isRing ring_jump)

variable {c : FiniteChartCode} {A : Smp c} {v w a d k T U p q b : ℕ} {n : S12.Address} {i j : ℕ} {r r' : MosaicRequest} {s : BoundaryPort} {x : PalmSample} {y y' : ℤ}

/-- The claim at the step `T` of the caller `n`. -/
def Near2 (A : Smp c) (n : S12.Address) (T v w : ℕ) : Prop :=
  (Bd A.x n T v → Bd A.x n T w ∨ End A w) ∧ (Bd A.x n T w → Bd A.x n T v ∨ End A v) ∧ (Bd A.x n T v → Bd A.x n T w → Adj A.x n T v w)

/-- The claim on the rim of `a`. -/
def RimK (A : Smp c) (a : S12.Address) (v w : ℕ) : Prop :=
  (v ∈ rim A.x a → w ∈ rim A.x a ∨ End A w) ∧ (w ∈ rim A.x a → v ∈ rim A.x a ∨ End A v) ∧ ∀ q q' : ℕ, Rim A.x a q v → Rim A.x a q' w → q' = (q + 1) % (rim A.x a).length

/-- A slot which stays keeps its place. -/
theorem cd_stay (H : Alive x n) (hlt : T < U) (hT : ∃ z, mosaicState x n T = some z) (hU : ∃ z, mosaicState x n U = some z) (h : Cd x n T y v) (hv : Bd x n U v) : Cd x n U y v := by
  have side : ∀ {σ g}, On x n T σ g v → On x n U σ g v ∨ IsA x n U v ∧ g = sideLen x n U σ := fun {σ g} hg => by
    obtain ⟨h1, h2⟩ := hg.later H hlt hU
    rcases h1.1 hv with h3 | h3
    · exact .inl (hg.new H hlt.le hU h3)
    · exact .inr ⟨h3, (h2 h3).1⟩
  rcases h with ⟨h1, h2⟩ | ⟨g, h1, h2⟩ | ⟨g, h1, h2⟩ | ⟨h1, -⟩
  · exact .inl ⟨h1, (isT_iff H hT hU).1 h2⟩
  · rcases side h1 with h3 | ⟨h3, h4⟩
    · exact .inr (.inl ⟨g, h3, h2⟩)
    · exact .inr (.inr (.inr ⟨h3, .inl (by rw [h2, h4])⟩))
  · rcases side h1 with h3 | ⟨h3, h4⟩
    · exact .inr (.inr (.inl ⟨g, h3, h2⟩))
    · exact .inr (.inr (.inr ⟨h3, .inr (by rw [h2, h4])⟩))
  · exact (h1.gone H hlt hv).elim

/-- **If one of two neighbours goes and the other one stays, the one which goes is an end.** -/
theorem gone_end (hS : Steady c) (hC : Cover c) (h : Op c n i r) (h1 : Cd A.x n (A.T i) y v) (h2 : Cd A.x n (A.T i) y' w) (hy : y' = y + 1 ∨ y = y' + 1)
    (hv : Bd A.x n (A.U i) v) (hw : ¬ Bd A.x n (A.U i) w) : End A w := by
  obtain ⟨H, hlt, hT, hU⟩ := h.states A
  have side : ∀ {σ g}, On A.x n (A.T i) σ g w → (∀ g', On A.x n (A.T i) σ g' v → g ≤ g' + 1) → (∀ g', ¬ On A.x n (A.T i) σ g' v → 0 = g) ∨ (∃ g', On A.x n (A.T i) σ g' v) → End A w := by
    intro σ g hg h3 h4
    rcases cuts hS hC h A A σ with ⟨h5, -⟩ | ⟨e, -, f, -, he, -, k1, -, k3, -⟩
    · exact (hw (h5 _ _ hg)).elim
    have k4 := (k3 _ _ hg).1 hw
    suffices f = g by subst this; rw [hg.val k1]; exact he
    by_cases h5 : ∃ g', On A.x n (A.T i) σ g' v
    · obtain ⟨g', h5⟩ := h5
      have := h3 _ h5
      have := (k3 _ _ h5).not.1 (not_not_intro hv)
      omega
    · rcases h4 with h4 | h4
      · have := h4 0 fun h => h5 ⟨_, h⟩
        omega
      · exact (h5 h4).elim
  rcases h2 with ⟨-, h2⟩ | ⟨g, h2, e⟩ | ⟨g, h2, e⟩ | ⟨h2, -⟩
  · exact (hw (((isT_iff H hT hU).1 h2).bd H)).elim
  · rcases h1 with ⟨e1, h1⟩ | ⟨g', h1, e1⟩ | ⟨g', h1, e1⟩ | ⟨h1, -⟩
    · exact side h2 (fun g' h => (h.not_t H h1).elim) (.inl fun _ _ => by omega)
    · exact side h2 (fun g1 h => by have := (h.uniq H h1).2; omega) (.inr ⟨_, h1⟩)
    · omega
    · exact (h1.gone H hlt hv).elim
  · rcases h1 with ⟨e1, h1⟩ | ⟨g', h1, e1⟩ | ⟨g', h1, e1⟩ | ⟨h1, -⟩
    · exact side h2 (fun g' h => (h.not_t H h1).elim) (.inl fun _ _ => by omega)
    · omega
    · exact side h2 (fun g1 h => by have := (h.uniq H h1).2; omega) (.inr ⟨_, h1⟩)
    · exact (h1.gone H hlt hv).elim
  · obtain ⟨e, -, he, -, h3, -⟩ := act_tw hS hC h.work A
    rw [h2.val h3]; exact he

/-- **Two neighbours are made side by side.** -/
theorem new_adj (hN : P1629.Normal c) (h : Op c n i r) (M : Mk A n i r s) (hs : s ∈ prts c) (ho : s.2.1 = true) (hvw : Suc c A.x A.P A.m s v w) : Adj A.x n (A.U i) v w := by
  have hp := suc_pos hN A hs ho hvw
  obtain ⟨j, o, k⟩ := s
  obtain rfl : o = true := ho
  rcases M with ⟨h1, h2⟩ | ⟨h1, h2, r', h3, h4, h5, h6⟩
  · dsimp only at h2; subst h2
    rcases hp with ⟨hk, a, k1, k2⟩ | ⟨hk, a, k1, k2⟩ <;> dsimp only at hk <;> subst hk
    · have a1 := sweep_cd A h h1 (.inl rfl) k1
      have a2 := sweep_cd A h h1 (.inl rfl) k2
      rw [ite_eq_left rfl] at a1 a2
      refine ⟨_, a1, ?_⟩
      convert a2 using 1; push_cast; ring
    · have a1 := sweep_cd A h h1 (.inr rfl) k1
      have a2 := sweep_cd A h h1 (.inr rfl) k2
      rw [ite_eq_right one_ne_zero] at a1 a2
      refine ⟨_, a2, ?_⟩
      convert a1 using 1; push_cast; ring
  · dsimp only at h2 h3 h6; subst h2
    have hj : Op c n j r' := ⟨h3, h5, .inr (ring_jump h4).1⟩
    have a1 := jump_U A hj (ring_jump h4).1; have a2 := jump_U A h (ring_jump h1).1
    rw [show A.U i = A.U j by omega]
    rcases hp with ⟨-, a, k1, k2⟩ | ⟨hk, -⟩
    · exact ring_place A hj h4 k1 k2
    · cases hk

theorem suc_mem (hN : P1629.Normal c) (hs : s ∈ prts c) (ho : s.2.1 = true) (hvw : Suc c A.x A.P A.m s v w) : v ∈ A.L s ∧ w ∈ A.L s := by
  rcases suc_pos hN A hs ho hvw with ⟨-, a, k1, k2⟩ | ⟨-, a, k1, k2⟩
  · exact ⟨lab k1, lab k2⟩
  · exact ⟨lab k2, lab k1⟩

/-- **One operation.** -/
theorem step (hN : P1629.Normal c) (hS : Steady c) (hC : Cover c) (h : Op c n i r) (hs : s ∈ prts c) (ho : s.2.1 = true) (hvw : Suc c A.x A.P A.m s v w)
    (K : Near2 A n (A.T i) v w) : Near2 A n (A.U i) v w := by
  obtain ⟨H, hlt, hT, hU⟩ := h.states A
  obtain ⟨mv, mw⟩ := suc_mem hN hs ho hvw
  by_cases hnew : (Bd A.x n (A.U i) v ∧ ¬ Bd A.x n (A.T i) v) ∨ (Bd A.x n (A.U i) w ∧ ¬ Bd A.x n (A.T i) w)
  · have M : Mk A n i r s := by
      rcases hnew with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact made A h h1 h2 hs ho mv
      · exact made A h h1 h2 hs ho mw
    obtain ⟨_, d1⟩ := unlab mv
    obtain ⟨_, d2⟩ := unlab mw
    exact ⟨fun _ => .inl (mk_new M h hs ho d2).2, fun _ => .inl (mk_new M h hs ho d1).2, fun _ _ => new_adj hN h M hs ho hvw⟩
  · push Not at hnew
    obtain ⟨ov, ow⟩ := hnew
    obtain ⟨K1, K2, K3⟩ := K
    refine ⟨fun hv => ?_, fun hw => ?_, fun hv hw => ?_⟩
    · rcases K1 (ov hv) with h1 | h1
      · obtain ⟨y, h2, h3⟩ := K3 (ov hv) h1
        by_cases hw : Bd A.x n (A.U i) w
        · exact .inl hw
        · exact .inr (gone_end hS hC h h2 h3 (.inl rfl) hv hw)
      · exact .inr h1
    · rcases K2 (ow hw) with h1 | h1
      · obtain ⟨y, h2, h3⟩ := K3 h1 (ow hw)
        by_cases hv : Bd A.x n (A.U i) v
        · exact .inl hv
        · exact .inr (gone_end hS hC h h3 h2 (.inr rfl) hw hv)
      · exact .inr h1
    · obtain ⟨y, h2, h3⟩ := K3 (ov hv) (ow hw)
      exact ⟨y, cd_stay H hlt hT hU h2 hv, cd_stay H hlt hT hU h3 hw⟩

/-- **From the rim to the start.** -/
theorem start (hN : P1629.Normal c) (hS : Steady c) (h : Work c A.x i r n) (K : RimK A n v w) : Near2 A n 0 v w := by
  obtain ⟨R, S, S', F⟩ := start_ex hS (P1629.Normal.chains hN) h
  have bd : ∀ {v}, Bd A.x n 0 v ↔ v ∈ rim A.x n := fun {v} => by
    constructor
    · rintro ⟨z, hz, hv⟩
      obtain ⟨d, hd⟩ : ∃ d, mosaicCaller A.x n = some d := by
        cases h : mosaicCaller A.x n with
        | none => simp [mosaicState, h] at hz
        | some d => exact ⟨d, rfl⟩
      cases hz.symm.trans (P874.requestState_zero hd)
      rw [P1804.rim_eq hd]; exact hv
    · intro hv
      obtain ⟨d, hd, hv⟩ := P1804.caller_of_rim hv
      exact ⟨_, P874.requestState_zero hd, hv⟩
  refine ⟨fun hv => (K.1 (bd.1 hv)).imp_left bd.2, fun hw => (K.2.1 (bd.1 hw)).imp_left bd.2, fun hv hw => ?_⟩
  obtain ⟨q, hq⟩ := P1805.place_rim (bd.1 hv)
  obtain ⟨q', hq'⟩ := P1805.place_rim (bd.1 hw)
  have e := K.2.2 q q' hq hq'
  have eR : (rim A.x n).length = R := by
    obtain ⟨d, hd, -⟩ := P1804.caller_of_rim (bd.1 hv)
    have h1 := F.rim_eq
    rw [P1804.rim_eq hd]
    simp only [P965.rimLen, hd, Option.map_some, Option.getD_some] at h1
    exact_mod_cast h1
  rw [eR] at e
  have f1 := F.hT; have f2 := F.hS; have f3 := F.len; have f4 := F.cyc
  have y1 := F.lt hq; have y2 := F.lt hq'
  have e : q' = q + 1 ∨ q' + R = q + 1 := by
    rcases Nat.lt_or_ge (q + 1) R with h1 | h1
    · rw [Nat.mod_eq_of_lt h1] at e; exact .inl e
    · rw [show q + 1 = R by omega, Nat.mod_self] at e; omega
  -- the place of a slot which is not the source
  have key : ∀ {q v}, Rim A.x n q v → (q = S' ∧ IsA A.x n 0 v) ∨ ∃ y : ℤ, -(sideLen A.x n 0 .left : ℤ) ≤ y ∧ y ≤ sideLen A.x n 0 .right ∧ Cd A.x n 0 y v ∧
      ((q : ℤ) = S + y ∨ (q : ℤ) = S + y + R ∨ (q : ℤ) = S + y - R) := by
    intro q v hq
    rcases F.place hq with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨g, h1, h2, h3⟩ | ⟨g, h1, h2, h3⟩
    · exact .inr ⟨0, by omega, by omega, .inl ⟨rfl, h2⟩, by omega⟩
    · exact .inl ⟨h1, h2⟩
    · exact .inr ⟨-(g + 1), by omega, by omega, .inr (.inl ⟨g, h1, rfl⟩), by omega⟩
    · exact .inr ⟨g + 1, by omega, by omega, .inr (.inr (.inl ⟨g, h1, rfl⟩)), by omega⟩
  rcases key hq with ⟨h1, h2⟩ | ⟨y, h1, h2, h3, h4⟩ <;> rcases key hq' with ⟨g1, g2⟩ | ⟨y', g1, g2, g3, g4⟩
  · omega
  · refine ⟨-((sideLen A.x n 0 .left : ℤ) + 1), .inr (.inr (.inr ⟨h2, .inl rfl⟩)), ?_⟩
    rwa [show -((sideLen A.x n 0 .left : ℤ) + 1) + 1 = y' by omega]
  · refine ⟨y, h3, .inr (.inr (.inr ⟨g2, .inr ?_⟩))⟩
    omega
  · refine ⟨y, h3, ?_⟩
    rwa [show y + 1 = y' by omega]

/-- **All operations.** -/
theorem ops (hN : P1629.Normal c) (hS : Steady c) (hC : Cover c) (hs : s ∈ prts c) (ho : s.2.1 = true) (hvw : Suc c A.x A.P A.m s v w) (h : Work c A.x i r n) (K : RimK A n v w) :
    Near2 A n (A.T i) v w := by
  induction hN' : A.T i using Nat.strong_induction_on generalizing i r with
  | _ N ih =>
  subst hN'
  rcases Nat.eq_zero_or_pos (A.T i) with h0 | h0
  · rw [h0]; exact start hN hS h K
  · obtain ⟨j, rj, hj, h1, h2, -⟩ := before hS h h0 A
    rw [← h2]
    exact step hN hS hC hj hs ho hvw (ih _ h1 hj.work rfl)

/-! ### Rims -/

/-- Neighbours in a slice of a rim. -/
theorem spot_rim {a : S12.Address} {o h q q' : ℕ} {rev : Bool} (hv : Spot (rim x a) rev o h v d) (hw : Spot (rim x a) rev o h w k) (hk : if rev = true then d = k + 1 else k = d + 1)
    (h1 : Rim x a q v) (h2 : Rim x a q' w) : q' = (q + 1) % (rim x a).length := by
  have a1 := (P1805.rim_place h1).2.symm.trans (spot_pos hv)
  have a2 := (P1805.rim_place h2).2.symm.trans (spot_pos hw)
  have a1 := Int.ofNat_inj.1 a1
  have a2 := Int.ofNat_inj.1 a2
  have b1 := hv.1; have b2 := hv.2.1; have b3 := hw.1
  cases rev
  · simp only [Bool.false_eq_true, ite_false] at a1 a2 hk
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  · simp only [ite_true] at a1 a2 hk
    rw [Nat.mod_eq_of_lt (by omega)] at a1
    rw [a2, a1]; congr 1; omega

/-- A rim made of slices. -/
theorem slice_rim {a : S12.Address} {rev : Bool} {M : BoundaryPort → Prop} {o h : BoundaryPort → ℕ} (hN : P1629.Normal c)
    (loc : ∀ s ∈ prts c, s.2.1 = true → ∀ v ∈ A.L s, v ∈ rim A.x a → M s) (num : ∀ s, M s → s.2.2 = if rev = true then 1 else 0)
    (read : ∀ s, s.2.1 = true → M s → ∀ v δ, (v, δ) ∈ A.I s → Spot (rim A.x a) rev (o s) (h s) v δ)
    (hs : s ∈ prts c) (ho : s.2.1 = true) (hvw : Suc c A.x A.P A.m s v w) : RimK A a v w := by
  obtain ⟨mv, mw⟩ := suc_mem hN hs ho hvw
  obtain ⟨_, d1⟩ := unlab mv
  obtain ⟨_, d2⟩ := unlab mw
  refine ⟨fun hv => .inl (read s ho (loc s hs ho v mv hv) _ _ d2).mem, fun hw => .inl (read s ho (loc s hs ho w mw hw) _ _ d1).mem, fun q q' h1 h2 => ?_⟩
  have Ms := loc s hs ho v mv (P1805.rim_place h1).1
  have e := num s Ms
  rcases suc_pos hN A hs ho hvw with ⟨hk, a, k1, k2⟩ | ⟨hk, a, k1, k2⟩ <;> rw [hk] at e <;> cases rev <;> simp at e
  · exact spot_rim (read s ho Ms _ _ k1) (read s ho Ms _ _ k2) (by simp) h1 h2
  · exact spot_rim (read s ho Ms _ _ k2) (read s ho Ms _ _ k1) (by simp) h1 h2

theorem rim_blue (hN : P1629.Normal c) (hs : s ∈ prts c) (ho : s.2.1 = true) (hvw : Suc c A.x A.P A.m s v w) : RimK A [] v w := by
  refine slice_rim (rev := false) (M := Mc c 0) (o := fun s => A.st s.1) (h := fun s => A.sp s.1) hN (fun s hs ho v hv => (root_loc hN A hs ho hv).1) (fun s M => by simpa using M.2) ?_ hs ho hvw
  rintro ⟨j, o, k⟩ ho ⟨⟨t, u, hj⟩, hk⟩
  dsimp only at ho hk hj; subst ho; subst hk
  exact (central_slot A (cut_ex hN A.hx) hj).1

theorem rim_red (hN : P1629.Normal c) (hs : s ∈ prts c) (ho : s.2.1 = true) (hvw : Suc c A.x A.P A.m s v w) : RimK A [0] v w := by
  refine slice_rim (rev := true) (M := Mc c 1) (o := fun s => innerBefore (centralPanel A.x) (A.st s.1)) (h := fun s => innerBefore (centralPanel A.x) (A.sp s.1)) hN
    (fun s hs ho v hv => (root_loc hN A hs ho hv).2) (fun s M => by simpa using M.2) ?_ hs ho hvw
  rintro ⟨j, o, k⟩ ho ⟨⟨t, u, hj⟩, hk⟩
  dsimp only at ho hk hj; subst ho; subst hk
  exact (central_slot A (cut_ex hN A.hx) hj).2

/-- The child of a bridge. -/
theorem rim_bridge (hS : Steady c) (hC : Cover c) (h : Op c n i r) (hr : r.isJump = true) (hb : ¬ isRing r = true) (hA : (∃ d, mosaicCaller A.x (child n b) = some d) ∧ A.T i = birthStep A.x n b)
    (K : Near2 A n (A.T i) v w) : RimK A (child n b) v w := by
  obtain ⟨e, σ, k, -, -, g1, g2, ⟨u, u1, u2⟩, ⟨t, t1, t2⟩⟩ := bridge_low A h hA.2 hA.1 hr hb
  have H := (h.states A).1
  set L := sideLen A.x n (A.T i) σ
  -- the paired slot is an end
  have pe : End A t := by
    rcases cuts hS hC h A A σ with ⟨h2, -⟩ | ⟨ℓ, -, m, -, hℓ, -, k1, -, k3, -⟩
    · exact (t2 (h2 _ _ t1)).elim
    · have a1 := (k3 _ _ t1).1 t2
      have a2 := (k3 _ _ u1).not.1 (not_not_intro u2)
      obtain rfl : m = L - k - 1 := by omega
      rw [t1.val k1]; exact hℓ
  -- the slots of the rim are those above the paired slot
  have fwd : ∀ {p v}, Rim A.x (child n b) p v → ∃ g, On A.x n (A.T i) σ g v ∧ L - k ≤ g ∧ g < L ∧ p < k ∧ g = if σ = .left then L - 1 - p else L - k + p := by
    intro p v hp
    obtain ⟨h1, h2⟩ := (g2 _ _).1 hp
    exact ⟨_, h2, by split_ifs <;> omega, by split_ifs <;> omega, h1, rfl⟩
  have bwd : ∀ {v g}, On A.x n (A.T i) σ g v → L - k ≤ g → v ∈ rim A.x (child n b) := by
    intro v g hg hle
    have hl : g < L := hg.len
    have key : ∀ p, p < k → (if σ = .left then L - 1 - p else L - k + p) = g → v ∈ rim A.x (child n b) := fun p hp he => (P1805.rim_place ((g2 _ _).2 ⟨hp, by rw [he]; exact hg⟩)).1
    by_cases hs : σ = .left
    · exact key (L - 1 - g) (by omega) (by rw [ite_eq_left hs]; omega)
    · exact key (g - (L - k)) (by omega) (by rw [ite_eq_right hs]; omega)
  -- the neighbour of a slot of the rim
  have nb : ∀ {v w y y'}, v ∈ rim A.x (child n b) → Cd A.x n (A.T i) y v → Cd A.x n (A.T i) y' w → (y' = y + 1 ∨ y = y' + 1) → w ∈ rim A.x (child n b) ∨ End A w := by
    intro v w y y' hv cv cw hy
    obtain ⟨p, hp⟩ := P1805.place_rim hv
    obtain ⟨g, hg, c1, c2, -⟩ := fwd hp
    have side : ∀ {g'}, On A.x n (A.T i) σ g' w → g ≤ g' + 1 → w ∈ rim A.x (child n b) ∨ End A w := by
      intro g' hg' h1
      rcases Nat.lt_or_ge g' (L - k) with h2 | h2
      · obtain rfl : g' = L - k - 1 := by omega
        rw [hg'.val t1]; exact .inr pe
      · exact .inl (bwd hg' h2)
    rcases cv with ⟨-, h1⟩ | ⟨f, h1, e1⟩ | ⟨f, h1, e1⟩ | ⟨h1, -⟩
    · exact (hg.not_t H h1).elim
    · obtain ⟨rfl, rfl⟩ := hg.uniq H h1
      rcases cw with ⟨e2, -⟩ | ⟨f', h2, e2⟩ | ⟨f', h2, e2⟩ | ⟨h2, -⟩
      · omega
      · exact side h2 (by omega)
      · omega
      · obtain ⟨e, -, he, -, h3, -⟩ := act_tw hS hC h.work A
        rw [h2.val h3]; exact .inr he
    · obtain ⟨rfl, rfl⟩ := hg.uniq H h1
      rcases cw with ⟨e2, -⟩ | ⟨f', h2, e2⟩ | ⟨f', h2, e2⟩ | ⟨h2, -⟩
      · omega
      · omega
      · exact side h2 (by omega)
      · obtain ⟨e, -, he, -, h3, -⟩ := act_tw hS hC h.work A
        rw [h2.val h3]; exact .inr he
    · exact (hg.not_a H h1).elim
  have bd : ∀ {v}, v ∈ rim A.x (child n b) → Bd A.x n (A.T i) v := fun hv => by
    obtain ⟨p, hp⟩ := P1805.place_rim hv
    obtain ⟨g, hg, -⟩ := fwd hp
    exact hg.bd H
  obtain ⟨K1, K2, K3⟩ := K
  refine ⟨fun hv => ?_, fun hw => ?_, fun q q' h1 h2 => ?_⟩
  · rcases K1 (bd hv) with h1 | h1
    · obtain ⟨y, h2, h3⟩ := K3 (bd hv) h1
      exact nb hv h2 h3 (.inl rfl)
    · exact .inr h1
  · rcases K2 (bd hw) with h1 | h1
    · obtain ⟨y, h2, h3⟩ := K3 h1 (bd hw)
      exact nb hw h3 h2 (.inr rfl)
    · exact .inr h1
  · obtain ⟨g, hg, -, c2, c3, c4⟩ := fwd h1
    obtain ⟨g', hg', -, d2, d3, d4⟩ := fwd h2
    have hl : q' < (rim A.x (child n b)).length := by
      obtain ⟨d, hd, h⟩ := h2
      rw [P1804.rim_eq hd]; exact (List.getElem?_eq_some_iff.1 h).1
    obtain ⟨y, h3, h4⟩ := K3 (hg.bd H) (hg'.bd H)
    suffices q' = q + 1 by subst this; exact (Nat.mod_eq_of_lt hl).symm
    have place : ∀ {v g y}, On A.x n (A.T i) σ g v → Cd A.x n (A.T i) y v → y = if σ = .left then -((g : ℤ) + 1) else (g : ℤ) + 1 := by
      intro v g y hg hc
      rcases hc with ⟨-, h⟩ | ⟨f, h, e⟩ | ⟨f, h, e⟩ | ⟨h, -⟩
      · exact (hg.not_t H h).elim
      · obtain ⟨rfl, rfl⟩ := hg.uniq H h; simpa using e
      · obtain ⟨rfl, rfl⟩ := hg.uniq H h; simpa using e
      · exact (hg.not_a H h).elim
    have a1 := place hg h3
    have a2 := place hg' h4
    split_ifs at a1 a2 c4 d4 <;> omega

/-- **The rim of a child.** -/
theorem rim_child (hN : P1629.Normal c) (hS : Steady c) (hC : Cover c) (hs : s ∈ prts c) (ho : s.2.1 = true) (hvw : Suc c A.x A.P A.m s v w) (hK : Known c (child n b)) (K : RimK A n v w) :
    RimK A (child n b) v w := by
  have hoc : P865.Occurs (P865.reqs c) (child n b) := (P1800.known_cases hK).resolve_left (by unfold child; split_ifs <;> simp)
  have hon : P865.Occurs (P865.reqs c) n := hoc.up (Relation.ReflTransGen.single ⟨b, rfl⟩)
  obtain ⟨i, r, h, hr, hB⟩ := born_op hS (P1629.Normal.chains hN) hoc hon A
  by_cases hb : isRing r = true
  · obtain ⟨⟨d, hd⟩, hT⟩ := hB A
    obtain ⟨z, e, σ, runs, k1, k2, k3, k4, -⟩ := inner_slot A h.1 hb
    rw [h.2.1] at k1 k2
    obtain ⟨e', _, -, h1, h2, -⟩ := birth_data hd
    rw [← hT, k2] at h1
    cases h1
    have R : Behind A n (child n b) i σ runs := ⟨z, e, k1, k2, k3, by rw [P1804.rim_eq hd, h2], k4⟩
    exact slice_rim (rev := true) (M := Mr A n i) (o := fun s => lowIn A s.1 σ runs) (h := fun s => topIn A s.1 σ runs) hN (fun s hs ho v hv => ring_loc A hon R hs ho hv)
      (fun s M => by simpa using M.1) (fun s ho Ms => ring_spot A R ho Ms) hs ho hvw
  · exact rim_bridge hS hC h hr hb (hB A) (ops hN hS hC hs ho hvw h.work K)

theorem rims (hN : P1629.Normal c) (hS : Steady c) (hC : Cover c) (hs : s ∈ prts c) (ho : s.2.1 = true) (hvw : Suc c A.x A.P A.m s v w) : ∀ a, Known c a → RimK A a v w := by
  refine P964.name_induction (C := fun a => Known c a → RimK A a v w) (fun _ => rim_blue hN hs ho hvw) (fun _ => rim_red hN hs ho hvw) fun n b ih hK => ?_
  obtain ⟨r, h1, h2⟩ := id hK
  have hp : n <+: child n b := by unfold child; split_ifs with h <;> simp [h]
  exact rim_child hN hS hC hs ho hvw hK (ih ⟨r, h1, hp.trans h2⟩)

/-- `Keep` for one code. -/
theorem keep_of (hN : P1629.Normal c) (hS : Steady c) (hO : ∀ x P m, c.Realized x P m → OnceAll c x P m) (hC : Cover c) : Keep c where
  ops x P m hx s hs ho v w hvw i r n h := by
    let A : Smp c := ⟨x, P, m, hx, hO _ _ _ hx⟩
    exact ops (A := A) hN hS hC hs ho hvw h (rims hN hS hC hs ho hvw n (Work.known h))
  rims x P m hx s hs ho v w hvw a hK := by
    let A : Smp c := ⟨x, P, m, hx, hO _ _ _ hx⟩
    exact rims (A := A) hN hS hC hs ho hvw a hK

/-- **Neighbours stay neighbours.** -/
theorem Gap1_of : CriticalFK.P1885.Gap1 := fun _ _ _ _ _ => .of_forall fun _ => .of_forall fun _ _ _ hN hS hO hC => keep_of hN hS hO hC

end CriticalFK.P1932
#print axioms CriticalFK.P1932.Gap1_of
