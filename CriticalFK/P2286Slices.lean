import CriticalFK.P2286Source
import CriticalFK.P2117Rings

/-! P2286: what the callers see of the labels created by a slice, with offsets in the class of the caller (`seen_slice`). The text of `P2117Slices`, `P2117Rings` for `SeenK`. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical
namespace CriticalFK.P2286
open I01 S08 P965 P873 P1514 P1649 P1995 P2116
open P2069 (Stage Tick Loc Spot)
open P865 (isRing)
open P2115 (Settles World Ctx nested Duo)
open P2115.Duo
open P2116.Sweep (Clean)
open P2117 (Num made central_fin top_root kid_blue kid_red ring_ev hp_slice nums ev_uniq above_kid above cutIn adms)
open P1989 (rim_inj rim_val rim_len rim_nonneg rim_ex rim_bd)

variable {D : Duo} {J : (D.world.ι → S12.Address) → Set (D.world.ι → ℤ)} {n : Bool × ℕ → S12.Address} {i : ℕ} {r : MosaicRequest}

/-- **The central ring.** -/
theorem seen_central (Q : Nums D.world J) {a b : MosaicTime} (hr : (mosaicRequests (D.A false).h)[i]? = some (.central a b)) (k : ℕ) :
    SeenK D.world J (fun z => Num (D.Z z) i k) (P866.sgn k) := by
  have C := ctx D
  have req : ∀ b', ∃ a₁ b₁, (mosaicRequests (D.A b').h)[i]? = some (.central a₁ b₁) := fun b' => by
    obtain ⟨r', hr', -, -, -, h4, -, h6, -⟩ := req_at hr b'
    cases r' <;> first | exact ⟨_, _, hr'⟩ | (simp [isRing] at h4; done) | (simp [MosaicRequest.isChunk] at h6; done)
  have hq : ∀ᶠ z in D.F, ∃ a₁ b₁, (D.Z z).req i = some (.central a₁ b₁) := of_top fun b' => .of_forall fun j => req b'
  have ev : ∀ᶠ z in D.F, ((D.Z z).slice i true ≤ rimLen (D.Z z).x [] ∧ innerBefore (centralPanel (D.Z z).x) ((D.Z z).slice i true) ≤ rimLen (D.Z z).x [0] ∧
      (∀ v d, Num (D.Z z) i 0 v d ↔ ∃ p : ℕ, Rim (D.Z z).x [] p v ∧ ((D.Z z).slice i false : ℤ) ≤ p ∧ (p : ℤ) < (D.Z z).slice i true ∧ d = p - (D.Z z).slice i false) ∧
      (∀ v d, Num (D.Z z) i 1 v d ↔ ∃ p : ℕ, Rim (D.Z z).x [0] p v ∧ ((1 ≤ p ∧ (rimLen (D.Z z).x [0] : ℤ) - innerBefore (centralPanel (D.Z z).x) ((D.Z z).slice i true) < p ∧
        (p : ℤ) ≤ rimLen (D.Z z).x [0] - innerBefore (centralPanel (D.Z z).x) ((D.Z z).slice i false) ∧ d = rimLen (D.Z z).x [0] - innerBefore (centralPanel (D.Z z).x) ((D.Z z).slice i false) - p) ∨
        (p = 0 ∧ (innerBefore (centralPanel (D.Z z).x) ((D.Z z).slice i false) : ℤ) = 0 ∧ (0 : ℤ) < innerBefore (centralPanel (D.Z z).x) ((D.Z z).slice i true) ∧ d = 0))) ∧
      ∀ k, made (D.Z z) i (k + 2) = []) ∧ rimLen (D.Z z).x [0] = palmRed (D.Z z).x := of_top fun b' => by
    obtain ⟨a₁, b₁, h⟩ := req b'
    filter_upwards [P1648.central_ev (D.E b').seen h, P1645.palm_blue (D.E b').seen.set.ready, (D.E b').adm] with j ⟨pair, c, c', q1, q2, q3, _, q4, q5, _⟩ ⟨q6, q7, q8⟩ hA
    exact ⟨central_fin (S := D.Z (b',j)) hA h q1 q2 q3 q4 q5 q6 q7 q8, q7⟩
  rcases k with _ | _ | k
  · -- the blue root
    have hn : D.world.Cal fun _ => [] := cal_blue hr
    have sp : ∀ b', D.world.RP (fun _ => []) fun z => ((D.Z z).slice i b' : ℤ) := fun b' => ⟨.blue i b', 0, _, hq.mono fun z ⟨a₁, b₁, h⟩ => .blue h, .of_forall fun z => (add_zero _).symm⟩
    refine seen_rim C Q (straight C Q hn (sp false) (sp true) (ev.mono fun z h => ⟨by omega, h.1.1⟩) (ev.mono fun z h => h.1.2.2.1)) (ev.mono fun z h v d h1 => ?_) fun m B hne => absurd (top_root B fun m' s => kid_blue m' s) hne
    obtain ⟨p, h2, _⟩ := (h.1.2.2.1 v d).1 h1
    exact h2.lies
  · have hn : D.world.Cal fun _ => [0] := cal_red D
    have sp : ∀ b', D.world.RP (fun _ => [0]) fun z => rimLen (D.Z z).x [0] - (innerBefore (centralPanel (D.Z z).x) ((D.Z z).slice i b') : ℤ) := fun b' =>
      ⟨.red i b', 0, _, hq.mono fun z ⟨a₁, b₁, h⟩ => .red h, ev.mono fun z h => by have := h.2; dsimp only; omega⟩
    refine seen_rim C Q (turned C Q hn (sp false) (sp true) (ev.mono fun z h => ⟨by omega, h.1.2.1⟩) (ev.mono fun z h => h.1.2.2.2.1)) (ev.mono fun z h v d h1 => ?_) fun m B hne => absurd (top_root B fun m' s => kid_red m' s) hne
    obtain ⟨p, h2, _⟩ := (h.1.2.2.2.1 v d).1 h1
    exact h2.lies
  · have e : ∀ m, Clean D.world (fun z => Num (D.Z z) i (k + 2)) m := fun m => ev.mono fun z h v d ⟨d', _, h1⟩ => by rw [h.1.2.2.2.2 k] at h1; cases h1
    exact ⟨fun m _ => .inl (e m), fun m _ _ => .inl (e m)⟩

/-- **The outer side.** -/
theorem seen_outer (Q : Nums D.world J) (hr : (mosaicRequests (D.A false).h)[i]? = some r) (hR : isRing r = true) (hn : n = D.name i r.address.length) (hc : D.Cal n) (H : D.Jmp n i) {σ : F14.Side}
    (hσ : ∀ᶠ z in D.F, ∀ y e, D.Ev n i z y e → ∃ runs, e.step = .face σ runs ∧ 3 ≤ runs.length) : SeenK D.world J (nums D i 0) 1 := by
  have C := ctx D
  have hd : D.world.Rd n := H.reader hc
  have R := ring_ev hr hR hn hc H hσ
  have ct : D.world.Cut n (D.tick (.first i)) := H.cuts.1
  have cu : D.world.Cut n (D.tick (.last i)) := H.cuts.2
  have hs : ∀ᶠ z in D.world.F, D.tick (.last i) z = D.tick (.first i) z + 1 := R.mono fun z h => h.2.1
  -- the length before the jump
  have L : ∀ᶠ z in D.F, ∀ y : PeelState (ST1.representative (D.Z z).x.2.1.1.1), mosaicState (D.Z z).x (n z) (D.tick (.first i) z) = some y → (len D.world n (D.tick (.first i)) σ z : ℤ) = (y.frame.sideList σ).length :=
    .of_forall fun z y hy => by
      have := sideLen_eq hy σ
      exact_mod_cast this
  have out : ∀ t', D.world.Cut n t' → (∀ᶠ z in D.world.F, t' z ≤ D.tick (.first i) z) ∨ ∀ᶠ z in D.world.F, D.tick (.last i) z ≤ t' z := fun t' ht' => by
    rcases C.order n hd _ _ ct ht' with o | o
    · exact .inr ((o.and hs).mono fun z h => by omega)
    · exact .inl (o.mono fun z h => not_lt.1 h)
  have hb : ∀ᶠ z in D.world.F, 0 ≤ ((D.Z z).slice i false : ℤ) ∧ ((D.Z z).slice i false : ℤ) ≤ (D.Z z).slice i true ∧ ((D.Z z).slice i true : ℤ) + len D.world n (D.tick (.first i)) σ z ≤ len D.world n (D.tick (.last i)) σ z + 2 ∧
      len D.world n (D.tick (.first i)) σ z ≤ len D.world n (D.tick (.last i)) σ z := by
    filter_upwards [R, L, hσ] with z ⟨_, _, y, e, runs, a0, a1, a2, _, ⟨a3, a4, a5, _⟩, _⟩ h h'
    have h1 := h y a2
    have h2 : (len D.world n (D.tick (.last i)) σ z : ℤ) + 2 = (y.frame.sideList σ).length + runs.length := by
      have : ((sideLen (D.Z z).x (n z) (D.tick (.last i) z) σ + 2 : ℕ) : ℤ) = _ := congrArg _ a5
      push_cast at this; exact this
    obtain ⟨runs', q1, q2⟩ := h' y e a0
    cases a1.symm.trans q1
    exact ⟨by omega, by omega, by omega, by omega⟩
  have hN : ∀ᶠ z in D.world.F, ∀ v d, Num (D.Z z) i 0 v d ↔ ∃ y : ℤ, 0 ≤ y ∧ Dep (D.world.x z) (n z) (D.tick (.last i) z) σ y v ∧
      if σ = .left then ((D.Z z).slice i false : ℤ) ≤ y + 1 ∧ y + 1 < (D.Z z).slice i true ∧ d = y + 1 - (D.Z z).slice i false else ((D.Z z).slice i false : ℤ) ≤ y ∧ y < (D.Z z).slice i true ∧
        y + len D.world n (D.tick (.first i)) σ z ≤ len D.world n (D.tick (.last i)) σ z ∧ d = (D.Z z).slice i true - 1 - y := by
    filter_upwards [R, L] with z ⟨_, _, y, e, runs, _, _, a2, _, ⟨_, _, _, a3, _⟩, _⟩ h v d
    have h1 := h y a2
    rw [a3 v d, h1]; rfl
  have new : ∀ᶠ z in D.world.F, ∀ v d, Num (D.Z z) i 0 v d → Bd (D.world.x z) (n z) (D.tick (.last i) z) v ∧ ¬ Bd (D.world.x z) (n z) (D.tick (.first i) z) v := by
    filter_upwards [R] with z ⟨_, _, y, e, runs, _, _, a2, a3, ⟨_, _, _, _, a4⟩, _⟩ v d h
    obtain ⟨h1, h2⟩ := a4 v d h
    exact ⟨⟨_, a3, h1⟩, fun ⟨y', h3, h4⟩ => h2 (by cases a2.symm.trans h3; exact h4)⟩
  obtain ⟨⟨e, b⟩, li, nr⟩ := outer (N := nums D i 0) C Q hd ct cu hs out σ (hp_slice hr hR hn hc H hσ false) (hp_slice hr hR hn hc H hσ true) hb hN new
  exact seen_base C Q b li nr

/-- **The inner side.** -/
theorem seen_inner (Q : Nums D.world J) (hr : (mosaicRequests (D.A false).h)[i]? = some r) (hR : isRing r = true) (hn : n = D.name i r.address.length) (hc : D.Cal n) (H : D.Jmp n i) {σ : F14.Side}
    (hσ : ∀ᶠ z in D.F, ∀ y e, D.Ev n i z y e → ∃ runs, e.step = .face σ runs ∧ 3 ≤ runs.length) (k : ℕ) : SeenK D.world J (nums D i (k + 1)) (-1) := by
  have C := ctx D
  have hd : D.world.Rd n := H.reader hc
  have R := ring_ev hr hR hn hc H hσ
  obtain ⟨s, hs, hb⟩ := kid_at hc H
  have hs' : D.world.Cal (P2115.kid n s) := hs
  have B := born_ev hc hs H hb
  rcases k with _ | k
  swap
  · have e : ∀ m, Clean D.world (nums D i (k + 2)) m := fun m => by
      filter_upwards [R, B] with z ⟨_, _, y, e, runs, a0, _, _, _, _, a1⟩ ⟨y', e', b0, b1, _⟩ v d ⟨d', _, h1⟩
      obtain ⟨rfl, rfl⟩ := ev_uniq a0 b0
      rw [(a1 _ b1).2.2.2.2 k] at h1; cases h1
    exact ⟨fun m _ => .inl (e m), fun m _ _ => .inl (e m)⟩
  -- the ends of the arc as functions of the size
  have ex : ∀ᶠ z in D.F, ∃ q : ℤ × ℤ, ∃ y e runs, P965.BornAt (D.Z z).x (D.Z z).P (D.Z z).h (D.Z z).m (n z) (P2115.kid n s z) i y e ∧ e.step = .face σ runs ∧ (rimLen (D.Z z).x (P2115.kid n s z) : ℤ) = runs.sum ∧
      q.1 = cutIn (D.Z z) i y e σ runs false ∧ q.2 = cutIn (D.Z z) i y e σ runs true ∧ 0 ≤ q.1 ∧ q.2 ≤ rimLen (D.Z z).x (P2115.kid n s z) ∧
      (∀ v d, Num (D.Z z) i 1 v d ↔ ∃ p : ℕ, Rim (D.Z z).x (P2115.kid n s z) p v ∧ ((1 ≤ p ∧ (rimLen (D.Z z).x (P2115.kid n s z) : ℤ) - q.2 < p ∧ (p : ℤ) ≤ rimLen (D.Z z).x (P2115.kid n s z) - q.1 ∧
        d = rimLen (D.Z z).x (P2115.kid n s z) - q.1 - p) ∨ (p = 0 ∧ q.1 = 0 ∧ 0 < q.2 ∧ d = 0))) ∧ ∀ v l, Lies (D.Z z).x (P2115.kid n s z) v → ¬ Bd (D.Z z).x (n z) l v := by
    filter_upwards [R, B, alive hc, known hs] with z ⟨_, _, y, e, runs, a0, a2, _, _, _, a1⟩ ⟨y', e', b0, b1, b2, _⟩ hA hK
    obtain ⟨rfl, rfl⟩ := ev_uniq a0 b0
    obtain ⟨c1, c2, c3, c4, _⟩ := a1 _ b1
    obtain ⟨e₁, d1, -, d2, -⟩ := child_rel hA hK
    cases b2.symm.trans d1
    exact ⟨(_, _), y', e', runs, b1, a2, c1, rfl, rfl, c2, c3, c4, fun v l hv => d2 σ runs a2 l v hv⟩
  obtain ⟨q, hq⟩ := ex.choice
  have sp : ∀ (f : ℤ × ℤ → ℤ) (b : Bool), (∀ᶠ z in D.F, ∀ y e runs, P965.BornAt (D.Z z).x (D.Z z).P (D.Z z).h (D.Z z).m (n z) (P2115.kid n s z) i y e → e.step = .face σ runs → f (q z) = cutIn (D.Z z) i y e σ runs b) →
      D.world.RP (P2115.kid n s) fun z => rimLen (D.Z z).x (P2115.kid n s z) - f (q z) := fun f b h => by
    refine ⟨.inside i (if σ = .left then b else !b), 0, fun z => rimLen (D.Z z).x (P2115.kid n s z) - f (q z), ?_, .of_forall fun z => (add_zero _).symm⟩
    filter_upwards [R, hq, h] with z ⟨⟨r', a1, a2⟩, _⟩ ⟨y, e, runs, b1, b2, b3, _⟩ h1
    have := P2069.Reads.inside (b := if σ = .left then b else !b) a1 a2 (H z) b1 b2
    rw [h1 y e runs b1 b2, b3]
    cases σ with
    | left => simp only [cutIn, ite_true] at this ⊢; exact this
    | right => simp only [cutIn, reduceCtorEq, ite_false] at this ⊢; rw [sub_sub_cancel]; exact this
  have un : ∀ᶠ z in D.F, ∀ y e runs, P965.BornAt (D.Z z).x (D.Z z).P (D.Z z).h (D.Z z).m (n z) (P2115.kid n s z) i y e → e.step = .face σ runs →
      (q z).1 = cutIn (D.Z z) i y e σ runs false ∧ (q z).2 = cutIn (D.Z z) i y e σ runs true := by
    filter_upwards [hq] with z ⟨y, e, runs, b1, b2, _, b4, b5, _⟩ y' e' runs' h1 h2
    obtain ⟨rfl, rfl⟩ := ev_uniq (D := D) (n := n) (z := z) (i := i) b1.1 h1.1
    cases b2.symm.trans h2
    exact ⟨b4, b5⟩
  have li : ∀ᶠ z in D.world.F, ∀ v d, Num (D.Z z) i 1 v d → Lies (D.Z z).x (P2115.kid n s z) v := by
    filter_upwards [hq] with z ⟨y, e, runs, _, _, _, _, _, _, _, b8, _⟩ v d h
    obtain ⟨p, h1, _⟩ := (b8 v d).1 h
    exact h1.lies
  refine seen_rim (N := nums D i 1) C Q (turned C Q hs' (lo := fun z => (q z).1) (hi := fun z => (q z).2) (sp Prod.fst false (un.mono fun z h y e runs h1 h2 => (h y e runs h1 h2).1))
    (sp Prod.snd true (un.mono fun z h y e runs h1 h2 => (h y e runs h1 h2).2)) (hq.mono fun z ⟨y, e, runs, _, _, _, _, _, b6, b7, _⟩ => ⟨b6, b7⟩) (hq.mono fun z ⟨y, e, runs, _, _, _, _, _, _, _, b8, _⟩ => b8)) li fun m hB hne => ?_
  -- callers above
  have nb : ∀ᶠ z in D.world.F, ∀ v d, Num (D.Z z) i 1 v d → ∀ l, ¬ Bd (D.Z z).x (n z) l v := by
    filter_upwards [hq, li] with z ⟨y, e, runs, _, _, _, _, _, _, _, _, b9⟩ h v d h1 l using b9 v l (h v d h1)
  have nr : ∀ᶠ z in D.world.F, ∀ v d, Num (D.Z z) i 1 v d → ∀ p, ¬ Rim (D.Z z).x (n z) p v := nb.mono fun z h v d h1 p h2 => h v d h1 0 (rim_bd h2)
  have li' : ∀ᶠ z in D.world.F, ∀ v d, Num (D.Z z) i 1 v d → Lies (D.Z z).x (n z) v := by
    filter_upwards [li, known hs] with z h h' v d h1 using (h v d h1).up h'
  rcases above_kid (W := D.world) hc hB with h | h
  · exact absurd h hne
  · by_cases hm : m = n
    · subst hm
      filter_upwards [nb, nr] with z h1 h2 v d h3 using ⟨h1 v d h3, h2 v d h3⟩
    · exact (above C h li' nr).2 hm

/-- **What the callers see of the labels created by a slice.** -/
theorem seen_slice (Q : Nums D.world J) (hr : (mosaicRequests (D.A false).h)[i]? = some r) (hc : r.isChunk = true) (k : ℕ) : SeenK D.world J (nums D i k) (P866.sgn k) := by
  by_cases hR : isRing r = true
  · have hj := (P865.ring_jump hR).1
    have H := jmp_of hr hj
    have hn := cal_of hr
    rcases jump_kind hn H hr with ⟨-, σ, hσ⟩ | ⟨h, -⟩
    · rcases k with _ | k
      · exact seen_outer Q hr hR rfl hn H hσ
      · exact seen_inner Q hr hR rfl hn H hσ k
    · rw [hR] at h; cases h
  · cases r with
    | central a b => exact seen_central Q hr k
    | face => exact absurd rfl hR
    | chunk => exact absurd rfl hR
    | _ => cases hc

end CriticalFK.P2286
#print axioms CriticalFK.P2286.seen_slice
