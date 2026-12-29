import CriticalFK.P2117Source
import CriticalFK.P2117Stage
import CriticalFK.P2115Kids

/-! P2117: **what the callers see of the labels created by a slice** (`seen_slice`), in both charts at once: nothing, or finitely many arcs between marked places, in one direction. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical
namespace CriticalFK.P2117
open I01 S08 P965 P873 P1514 P1649 P1995 P2116
open P2069 (Stage Tick Loc Spot)
open P865 (isRing)
open P2115 (Settles World Ctx nested Duo)
open P2115.Duo
open P2116.Sweep (Clean)
open P1989 (rim_inj rim_val rim_len rim_nonneg rim_ex rim_bd)

variable {D : Duo} {n : Bool × ℕ → S12.Address} {i : ℕ} {r : MosaicRequest}

instance : Nonempty D.world.ι := ⟨((false, 0) : Bool × ℕ)⟩

theorem adms (D : Duo) : ∀ᶠ z in D.F, P2113.Adms (D.Z z) := of_top fun b => (D.E b).adm

/-- No caller above a root. -/
theorem top_root {W : World} {a n : W.ι → S12.Address} (B : P2115.Below W n a) (h : ∀ m s, P2115.kid m s ≠ a) : n = a := by
  induction B with
  | refl _ => rfl
  | @head n s a _ _ h3 ih => exact absurd (ih h) (h _ _)

theorem kid_blue {ι : Type} [Nonempty ι] (m : ι → S12.Address) (s : ι → ℕ) : P2115.kid m s ≠ fun _ => [] := fun h => P873.child_ne _ _ (congrFun h (Classical.arbitrary ι))
theorem kid_red {ι : Type} [Nonempty ι] (m : ι → S12.Address) (s : ι → ℕ) : P2115.kid m s ≠ fun _ => [0] := fun h => by
  have := congrFun h (Classical.arbitrary ι)
  unfold P2115.kid P873.child at this
  split_ifs at this with h1
  · simp at this
  · have := congrArg List.length this; simp at this; exact h1 this

/-- **The central ring.** -/
theorem seen_central (Z : Free D.world) {a b : MosaicTime} (hr : (mosaicRequests (D.A false).h)[i]? = some (.central a b)) (k : ℕ) :
    Seen D.world (fun z => Num (D.Z z) i k) (P866.sgn k) := by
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
    refine seen_rim C Z (.inl (straight C hn (sp false) (sp true) (ev.mono fun z h => ⟨by omega, h.1.1⟩) (ev.mono fun z h => h.1.2.2.1))) (ev.mono fun z h v d h1 => ?_) fun m B hne => absurd (top_root B fun m' s => kid_blue m' s) hne
    obtain ⟨p, h2, _⟩ := (h.1.2.2.1 v d).1 h1
    exact h2.lies
  · have hn : D.world.Cal fun _ => [0] := cal_red D
    have sp : ∀ b', D.world.RP (fun _ => [0]) fun z => rimLen (D.Z z).x [0] - (innerBefore (centralPanel (D.Z z).x) ((D.Z z).slice i b') : ℤ) := fun b' =>
      ⟨.red i b', 0, _, hq.mono fun z ⟨a₁, b₁, h⟩ => .red h, ev.mono fun z h => by have := h.2; dsimp only; omega⟩
    refine seen_rim C Z (.inr (turned C hn (.one hn) (sp false) (sp true) (ev.mono fun z h => ⟨by omega, h.1.2.1⟩) (ev.mono fun z h => h.1.2.2.2.1))) (ev.mono fun z h v d h1 => ?_) fun m B hne => absurd (top_root B fun m' s => kid_red m' s) hne
    obtain ⟨p, h2, _⟩ := (h.1.2.2.2.1 v d).1 h1
    exact h2.lies
  · have e : ∀ m, Clean D.world (fun z => Num (D.Z z) i (k + 2)) m := fun m => ev.mono fun z h v d ⟨d', _, h1⟩ => by rw [h.1.2.2.2.2 k] at h1; cases h1
    exact ⟨fun m _ => .inl (e m), fun m _ _ => .inl (e m)⟩

/-! ### Designated rings -/

theorem ev_uniq {z : Bool × ℕ} {y y' e e'} (h : D.Ev n i z y e) (h' : D.Ev n i z y' e') : y' = y ∧ e' = e := ⟨Option.some.inj (h'.1.symm.trans h.1), Option.some.inj (h'.2.symm.trans h.2)⟩

/-- What a ring request says at every late stage. -/
theorem ring_ev (hr : (mosaicRequests (D.A false).h)[i]? = some r) (hR : isRing r = true) (hn : n = D.name i r.address.length) (hc : D.Cal n) (H : D.Jmp n i) {σ : F14.Side}
    (hσ : ∀ᶠ z in D.F, ∀ y e, D.Ev n i z y e → ∃ runs, e.step = .face σ runs ∧ 3 ≤ runs.length) : ∀ᶠ z in D.F, (∃ r', (D.Z z).req i = some r' ∧ r'.isChunk = true) ∧ D.tick (.last i) z = D.tick (.first i) z + 1 ∧
    ∃ y e runs, D.Ev n i z y e ∧ e.step = .face σ runs ∧ mosaicState (D.Z z).x (n z) (D.tick (.first i) z) = some y ∧ mosaicState (D.Z z).x (n z) (D.tick (.last i) z) = some e.after ∧
      ((D.Z z).slice i false ≤ (D.Z z).slice i true ∧ (D.Z z).slice i true ≤ runs.length ∧ sideLen (D.Z z).x (n z) (D.tick (.last i) z) σ + 2 = (y.frame.sideList σ).length + runs.length ∧
        (∀ v d, Num (D.Z z) i 0 v d ↔ ∃ q : ℤ, 0 ≤ q ∧ Dep (D.Z z).x (n z) (D.tick (.last i) z) σ q v ∧
          if σ = .left then ((D.Z z).slice i false : ℤ) ≤ q + 1 ∧ q + 1 < (D.Z z).slice i true ∧ d = q + 1 - (D.Z z).slice i false else ((D.Z z).slice i false : ℤ) ≤ q ∧ q < (D.Z z).slice i true ∧
            q + (y.frame.sideList σ).length ≤ sideLen (D.Z z).x (n z) (D.tick (.last i) z) σ ∧ d = (D.Z z).slice i true - 1 - q) ∧
        ∀ v d, Num (D.Z z) i 0 v d → v ∈ e.after.disk.boundary ∧ v ∉ y.disk.boundary) ∧
      ∀ a', P965.BornAt (D.Z z).x (D.Z z).P (D.Z z).h (D.Z z).m (n z) a' i y e → (rimLen (D.Z z).x a' : ℤ) = runs.sum ∧ 0 ≤ cutIn (D.Z z) i y e σ runs false ∧ cutIn (D.Z z) i y e σ runs true ≤ rimLen (D.Z z).x a' ∧
        (∀ v d, Num (D.Z z) i 1 v d ↔ ∃ p : ℕ, Rim (D.Z z).x a' p v ∧ ((1 ≤ p ∧ (rimLen (D.Z z).x a' : ℤ) - cutIn (D.Z z) i y e σ runs true < p ∧ (p : ℤ) ≤ rimLen (D.Z z).x a' - cutIn (D.Z z) i y e σ runs false ∧
          d = rimLen (D.Z z).x a' - cutIn (D.Z z) i y e σ runs false - p) ∨ (p = 0 ∧ cutIn (D.Z z) i y e σ runs false = 0 ∧ 0 < cutIn (D.Z z) i y e σ runs true ∧ d = 0))) ∧
        ∀ k, made (D.Z z) i (k + 2) = [] := by
  have hq : ∀ᶠ z in D.F, ∃ r', (D.Z z).req i = some r' ∧ r'.address = n z ∧ isRing r' = true := of_top fun b => .of_forall fun j => by
    obtain ⟨r', h1, h2, -, -, h3, -⟩ := req_at hr b
    exact ⟨r', h1, by rw [hn]; exact (h2 j).symm, h3.trans hR⟩
  filter_upwards [hq, jump_ev hc H, hσ, adms D] with z ⟨r', h1, h2, h3⟩ ⟨k1, _, _, c, y, e, k2, k3, k4, k5, k6, _, k7⟩ h4 hA
  obtain ⟨runs, q1, q2⟩ := h4 y e k4
  refine ⟨⟨r', h1, (by cases r' <;> first | rfl | cases h3)⟩, k1, y, e, runs, k4, q1, k6, k7, ?_, fun a' hB => ?_⟩
  · have := outer_fin hA h1 h3 (by rw [h2]; exact k2) (by rw [h2]; exact k3) (by rw [h2]; exact k4) q1 q2 k5 (l := D.tick (.last i) z) (by rw [h2]; exact k7)
    rw [h2] at this; exact this
  · exact inner_fin hA h1 h3 (by rw [h2]; exact hB) q1 q2

/-- An end of a slice is a marked height of the side of the step, just after the jump. -/
theorem hp_slice (hr : (mosaicRequests (D.A false).h)[i]? = some r) (hR : isRing r = true) (hn : n = D.name i r.address.length) (hc : D.Cal n) (H : D.Jmp n i) {σ : F14.Side}
    (hσ : ∀ᶠ z in D.F, ∀ y e, D.Ev n i z y e → ∃ runs, e.step = .face σ runs ∧ 3 ≤ runs.length) (b : Bool) :
    D.world.HP n σ (D.tick (.last i)) fun z => (sideLen (D.Z z).x (n z) (D.tick (.last i) z) σ : ℤ) + 2 - (D.Z z).slice i b := by
  have C := ctx D
  have hd : D.Rd n := H.reader hc
  have R := ring_ev hr hR hn hc H hσ
  subst hn
  have h1 : ∀ᶠ z in D.F, P2069.Reads (D.Z z) (.slice i b) (D.name i r.address.length z) (.side σ (.last i)) ((sideLen (D.Z z).x (D.name i r.address.length z) (D.tick (.last i) z) σ : ℤ) + 2 - (D.Z z).slice i b) := by
    filter_upwards [R] with z ⟨⟨r', a1, a2⟩, _, y, e, runs, a3, a4, _, _, ⟨_, _, a5, _⟩, _⟩
    have := P2069.Reads.slice (b := b) a1 a2 (H z) a3 a4
    have e : ((y.frame.sideList σ).length : ℤ) + runs.length = sideLen (D.Z z).x (D.name i r.address.length z) (D.tick (.last i) z) σ + 2 := by exact_mod_cast a5.symm
    rw [e] at this; exact this
  have h2 : ∀ᶠ z in D.F, P2069.Reads (D.Z z) (.low σ (.last i) (.last i) (.last i)) (D.name i r.address.length z) (.side σ (.last i)) (sideLen (D.Z z).x (D.name i r.address.length z) (D.tick (.last i) z) σ : ℤ) := by
    filter_upwards [hd.2, H.ticks.2] with z a1 a2
    have := P2069.Reads.low (s := σ) a1 a2 a2 a2 le_rfl le_rfl
    rw [P965.low_self] at this; exact this
  have hs : D.world.HP (D.name i r.address.length) σ (D.tick (.last i)) fun z => (sideLen (D.Z z).x (D.name i r.address.length z) (D.tick (.last i) z) σ : ℤ) := C.hp_side hd H.cuts.2 σ
  have k1 := cmp h1 h2 1
  have k2 := cmp h1 h2 2
  rcases k1 with k1 | k1
  · refine .inr ⟨.last i, .slice i b, 0, _, rfl, H.ticks.2, ?_, .of_forall fun z => (add_zero _).symm⟩
    filter_upwards [h1, k1, R] with z a1 a2 ⟨_, _, y, e, runs, _, _, _, _, ⟨a3, a4, a5, _⟩, _⟩
    refine ⟨a1, ?_, .inr ?_⟩
    · cases b <;> omega
    · omega
  · rcases k2 with k2 | k2
    · refine C.hp_congr (C.hp_add hs 1) ?_
      filter_upwards [k1, k2] with z a1 a2
      replace a1 : ¬ (sideLen (D.Z z).x (D.name i r.address.length z) (D.tick (.last i) z) σ : ℤ) + 2 - (D.Z z).slice i b - (sideLen (D.Z z).x (D.name i r.address.length z) (D.tick (.last i) z) σ : ℤ) < 1 := a1
      replace a2 : (sideLen (D.Z z).x (D.name i r.address.length z) (D.tick (.last i) z) σ : ℤ) + 2 - (D.Z z).slice i b - (sideLen (D.Z z).x (D.name i r.address.length z) (D.tick (.last i) z) σ : ℤ) < 2 := a2
      show (sideLen (D.Z z).x (D.name i r.address.length z) (D.tick (.last i) z) σ : ℤ) + 2 - (D.Z z).slice i b = _
      omega
    · refine C.hp_congr (C.hp_add hs 2) ?_
      filter_upwards [k1, k2] with z a1 a2
      replace a1 : ¬ (sideLen (D.Z z).x (D.name i r.address.length z) (D.tick (.last i) z) σ : ℤ) + 2 - (D.Z z).slice i b - (sideLen (D.Z z).x (D.name i r.address.length z) (D.tick (.last i) z) σ : ℤ) < 1 := a1
      replace a2 : ¬ (sideLen (D.Z z).x (D.name i r.address.length z) (D.tick (.last i) z) σ : ℤ) + 2 - (D.Z z).slice i b - (sideLen (D.Z z).x (D.name i r.address.length z) (D.tick (.last i) z) σ : ℤ) < 2 := a2
      show (sideLen (D.Z z).x (D.name i r.address.length z) (D.tick (.last i) z) σ : ℤ) + 2 - (D.Z z).slice i b = _
      omega

end CriticalFK.P2117
#print axioms CriticalFK.P2117.seen_central
#print axioms CriticalFK.P2117.ring_ev
#print axioms CriticalFK.P2117.hp_slice
