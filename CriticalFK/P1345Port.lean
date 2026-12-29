import CriticalFK.P1345Sees

/-! P1345: **the cover of a creating and a consuming port**: from some size on every common label with the number e in the creating and b in the
consuming port has e = f j + σ b for one of finitely many f and ONE sign σ, or (e,b) is one of finitely many places; the values are at most 70. -/
noncomputable section
open Set MeasureTheory Filter Topology CriticalFK.F07
open scoped Classical BigOperators
namespace CriticalFK.P1345
open I01 S08 P881 P799 P965 P1645 P1647 P1514
open P873 (IsCentral)
open P865 (isRing)
open P1648 (Eater port_read)

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {c : FiniteChartCode} {z : Ω × MosaicMarks}
  {δ : IntVec c.key.schema.chunks} {y : IntVec c.key.schema.first.length} {n n' : S12.Address} {S T : ℕ → List (ℕ × ℕ)} {B : ℤ}

/-- The common labels of S and T lie on finitely many lines of one slope σ, or at finitely many places. The constants of the lines and both numbers
of these places are read by the caller n of the consumer and have bounded values. -/
def CovP (p : PrimaryData Ω) (c : FiniteChartCode) (z : Ω × MosaicMarks) (δ : IntVec c.key.schema.chunks)
    (y : IntVec c.key.schema.first.length) (n : S12.Address) (S T : ℕ → List (ℕ × ℕ)) : Prop :=
  ∃ σ : ℤ, Sg σ ∧ ∃ (L : List (ℕ → ℤ)) (M : List ((ℕ → ℤ) × (ℕ → ℤ))), (∀ f ∈ L, Gd p c z δ y n 70 f) ∧
    (∀ a ∈ M, Gd p c z δ y n 70 a.1 ∧ Gd p c z δ y n 70 a.2) ∧ ∀ᶠ j in atTop, ∀ v e b : ℕ, (v, e) ∈ S j → (v, b) ∈ T j →
      (∃ f ∈ L, (e : ℤ) = f j + σ * b) ∨ ∃ a ∈ M, (e : ℤ) = a.1 j ∧ (b : ℤ) = a.2 j

theorem CovP.none (h : ∀ᶠ j in atTop, ∀ v e b : ℕ, (v, e) ∈ S j → (v, b) ∈ T j → False) : CovP p c z δ y n S T :=
  ⟨1, .inl rfl, [], [], fun _ h => (List.not_mem_nil h).elim, fun _ h => (List.not_mem_nil h).elim, h.mono fun _ hj v e b h1 h2 => (hj v e b h1 h2).elim⟩

/-- What a consumer reads at the state w: the active slot (0), slots of the side s with their distance from the active slot, one more slot of a
side (0), the target (length of the left side plus 1). -/
def Reads4 {k : ℕ+} {M : ST1.Decorated k} (w : PeelState M) (s : F14.Side) (at1 : F14.Side → ℤ) (v b : ℕ) : Prop :=
  (v = w.frame.active ∧ b = 0) ∨ (∃ q : ℕ, (w.frame.sideList s)[q]? = some v ∧ (b : ℤ) = (w.frame.sideList s).length - q) ∨
    (∃ s', ∃ q : ℕ, (w.frame.sideList s')[q]? = some v ∧ (q : ℤ) = at1 s' ∧ b = 0) ∨ (v = w.frame.target ∧ b = (w.frame.sideList .left).length + 1)

theorem reads_side {k : ℕ+} {M : ST1.Decorated k} {w : PeelState M} {at1 : F14.Side → ℤ} {s : F14.Side} {v b : ℕ} (h : (v, b) ∈ sideLabels w.frame s) :
    Reads4 w s at1 v b := by
  rcases mem_sideLabels.1 h with ⟨h0, h1⟩ | ⟨q, h1, h2⟩
  · exact .inl ⟨h1, h0⟩
  · exact .inr (.inl ⟨q, h2, by omega⟩)

/-- The side of the port i. -/
def sideOf (i : ℕ) : F14.Side := if i = 0 then .left else .right

theorem reads_fresh {k : ℕ+} {M : ST1.Decorated k} {w : PeelState M} {at1 : F14.Side → ℤ} {L : List ℕ} {i v b : ℕ}
    (h : (v, b) ∈ ((w.freshSides L)[i]?).getD []) : Reads4 w (sideOf i) at1 v b := by
  rcases i with - | - | i
  · exact reads_side (s := .left) (List.mem_filter.1 h).1
  · exact reads_side (s := .right) (List.mem_filter.1 h).1
  · exact (List.not_mem_nil h).elim

/-- **From the cover on the caller to the port.** -/
theorem AnchC.port (H : Ctx p c z δ y) {t : MosaicTime} (A : AnchC p c z δ y 40 S n t) (s0 : F14.Side)
    (hv : ∀ s, ∃ v : ℤ, |v| ≤ 10 ∧ VOn p c z δ y (fun j => sideLen (p.finite j z.1) n (stp p z.1 c.key.requests z.2 n t j) s) v)
    {at1 : F14.Side → ℕ → ℤ} (h1 : ∀ s, KK p z.1 c.key.requests z.2 n (at1 s) ∧ ∃ v : ℤ, |v| ≤ 11 ∧ VOn p c z δ y (at1 s) v)
    (hT : ∀ᶠ j in atTop, ∀ w, mosaicState (p.finite j z.1) n (stp p z.1 c.key.requests z.2 n t j) = some w → ∀ v b, (v, b) ∈ T j →
      Reads4 w s0 (fun s => at1 s j) v b) : CovP p c z δ y n S T := by
  obtain ⟨ρ, hρ, L, hL, hc⟩ := A.cov
  have C := cls H.env.set n
  let ln : F14.Side → ℕ → ℤ := fun s j => sideLen (p.finite j z.1) n (stp p z.1 c.key.requests z.2 n t j) s
  have kl : ∀ s, KK p z.1 c.key.requests z.2 n (ln s) := fun s => seen_len A.cut s
  let Q : F14.Side → List El := fun s => L false s ++ L true s
  have memQ : ∀ {b s a}, a ∈ L b s → a ∈ Q s := fun {b s a} h => List.mem_append.2 (by cases b; exacts [.inl h, .inr h])
  have key : ∀ {s a} {f : ℕ → ℤ} {w : ℤ}, a ∈ Q s → KK p z.1 c.key.requests z.2 n f → |w| ≤ 11 → VOn p c z δ y f w →
      Gd p c z δ y n 70 fun j => a.1 j + a.2 * f j := by
    intro s a f w ha k1 k2 k3
    have hb : ElS p c z δ y n s 50 a := by
      rcases List.mem_append.1 ha with h | h
      all_goals
        obtain ⟨-, g1, g2, v, g3, g4⟩ := hL _ _ _ h
        exact ⟨g1, g2, v, g3.trans (by simp [bd]), g4⟩
    obtain ⟨g1, g2, v, g3, g4⟩ := hb
    have g5 : -52 ≤ v ∧ v ≤ 52 := by
      have g3 := abs_le.1 g3
      rcases g1 with h | h <;> rw [h] at g3 <;> cases s <;> simp only [tw] at g3 <;> constructor <;> omega
    refine ⟨C.add g2 (C.sgn k1 g1), v + a.2 * w, ?_, g4.add (k3.sgn g1)⟩
    have : |a.2 * w| ≤ 11 := by rw [Sg.abs g1]; exact k2
    have := abs_le.1 this
    rw [abs_le]; constructor <;> omega
  have zero : Gd p c z δ y n 70 fun _ => 0 := ⟨C.const 0, 0, by norm_num, .const 0⟩
  obtain ⟨l, l1, l2⟩ := hv .left
  have top : Gd p c z δ y n 70 fun j => ln .left j + 1 := by
    have := abs_le.1 l1
    exact ⟨C.addc (kl .left) 1, l + 1, by rw [abs_le]; constructor <;> omega, l2.add (.const 1)⟩
  let X : F14.Side → El → List ((ℕ → ℤ) × (ℕ → ℤ)) := fun s a => [(fun j => a.1 j + a.2 * ln s j, fun _ => 0), (fun j => a.1 j + a.2 * at1 s j, fun _ => 0),
    (fun j => a.1 j + a.2 * (-1), fun j => ln .left j + 1)]
  have memX : ∀ {b s a a'}, a ∈ L b s → a' ∈ X s a → a' ∈ (Q .left).flatMap (X .left) ++ (Q .right).flatMap (X .right) := by
    intro b s a a' h2 h3
    have := List.mem_flatMap.2 ⟨a, memQ h2, h3⟩
    cases s; exacts [List.mem_append_left _ this, List.mem_append_right _ this]
  refine ⟨-(ρ * dir s0), by rcases hρ.mul (dir_sg s0) with h | h <;> rw [h] <;> simp [Sg], (Q s0).map fun a j => a.1 j + a.2 * ln s0 j,
    (Q .left).flatMap (X .left) ++ (Q .right).flatMap (X .right), fun f hf => ?_, fun a' ha' => ?_, ?_⟩
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hf
    obtain ⟨l, l1, l2⟩ := hv s0
    exact key ha (kl s0) (l1.trans (by norm_num)) l2
  · obtain ⟨s, a, ha, ha'⟩ : ∃ s, ∃ a ∈ Q s, a' ∈ X s a := by
      rcases List.mem_append.1 ha' with h | h <;> obtain ⟨a, h1, h2⟩ := List.mem_flatMap.1 h <;> exact ⟨_, a, h1, h2⟩
    obtain ⟨l, l1, l2⟩ := hv s
    obtain ⟨m1, m, m2, m3⟩ := h1 s
    simp only [X, List.mem_cons, List.not_mem_nil, or_false] at ha'
    rcases ha' with rfl | rfl | rfl
    · exact ⟨key ha (kl s) (l1.trans (by norm_num)) l2, zero⟩
    · exact ⟨key ha m1 m2 m3, zero⟩
    · exact ⟨key ha (C.const (-1)) (by norm_num) (.const (-1)), top⟩
  · filter_upwards [hc, hT, A.live] with j g1 g2 ⟨d, w, g3, g4, g5⟩ v e b he hb
    obtain ⟨g6, g7, g8⟩ := g1 d w g3 g5 v e he
    have hl : ∀ s, ((w.frame.sideList s).length : ℤ) = ln s j := fun s => by simp only [ln]; rw [sideLen_eq g5]
    rcases g2 w g5 v b hb with ⟨rfl, rfl⟩ | ⟨q, g9, g10⟩ | ⟨s, q, g9, g10, rfl⟩ | ⟨rfl, rfl⟩
    · obtain ⟨s, a, ha, h⟩ := g7 rfl
      exact .inr ⟨_, memX ha (.head _), by rw [h, hl], by simp⟩
    · obtain ⟨a, ha, h⟩ := g6 s0 q g9
      refine .inl ⟨_, List.mem_map.2 ⟨a, memQ ha, rfl⟩, ?_⟩
      rw [h, g10, hl, ← (hL _ _ _ ha).1]; ring
    · obtain ⟨a, ha, h⟩ := g6 s q g9
      exact .inr ⟨_, memX ha (.tail _ (.head _)), by rw [h, g10], by simp⟩
    · obtain ⟨s, a, ha, h⟩ := g8 rfl
      refine .inr ⟨_, memX ha (.tail _ (.tail _ (.head _))), by rw [h]; ring, ?_⟩
      push_cast; rw [hl]

/-- A consumer whose piece explores its caller. -/
theorem SeenC.port (H : Ctx p c z δ y) {t : MosaicTime} (hn : Active c n) (A : SeenC p c z δ y 40 S n t) (s0 : F14.Side) (hl : Live p z.1 c.key.requests z.2 n t)
    (hv : ∀ s, ∃ v : ℤ, |v| ≤ 10 ∧ VOn p c z δ y (fun j => sideLen (p.finite j z.1) n (stp p z.1 c.key.requests z.2 n t j) s) v)
    {at1 : F14.Side → ℕ → ℤ} (h1 : ∀ s, KK p z.1 c.key.requests z.2 n (at1 s) ∧ ∃ v : ℤ, |v| ≤ 11 ∧ VOn p c z δ y (at1 s) v)
    (hT : ∀ᶠ j in atTop, ∀ w, mosaicState (p.finite j z.1) n (stp p z.1 c.key.requests z.2 n t j) = some w → ∀ v b, (v, b) ∈ T j →
      Reads4 w s0 (fun s => at1 s j) v b) : CovP p c z δ y n S T := by
  rcases A with A | ⟨-, A⟩ | ⟨-, A⟩
  · refine .none ?_
    filter_upwards [A, hT, hl] with j k1 k2 ⟨d, w, k3, k4, k5⟩ v e b he hb
    refine k1 w k5 v (List.mem_map.2 ⟨_, he, rfl⟩) ((mem_boundary (valid_state k3 k4 k5)).2 ?_)
    rcases k2 w k5 v b hb with ⟨rfl, -⟩ | ⟨q, h, -⟩ | ⟨s, q, h, -⟩ | ⟨rfl, -⟩
    · exact .inl rfl
    · exact .inr (.inr ⟨s0, q, h⟩)
    · exact .inr (.inr ⟨s, q, h⟩)
    · exact .inr (.inl rfl)
  · exact (A hn).port H s0 hv h1 hT
  · exact A.port H s0 hv h1 hT

end CriticalFK.P1345
