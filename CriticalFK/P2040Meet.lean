import CriticalFK.P2040Mates

/-! P2040, part 5: **two copies with the same list of states at the reference times jump alike** (`Both.jumps`). Deterministic. -/
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2040
open CriticalFK.I01
open K13 (Data)
open P1552
open P598 (Inside)

/-- What is seen at a reference time: the past in O, the picture in X, and how the outside hangs together. -/
abbrev State := (S11.CellPattern × Option (Window × ℝ × Fin 3 × Bool) × Set (Sph × Sph)) × (Set Sph × Set Sph × Set (Set Sph)) × (Set (Set Sph) → Set (Sph × Sph))

def state (O₁ O₂ O₃ O X W : Window) (D : Data) (n j : ℕ) (a : ℝ≥0) : State := (key O D n j a, info O₁ O₂ X D n j a, ways O₁ O₂ O₃ O X W D n j a)

/-- All states of one copy at its reference times. -/
def states (M : Set Sph) (P O₁ O₂ O₃ O X W : Window) (w : Full) (V : Visits) : Set State :=
  {p | ∃ n j a, Visited V n ∧ Ref M P O₁ O w.2 n j a ∧ p = state O₁ O₂ O₃ O X W w.2 n j a}

/-- Two good copies of one class. -/
structure Both (M : Set Sph) (P O₁ O₂ O₃ O X W : Window) (w : Full) (V : Visits) (w' : Full) (V' : Visits) : Prop where
  wins : Wins P O₁ O₂ O₃ O X W
  fin : M.Finite
  sub : M ⊆ onSphere O₁
  off : Disjoint M (onSphere P)
  sound : Sound w V
  sound' : Sound w' V'
  marked : Marked M P O₁ w V
  marked' : Marked M P O₁ w' V'
  loops : SameLoops O₁ O X w V w' V'
  loops' : SameLoops O₁ O X w' V' w V
  same : states M P O₁ O₂ O₃ O X W w V = states M P O₁ O₂ O₃ O X W w' V'

section
variable {M : Set Sph} {P O₁ O₂ O₃ O X W : Window} {w w' : Full} {V V' : Visits} {n j m k : ℕ} {u r γ ρ : ℝ≥0}

theorem Both.symm (B : Both M P O₁ O₂ O₃ O X W w V w' V') : Both M P O₁ O₂ O₃ O X W w' V' w V :=
  ⟨B.wins, B.fin, B.sub, B.off, B.sound', B.sound, B.marked', B.marked, B.loops', B.loops, B.same.symm⟩

theorem meet_symm {D E : Data} (h : Meet P O D V n j u r E V' m k γ ρ) : Meet P O E V' m k γ ρ D V n j u r :=
  ⟨mates_symm h.mates, h.lt', h.lt, h.point.symm, h.point ▸ h.inside⟩

/-- The joint of a meeting. -/
theorem Both.joint (B : Both M P O₁ O₂ O₃ O X W w V w' V') (h : Meet P O w.2 V n j u r w'.2 V' m k γ ρ) (h0 : 0 < u) (h0' : 0 < γ) :
    ∃ a b, Joint O₁ O X W w V n j a u w' V' m k b γ := by
  have H := h.mates
  obtain ⟨a, b, A, ke, hr⟩ := exists_ref B.sound.good.level B.sound'.good.level B.wins B.fin B.sub B.off B.marked H h.lt h.lt' h0 h0' h.point h.inside
  refine ⟨a, b, ?_⟩
  rcases hr with ⟨r1, r2⟩ | ⟨rfl, rfl, hi⟩
  · have hs : state O₁ O₂ O₃ O X W w.2 n j a ∈ states M P O₁ O₂ O₃ O X W w' V' := B.same ▸ ⟨n, j, a, H.left, r1, rfl⟩
    obtain ⟨n', j', a', c1, c2, c3⟩ := hs
    have k1 : key O w.2 n j a = key O w'.2 n' j' a' := congrArg Prod.fst c3
    have k2 : info O₁ O₂ X w.2 n j a = info O₁ O₂ X w'.2 n' j' a' := congrArg (fun p => p.2.1) c3
    have k3 : ways O₁ O₂ O₃ O X W w.2 n j a = ways O₁ O₂ O₃ O X W w'.2 n' j' a' := congrArg (fun p => p.2.2) c3
    obtain ⟨rfl, rfl, e⟩ := key_inj B.sound' H.right c1 r2.1 c2.1 r2.2.1 c2.2.1 (ke.symm.trans k1)
    obtain ⟨e1, e2⟩ := state_eq (O₁ := O₁) (O₂ := O₂) (O₃ := O₃) (O := O) (X := X) (W := W) e
    exact joint_state A B.wins B.loops B.loops' B.sound.loops B.sound'.loops B.sound.cuts B.sound'.cuts (k2.trans e1.symm) (k3.trans e2.symm)
  · exact joint_inner A B.wins B.loops B.loops' B.sound.loops B.sound'.loops hi

theorem Both.positive (B : Both M P O₁ O₂ O₃ O X W w V w' V') (h : Meet P O w.2 V n j u r w'.2 V' m k γ ρ) (h0 : 0 < u) (h0' : 0 < γ) {σ : S07.Side} (hj : 0 < jump w.2 n j σ u) :
    0 < jump w'.2 m k σ γ ∧ SamePiece O W (piece w.2 n j σ u) (piece w'.2 m k σ γ) := by
  obtain ⟨a, b, J⟩ := B.joint h h0 h0'
  exact J.positive B.wins B.loops B.loops' B.sound.loops B.sound'.loops B.sound'.good.level h0 h0' hj

theorem Both.negative (B : Both M P O₁ O₂ O₃ O X W w V w' V') (h : Meet P O w.2 V n j u r w'.2 V' m k γ ρ) (h0 : 0 < u) (h0' : 0 < γ) {σ : S07.Side} (hj : jump w.2 n j σ u < 0) :
    jump w'.2 m k σ γ < 0 ∧ SamePiece O W (piece w.2 n j σ u) (piece w'.2 m k σ γ) := by
  obtain ⟨a, b, J⟩ := B.joint h h0 h0'
  have H := h.mates
  have T := two_of B.sound.good.level B.sound'.good.level H
  have hO := B.wins.o0 h.inside
  refine J.negative B.wins B.sound.loops B.sound'.loops B.sound.cuts B.sound'.cuts h.inside h.lt H.alive h.lt' H.alive' H.point H.inside ?_ ?_ h0 h0' hj
  · intro v v0 vu hv
    obtain ⟨v', a1, a2, a3⟩ := partner T vu.le h.lt.le h.lt'.le h.point hO hv
    exact ⟨v', partner_pos (B.sound.good.level.cont n H.left j) T v0 (vu.le.trans h.lt.le) (a1.trans h.lt'.le) a2 hv, a3 vu, a2⟩
  · intro v v' τ v0 vu v0' vu' e hP hp
    exact B.positive ⟨H, vu.trans h.lt, vu'.trans h.lt', e, hP⟩ v0 v0' hp

/-- Pieces of jumps are open, connected and not empty. -/
theorem Sound.piece_open (S : Sound w V) (hn : Visited V n) (h0 : 0 < u) (hu : (u : ℝ≥0∞) < life w.2 n j) {σ : S07.Side} (hj : jump w.2 n j σ u ≠ 0) :
    IsOpen (piece w.2 n j σ u) ∧ IsConnected (piece w.2 n j σ u) := by
  rcases hj.lt_or_gt with h | h
  · have := (S.cuts.cut n hn j σ u h0 hu h).1
    exact ⟨this.open (S.cuts.isOpen n hn j u hu), this.nonempty, this.conn⟩
  · obtain ⟨h1, h2, -⟩ := S.loops.sub n hn _ ⟨j, σ, u, h0, hu, h, rfl⟩
    exact ⟨h1, h2⟩

/-- **Two copies of one class jump alike.** -/
theorem Both.jumps (B : Both M P O₁ O₂ O₃ O X W w V w' V') : Jumps W P O w V w' V' := by
  intro n j u r m k γ ρ h h0 h0' σ
  have p1 : 0 < jump w.2 n j σ u ↔ 0 < jump w'.2 m k σ γ := ⟨fun hj => (B.positive h h0 h0' hj).1, fun hj => (B.symm.positive (meet_symm h) h0' h0 hj).1⟩
  have p2 : jump w.2 n j σ u < 0 ↔ jump w'.2 m k σ γ < 0 := ⟨fun hj => (B.negative h h0 h0' hj).1, fun hj => (B.symm.negative (meet_symm h) h0' h0 hj).1⟩
  refine ⟨p1, p2, ?_⟩
  have a1 := P2042.lt_life h.lt.le h.mates.alive
  have a2 := P2042.lt_life h.lt'.le h.mates.alive'
  by_cases hz : jump w.2 n j σ u = 0
  · have hz' : jump w'.2 m k σ γ = 0 := le_antisymm (not_lt.1 fun hh => (p1.2 hh).ne' hz) (not_lt.1 fun hh => (p2.2 hh).ne hz)
    rw [B.sound.loops.none n h.mates.left j σ u h0 a1 hz, B.sound'.loops.none m h.mates.right k σ γ h0' a2 hz']
    exact ⟨Iff.rfl, rfl⟩
  · have hz' : jump w'.2 m k σ γ ≠ 0 := fun hh => by
      rcases lt_or_gt_of_ne hz with hq | hq
      · exact (p2.1 hq).ne hh
      · exact (p1.1 hq).ne' hh
    obtain ⟨o1, c1⟩ := B.sound.piece_open h.mates.left h0 a1 hz
    obtain ⟨o2, c2⟩ := B.sound'.piece_open h.mates.right h0' a2 hz'
    have hS : SamePiece O W (piece w.2 n j σ u) (piece w'.2 m k σ γ) := by
      rcases lt_or_gt_of_ne hz with hq | hq
      · exact (B.negative h h0 h0' hq).2
      · exact (B.positive h h0 h0' hq).2
    have e : piece w'.2 m k σ γ ∩ onSphere W = piece w.2 n j σ u ∩ onSphere W := cut_down hS subset_union_right
    refine ⟨⟨fun hh => ?_, fun hh => ?_⟩, by ext z; exact and_congr_left fun hz => (closure_same (open_on W) e hz).symm⟩
    · rwa [same_inside o1 hh c2.isPreconnected c1.nonempty e]
    · rwa [same_inside o2 hh c1.isPreconnected c2.nonempty e.symm]

end
end CriticalFK.P2040
#print axioms CriticalFK.P2040.Both.jumps
