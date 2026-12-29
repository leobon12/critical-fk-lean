import CriticalFK.P2114Plan
import CriticalFK.P2186Path

/-! P2185: landings on rings (`P2114.Gap2`). The notions.
* `Fix v b r d c`: the position r of the rim of b is the point c of the ring d. As `P2114.Here` at the rim, but the only cuts of clocks which are used are births: a place of a rim of a bridge child is at its birth a slot of the parent, which is
  either from the start (`old`) or from the birth of one ring (`new`).
* `Slot v b p s t H d c`: the level H of the side s at the cut t of the caller b, the same two cases.
* `Bad v b r`: exceptional positions: the two ends of the rim, and places whose level at the parent is taken by the path of the parent. Almost every place is not bad, and a place which is not bad is a `Fix`. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2185
open I01 P598 P2067 P1645 P2114 P2069
open P1153 (path)
open P143 (Val FwdAt)

/-- **The position r of the rim of b is the point c of the ring d**, seen through births only. -/
inductive Fix (v : SurfaceInput) : S12.Address → ℝ → S12.Address → ℝ → Prop
  | blue {p c} : nodeAt v [] = some p → 0 < c → c < 1 → Fix v [] (c * perimOf p) [] c
  | red {p c} : nodeAt v [0] = some p → 0 < c → c < 1 → Fix v [0] ((1 - c) * perimOf p) [] c
  | whole {b n s τ L c} : Kid v b n s τ true L → 0 < c → c < 1 → Fix v (kid b n) (onRing s L c) (kid b n) c
  | old {b p n s τ L r d c} : nodeAt v b = some p → Kid v b n s τ false L → Fix v b r d c → r ≠ aimOf p → fall s (perimOf p) (aimOf p) r < lowLim (path p) s origin (τ,false) →
      sideVal (path p) s τ < fall s (perimOf p) (aimOf p) r → fall s (perimOf p) (aimOf p) r < valAt (path p) s (τ,false) →
      Fix v (kid b n) (onKid s (valAt (path p) s (τ,false)) (sideVal (path p) s τ) (fall s (perimOf p) (aimOf p) r)) d c
  | new {b p n s τ L m ρ M c} : nodeAt v b = some p → Kid v b n s τ false L → Kid v b m s ρ true M → 0 < c → c < 1 → Le (ρ,true) (τ,false) → sideVal (path p) s ρ - c * M < lowLim (path p) s (ρ,true) (τ,false) →
      sideVal (path p) s τ < sideVal (path p) s ρ - c * M → sideVal (path p) s ρ - c * M < valAt (path p) s (τ,false) →
      Fix v (kid b n) (onKid s (valAt (path p) s (τ,false)) (sideVal (path p) s τ) (sideVal (path p) s ρ - c * M)) (kid b m) c

/-- **The level H of the side s at the cut t is the point c of the ring d.** -/
def Slot (v : SurfaceInput) (b : S12.Address) (p : S12.PrimaryNode) (s : F14.Side) (t : Cut) (H : ℝ) (d : S12.Address) (c : ℝ) : Prop :=
  (∃ r, Fix v b r d c ∧ r ≠ aimOf p ∧ H = fall s (perimOf p) (aimOf p) r ∧ H < lowLim (path p) s origin t) ∨
  ∃ m ρ M, Kid v b m s ρ true M ∧ 0 < c ∧ c < 1 ∧ d = kid b m ∧ H = sideVal (path p) s ρ - c * M ∧ Le (ρ,true) t ∧ H < lowLim (path p) s (ρ,true) t

/-- Exceptional positions of rims. -/
inductive Bad (v : SurfaceInput) : S12.Address → ℝ → Prop
  | zero {b} : Bad v b 0
  | full {b p} : nodeAt v b = some p → Bad v b (perimOf p)
  | val {b p n s τ L u H} : nodeAt v b = some p → Kid v b n s τ false L → u ≤ τ → Val (sideVal (path p) s) u H →
      Bad v (kid b n) (onKid s (valAt (path p) s (τ,false)) (sideVal (path p) s τ) H)
  | up {b p n s τ L r} : nodeAt v b = some p → Kid v b n s τ false L → r ∈ Icc 0 (perimOf p) → Bad v b r →
      Bad v (kid b n) (onKid s (valAt (path p) s (τ,false)) (sideVal (path p) s τ) (fall s (perimOf p) (aimOf p) r))

/-- **No accidents.** The value after a jump down is new on its side, and it is not at an exceptional position of the rim; the target and a source are not at exceptional positions. -/
structure Generic (v : SurfaceInput) : Prop where
  new : ∀ b p s (τ u : ℝ≥0), nodeAt v b = some p → (τ : ℝ≥0∞) < lifeOf p → sideVal (path p) s τ < valAt (path p) s (τ,false) → u < τ → ¬ Val (sideVal (path p) s) u (sideVal (path p) s τ)
  land : ∀ b p s (τ : ℝ≥0) r, nodeAt v b = some p → (τ : ℝ≥0∞) < lifeOf p → sideVal (path p) s τ < valAt (path p) s (τ,false) → sideVal (path p) s τ < sideVal (path p) s 0 →
    r ∈ Icc 0 (perimOf p) → fall s (perimOf p) (aimOf p) r = sideVal (path p) s τ → ¬ Bad v b r
  aim : ∀ b p, nodeAt v b = some p → ¬ Bad v b (aimOf p)
  src : ∀ b p, nodeAt v b = some p → sourceOf p ≠ 0 → sourceOf p ∈ Ioo (0:ℝ) 1 ∧ ¬ Bad v b (srcOf p)

theorem Slot.fix {v : SurfaceInput} {b : S12.Address} {p : S12.PrimaryNode} {n : ℕ} {s : F14.Side} {τ : ℝ≥0} {L H : ℝ} {d : S12.Address} {c : ℝ} (hp : nodeAt v b = some p) (hn : Kid v b n s τ false L)
    (h : Slot v b p s (τ,false) H d c) (h1 : sideVal (path p) s τ < H) (h2 : H < valAt (path p) s (τ,false)) :
    Fix v (kid b n) (onKid s (valAt (path p) s (τ,false)) (sideVal (path p) s τ) H) d c := by
  rcases h with ⟨r, h3, h4, rfl, h5⟩ | ⟨m, ρ, M, h3, h4, h5, rfl, rfl, h6, h7⟩
  · exact .old hp hn h3 h4 h5 h1 h2
  · exact .new hp hn h3 h4 h5 h6 h7 h1 h2

theorem alive_of {v : SurfaceInput} {b : S12.Address} {p : S12.PrimaryNode} {n : ℕ} {s : F14.Side} {τ : ℝ≥0} {f : Bool} {L : ℝ} (hp : nodeAt v b = some p) (h : Kid v b n s τ f L) : 0 < τ ∧ (τ : ℝ≥0∞) < lifeOf p ∧ 0 < L := by
  obtain ⟨⟨p', c, h1, h2, h3, h4, h5, -⟩, c', h6, -, h7⟩ := h
  cases h1.symm.trans hp
  cases h2.symm.trans h6
  exact ⟨h4, h5, h7 ▸ h3⟩

theorem Fix.here {v : SurfaceInput} {b : S12.Address} {r : ℝ} {d : S12.Address} {c : ℝ} (h : Fix v b r d c) : Here v b none r d c := by
  induction h with
  | blue h1 h2 h3 => exact .blue h1 h2 h3
  | red h1 h2 h3 => exact .red h1 h2 h3
  | whole h1 h2 h3 => exact .whole h1 h2 h3
  | old hp hn _ h2 h3 h4 h5 ih =>
    obtain ⟨a1, a2, -⟩ := alive_of hp hn
    exact .born hp hn (.stay hp (.start hp ih h2) (.inl a1) a2 h3) h4 h5
  | new hp hn hm h1 h2 h3 h4 h5 h6 =>
    obtain ⟨a1, a2, -⟩ := alive_of hp hn
    exact .born hp hn (.stay hp (.ring hp hm h1 h2) h3 a2 h4) h5 h6

theorem Slot.here {v : SurfaceInput} {b : S12.Address} {p : S12.PrimaryNode} {s : F14.Side} {t : Cut} {H : ℝ} {d : S12.Address} {c : ℝ} (hp : nodeAt v b = some p) (ht : (t.1 : ℝ≥0∞) < lifeOf p) (h0 : Le origin t)
    (h : Slot v b p s t H d c) : Here v b (some (s,t)) H d c := by
  rcases h with ⟨r, h3, h4, rfl, h5⟩ | ⟨m, ρ, M, h3, h4, h5, rfl, rfl, h6, h7⟩
  · exact .stay hp (.start hp h3.here h4) h0 ht h5
  · exact .stay hp (.ring hp h3 h4 h5) h6 ht h7

end CriticalFK.P2185
