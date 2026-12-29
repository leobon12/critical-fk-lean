import CriticalFK.P1931Start
import CriticalFK.P1927Reads
import CriticalFK.P1927Duo
import CriticalFK.P1492Setup

/-! P1931: the helper block, and every edge of the disk in use. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1931
open I01 S03 ST1 P490 P506 P579 P1487 P1492 P1488 P1927

variable {n n' : ℕ+} {M : ST1.Decorated n} {M' : ST1.Decorated n'}

/-- All what is known of two stages with one record, for the helper. -/
structure HData (W : Stage M) (W' : Stage M') (e : PassageCase) (r P : ℝ) (R : PassageRecord) (N F κ d Λ c δ₀ δ₁ δ₀' δ₁' : ℤ) : Prop where
  tw : Twins W W' e r P R
  big : Big e r P
  disj : Disjoint (W.near e r P) (W.far e r P)
  sizes : Sizes e r P N F κ d Λ
  rim : Rim W W' e r P c δ₀ δ₁ δ₀' δ₁'
  hc : 3 * c ≤ 3 * F - N ∧ 3 * F - N ≤ 3 * c + 2
  one : HOne W e r P N F κ d Λ
  one' : HOne W' e r P N F κ d Λ
  two : HTwo W W' e r P N Λ δ₀ δ₁ δ₀' δ₁'
  anch : Anch W e P δ₀ δ₁
  anch' : Anch W' e P δ₀' δ₁'

theorem helper_far {W : Stage M} {e : PassageCase} {r P : ℝ} {y : ℕ} (h1 : helperOuterCut e r ≤ y) (h2 : y < W.run.steps.length) :
    W.inner.exposed y ∪ (W.inner.child y).cell ⊆ W.far e r P :=
  union_subset (fun _ hx => .inl (.inr (.inl (.inl (mem_iUnion₂.2 ⟨y, ⟨h1, h2⟩, hx⟩))))) fun _ hx => .inl (.inr (.inl (.inr (mem_iUnion₂.2 ⟨y, ⟨h1, h2⟩, hx⟩))))

theorem helper_end {W : Stage M} {e : PassageCase} {r P : ℝ} (hk : W.Ok e r P) : (W.inner.state (helperOuterCut e r)).cell ⊆ W.far e r P := by
  have dr : Drawn W.inner := hk.drawn 2
  have := state_far (t := 0) (o₂ := helperOuterCut e r) (far := W.far e r P) dr (W := W.run.steps.length) rfl (state_last dr).symm
    (fun u hu => helper_far (by omega) hu.2) (fun _ hx => .inl (.inr (.inr hx))) (by have := hk.long; omega)
  rwa [Nat.zero_add] at this

section Main
variable {W : Stage M} {W' : Stage M'} {e : PassageCase} {r P : ℝ} {R : PassageRecord} {N F κ d Λ c δ₀ δ₁ δ₀' δ₁' : ℤ}
  (D : HData W W' e r P R N F κ d Λ c δ₀ δ₁ δ₀' δ₁')
include D

local notation "NearC" => Cls (W.near e r P) (RelS W W' e r P) (W'.Gap e r P)
local notation "FarC" => Cls (W.far e r P) (RelS W W' e r P) (OutS W W' e r P)
local notation "EE" => Two.EdgeOK (W.near e r P) (W.far e r P) (RelS W W' e r P) (W'.Gap e r P) (OutS W W' e r P)

theorem helper_duo : ∃ K, Duo (innerW D.tw.ok) (innerW D.tw.ok') (helperInner e r) (helperInner e r) 0 0 (helperOuterCut e r - helperInner e r)
    (W.run.height (helperInner e r) - Λ) (W'.run.height (helperInner e r) - Λ) (W.run.floor (helperInner e r) + Λ) (W'.run.floor (helperInner e r) + Λ)
    (W.run.height (helperInner e r)) (W.run.floor (helperInner e r)) (W.near e r P) (W.far e r P) (RelS W W' e r P) (W'.Gap e r P) (OutS W W' e r P) K ∧
    ∀ y, helperInner e r ≤ y → y < helperOuterCut e r → ∀ t t', K y (.inl t) (.inl t') ↔ StepRel (W.inner.state y) (W.inner.child y) (W'.inner.state y) (W'.inner.child y) (P1927.stp W.run y) t t' := by
  have hk := D.tw.ok
  have hk' := D.tw.ok'
  have O := D.one
  have O' := D.one'
  have T := D.two
  have a1 := O.le
  have a2 := O.long
  have a3 := O'.long
  have a4 := O.one
  have s1 := D.sizes.N0
  have s2 := D.sizes.Λ0
  have s3 := D.sizes.far
  have sp := O.sep
  have sp' := O'.sep
  have l₁ : ∀ i ≤ 0, W'.run.height (helperInner e r + i) - (W'.run.height (helperInner e r) - Λ) = W.run.height (helperInner e r + i) - (W.run.height (helperInner e r) - Λ) ∧
      W'.run.floor (helperInner e r + i) - (W'.run.floor (helperInner e r) + Λ) = W.run.floor (helperInner e r + i) - (W.run.floor (helperInner e r) + Λ) ∧
      W.run.height (helperInner e r) - Λ ≤ W.run.height (helperInner e r + i) ∧ W.run.floor (helperInner e r + i) ≤ W.run.floor (helperInner e r) + Λ := by
    intro i hi
    obtain rfl : i = 0 := by omega
    simp only [Nat.add_zero]; omega
  have l₂ : ∀ i ≤ helperOuterCut e r - helperInner e r, W'.run.height (helperInner e r + 0 + 0 + i) - (W'.run.height (helperInner e r) - Λ) = W.run.height (helperInner e r + 0 + 0 + i) - (W.run.height (helperInner e r) - Λ) ∧
      W'.run.floor (helperInner e r + 0 + 0 + i) - (W'.run.floor (helperInner e r) + Λ) = W.run.floor (helperInner e r + 0 + 0 + i) - (W.run.floor (helperInner e r) + Λ) ∧
      W.run.height (helperInner e r) - Λ ≤ W.run.height (helperInner e r + 0 + 0 + i) ∧ W.run.floor (helperInner e r + 0 + 0 + i) ≤ W.run.floor (helperInner e r) + Λ := by
    intro i hi
    have := T.lab i hi
    simp only [Nat.add_zero]; omega
  have ret : ∀ {x x'}, Ret (helperInner e r) (helperInner e r) 0 0 (helperOuterCut e r - helperInner e r) x x' →
      ∃ k < count e r 2, x = W.first e r 2 + k ∧ x' = W'.first e r 2 + k := by
    rintro x x' (⟨i, hi, -⟩ | ⟨i, hi, rfl, rfl⟩)
    · omega
    · exact ⟨i, by simpa [count] using hi, by simp [Stage.first], by simp [Stage.first]⟩
  obtain ⟨K, p1, p2⟩ := pars_of (innerW hk) (innerW hk') (a := helperInner e r) (a' := helperInner e r) (n₁ := 0) (c := 0) (n₂ := helperOuterCut e r - helperInner e r)
    (by omega) (by omega) (by omega) (by omega) l₁ l₂ (fun x x' hx => by
      obtain ⟨k, h1, rfl, rfl⟩ := ret hx
      exact step_data D.tw h1) (by rw [inner0 hk, inner0 hk', hk.polyBlue, hk'.polyBlue]; exact D.rim.blue)
  have nr : ∀ i < (W.inner.state (helperInner e r)).filling.1, (W.run.height (helperInner e r) ≤ W.run.height (helperInner e r) - i ∨ W.run.height (helperInner e r) - i < W.run.floor (helperInner e r)) →
      (W.inner.state (helperInner e r)).slotTrace i ⊆ W.near e r P := by
    intro i hi h
    have q := (innerW hk).per (helperInner e r) (by omega)
    obtain rfl : i = 0 := by omega
    obtain ⟨s, hs⟩ := sd_exists _ hi
    rw [sd_trace hs]
    exact helper_band D.sizes a4 O.h0 hi hs (.inl rfl)
  refine ⟨K, ?_, fun y h1 h2 => p2 y y (.inr ⟨y - helperInner e r, by omega, by omega, by omega⟩)⟩
  refine ⟨by omega, by omega, by omega, by omega, l₁, l₂, by omega, fun x h1 h2 => ?_, fun x h1 h2 => ?_, D.disj, nr, nr, p1, fun x x' hx t t' h => ?_, fun x h1 h2 => by omega, ?_, ?_⟩
  · obtain rfl : x = helperInner e r := by omega
    exact ⟨le_rfl, le_rfl⟩
  · obtain rfl : x = helperInner e r := by omega
    omega
  · have h3 := (p2 x x' hx t t').1 h
    obtain ⟨k, h1, e1, e2⟩ := ret hx
    subst e1 e2
    have h4 := (p2 _ _ hx _ _).1 ((p1 _ _ hx).seam h)
    exact ⟨named_rel D.tw h1 h3, named_rel D.tw h1 h4, (p1 _ _ hx).sim h⟩
  · exact fun L s s' h => start D.sizes hk hk' D.rim D.hc O O' T D.big D.disj D.tw.whole h
  · exact fun j hj s' h h1 h2 => start_mid D.sizes hk' D.rim D.hc O' D.big h h1 h2

/-- One side of an edge which is used in the first part of the helper. -/
theorem gap_side {x : ℕ} (hx : x < helperInner e r) {q'} (h1 : .inr q' ∈ range (W'.inner.state x).dart) (h2 : .inr q' ∉ range (W'.inner.state (x+1)).dart) :
    NearC (.inr q') := by
  have hk' := D.tw.ok'
  have w := innerW hk'
  have O' := D.one'
  have a1 := O'.le
  have a2 := O'.long
  have hW : x < W'.run.steps.length := by omega
  rcases behind (w.geo x hW.le) (w.geo (x+1) hW) h1 h2 with ⟨t, h3, h4⟩ | ⟨i, hi, h3⟩
  · exact .inl ⟨t, h3, inner_gap hk' D.big hx h4⟩
  · by_contra h4
    have key : ¬ (-3 * κ - 1 ≤ W'.run.height x - i ∨ W'.run.height x - i ≤ W'.run.floor 0 + 3 * κ + 1) := fun h =>
      h4 (touched D.sizes D.tw.ok hk' D.rim D.hc D.one O' D.two D.big D.disj hx.le hi h3 h)
    have b1 := O'.osc x hx.le
    have b2 := O'.osc (x+1) hx
    have s1 := D.sizes.κ0
    simp only [abs_le] at b1 b2
    exact h2 (w.stays hW h3 (by omega) (by omega))

/-- After the block of the helper everything is far. -/
theorem tail_state {x j : ℕ} {s'} (h1 : helperOuterCut e r ≤ x) (h2 : x ≤ W'.run.steps.length) (hj : j < (W'.inner.state x).filling.1) (hs : sd (W'.inner.state x) j = some s') : FarC s' := by
  have hk' := D.tw.ok'
  have w := innerW hk'
  have O := D.one
  have a1 := O.le
  obtain ⟨K, H, -⟩ := helper_duo D
  have e0 : helperInner e r + 0 + 0 + (helperOuterCut e r - helperInner e r) = helperOuterCut e r := by omega
  rcases w.prov h1 h2 hj hs with ⟨y, h3, h4, t, h5, h6⟩ | ⟨i, h3, h4, -⟩
  · exact .inl ⟨t, h5, outs_inner hk' D.big h3 (by omega) h6.1⟩
  · have g := H.state₂ le_rfl
    have m := H.mid₂ _ le_rfl
    have v := H.v₂ _ le_rfl
    rw [e0] at g m v
    rcases Two.partner g h3 h4 with ⟨s, L, h6, -⟩ | h6
    · refine (v L s s' h6).toFar D.disj ?_
      obtain ⟨k, k', -, -, e1, -⟩ := h6
      rw [← sd_trace e1]; exact (slotTrace_cell _ _).trans (helper_end D.tw.ok)
    · exact m i h3 s' h4 h6.1 h6.2

/-- **Every edge of the disk in use.** -/
theorem used_edge {q' : TutteTriangle M'} (hq : .inr q' ∈ range W'.used.dart) : EE (.inr q') := by
  have hk' := D.tw.ok'
  have w := innerW hk'
  have O' := D.one'
  have a1 := O'.le
  have a2 := O'.long
  have hp : 0 < W'.poly.filling.1 := by
    have := O'.wide; have := D.sizes.Λ0; have := D.sizes.N0; have := D.sizes.far; omega
  have hc0 : 0 < c ∧ c ≤ F := by have := D.hc; have := D.sizes.N0; have := D.sizes.far; omega
  obtain ⟨p', hp'⟩ : ∃ p', tutteFlip M' (.inr q') = .inr p' := ⟨_, rfl⟩
  have fl : ∀ {T : EmbeddedDisk M'}, DiskGeometry T → (.inr q' ∈ range T.dart ↔ .inr p' ∈ range T.dart) := fun {T} g => by
    rw [← hp']
    exact ⟨mem_flip g, fun h => by have := mem_flip g h; rwa [P70.tutteFlip_involutive] at this⟩
  by_cases h0 : .inr q' ∈ range W'.poly.dart
  swap
  · refine .inr (.inr ⟨side_far D.sizes hk' D.rim hc0 D.big hq h0 hp, ?_⟩)
    rw [hp']
    exact side_far D.sizes hk' D.rim hc0 D.big ((fl (P1927.used_geo hk')).1 hq) (fun h => h0 ((fl hk'.polyGeo).2 h)) hp
  rw [← inner0 hk'] at h0
  rcases Walk.ownerB (S := W'.inner.state) (Nat.zero_le _) le_rfl h0 with ⟨x, -, hx, h1, h2⟩ | h1
  · have g1 := w.geo x hx.le
    have g2 := w.geo (x+1) hx
    rcases lt_or_ge x (helperInner e r) with h3 | h3
    · refine .inr (.inl ⟨gap_side D h3 h1 h2, ?_⟩)
      rw [hp']; exact gap_side D h3 ((fl g1).1 h1) (fun h => h2 ((fl g2).2 h))
    rcases lt_or_ge x (helperOuterCut e r) with h4 | h4
    · obtain ⟨K, H, -⟩ := helper_duo D
      exact H.edge h3 (by omega) h1 h2
    · have key : ∀ {q}, .inr q ∈ range (W'.inner.state x).dart → .inr q ∉ range (W'.inner.state (x+1)).dart → FarC (.inr q) := fun {q} h5 h6 => by
        rcases behind g1 g2 h5 h6 with ⟨t, h3, h7⟩ | ⟨i, hi, h3⟩
        · exact .inl ⟨t, h3, outs_inner hk' D.big h4 hx.le h7.1⟩
        · exact tail_state D h4 hx.le hi h3
      refine .inr (.inr ⟨key h1 h2, ?_⟩)
      rw [hp']; exact key ((fl g1).1 h1) (fun h => h2 ((fl g2).2 h))
  · have g1 := w.geo _ le_rfl
    have key : ∀ {q}, .inr q ∈ range (W'.inner.state W'.run.steps.length).dart → FarC (.inr q) := fun {q} h5 => by
      rcases behind_last g1 h5 with ⟨t, h3, h7⟩ | ⟨i, hi, h3⟩
      · exact .inl ⟨t, h3, outs_inner hk' D.big a2 le_rfl h7⟩
      · exact tail_state D a2 le_rfl hi h3
    refine .inr (.inr ⟨key h1, ?_⟩)
    rw [hp']; exact key ((fl g1).1 h1)
end Main

end CriticalFK.P1931
