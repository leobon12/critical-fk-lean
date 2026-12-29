import CriticalFK.P1488Plan

/-! P1931: the repaired text of `P1488.GapSeam` and `P1488.GapBlocks`: the near and the far set
of the first stage are three free stars apart. The plan for `H19.GapHelped` works with the repaired gaps. -/
noncomputable section
open Set Filter
open scoped Classical
namespace CriticalFK.P1931
open I01 S03 ST1 P506 P579 P1492 P1488

variable {n : ℕ+} {M : ST1.Decorated n}

/-- Three free stars between the near and the far set of a stage. -/
def Apart (W : Stage M) (e : PassageCase) (r P : ℝ) : Prop := Disjoint ((starHull W.disk)^[3] (W.near e r P)) (W.far e r P)

def GapBlocksApart : Prop := ∀ (e : PassageCase) (d : ℕ), e.Valid d → e.hasHelper = true → ∃ L : ℝ, ∀ r P : ℝ, L ≤ r → L ≤ P →
  ∀ (n n' : ℕ+) (M : ST1.Decorated n) (M' : ST1.Decorated n') (W : Stage M) (W' : Stage M') (R : PassageRecord),
    Twins W W' e r P R → Apart W e r P → MatchOn W W' e r P (W.seamFlags)ᶜ (W'.seamFlags)ᶜ ∧ TipsMatch W W' e r P

def GapSeamApart : Prop := ∀ (e : PassageCase) (d : ℕ), e.Valid d → e.hasHelper = true → ∃ L : ℝ, ∀ r P : ℝ, L ≤ r → L ≤ P →
  ∀ (n n' : ℕ+) (M : ST1.Decorated n) (M' : ST1.Decorated n') (W : Stage M) (W' : Stage M') (R : PassageRecord),
    Twins W W' e r P R → Apart W e r P → MatchOn W W' e r P W.seamFlags W'.seamFlags ∧ SeamTips W W' e r P

theorem iterate_mono (D : EmbeddedDisk M) {A B : Set (FlagSphere M.1.val)} (h : A ⊆ B) (k : ℕ) : (starHull D)^[k] A ⊆ (starHull D)^[k] B := by
  induction k with
  | zero => exact h
  | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply']; exact starHull_mono D ih

/-- `P1488.GapHelped_plan` with the repaired gaps 4 and 5. -/
theorem GapHelped_repaired (h1 : CriticalFK.P1488.GapCurve) (h2 : CriticalFK.P1488.GapOrdinary) (h3 : CriticalFK.P1488.GapCompletion)
    (h4 : GapBlocksApart) (h5 : GapSeamApart) : CriticalFK.H19.GapHelped := by
  intro _
  refine ⟨allNames, fun c buffers s e a level hb hs he hh hl => ?_⟩
  obtain ⟨L2, h2⟩ := h2 e _ he hh
  obtain ⟨L3, h3⟩ := h3 e _ he hh
  obtain ⟨L4, h4⟩ := h4 e _ he hh
  obtain ⟨L5, h5⟩ := h5 e _ he hh
  obtain ⟨L1, hL⟩ := cut_large he.1
  let K : ℝ := max 1 (max L1 (max L2 (max L3 (max L4 L5))))
  have hK : 1 ≤ K ∧ L1 ≤ K ∧ L2 ≤ K ∧ L3 ≤ K ∧ L4 ≤ K ∧ L5 ≤ K := by
    simp only [K, le_max_iff, le_refl, true_or, or_true, and_self]
  obtain ⟨k0, k1, k2, k3, k4, k5⟩ := hK
  have hkind : e.kind = .positive ∨ e.kind = .negative := by simpa [PassageCase.hasHelper] using hh
  have hw : e.kind ≠ .initialWall := by rcases hkind with h | h <;> rw [h] <;> decide
  filter_upwards [hl, P1398.units_large hs K, P580.perimeter_bounds hs (show 0 < K by linarith)] with n hn hr hP
  have hr := hr.2 _ hn
  have hP := (hP _ hn).1
  generalize levelTime c (s n) (level n) = r at *
  generalize levelPerimeter c (s n) (level n) = P at *
  intro r' P' y hy R hR J hJ hd
  obtain ⟨hr0, hi, hcl⟩ := hL r (k1.trans hr)
  obtain ⟨ht, W, hW⟩ := h2 r P (k2.trans hr) (k2.trans hP) buffers.red y hy hR J hJ
  have h0 : R.before.moves ≠ [] := by
    intro h
    have h' : R.before.moves.length = cutLength e r false := hR.2.1
    rw [h, List.length_nil] at h'
    omega
  have hap : Apart W e r P := by
    unfold Apart; rw [hW.disk]; exact hd.mono (iterate_mono _ hW.near 3) hW.far
  have self : Twins W W e r P R := ⟨hR, hW.ok, hW.ok, hW.whole, hW.reads, hW.reads, rfl⟩
  have m0 := match_of (h5 r P (k5.trans hr) (k5.trans hP) _ _ _ _ W W R self hap).1
    (h4 r P (k4.trans hr) (k4.trans hP) _ _ _ _ W W R self hap).1
  -- every quiet dart has a name
  have named : ∀ q ∈ quietDartsY buffers.red e r P y J, ∃ x : Name, W.Named e r P x (q, false) := by
    intro q hq
    have m1 := (Match.mono_far (Match.mono_far m0 (fat_mono _ hW.far)).symm (fat_mono _ hW.near)).symm
    rw [hW.disk] at m1
    have hq' : q ∈ quietDarts buffers.red (Coloured.interiorAt buffers.red J)
        (fat (Coloured.interiorAt buffers.red J) (nearY buffers.red e r P y J) ∪
          fat (Coloured.interiorAt buffers.red J) (farY buffers.red e r P y J)) := (quietDarts_fat buffers.red).symm ▸ hq
    obtain ⟨-, -, -, x, hx, -⟩ := m1.quiet_dart hq' (p := triangleCorner 0) (corner_side (by decide))
    exact ⟨x, hx⟩
  let x : ST1.Dart (ST4.size J.index) → ℕ := fun q =>
    if h : ∃ x : Name, W.Named e r P x (q, false) then Encodable.encode h.choose else 0
  have hx : ∀ q ∈ quietDartsY buffers.red e r P y J, ∃ v, W.Named e r P v (q, false) ∧ x q = Encodable.encode v := fun q hq =>
    ⟨(named q hq).choose, (named q hq).choose_spec, dite_eq_left (named q hq)⟩
  refine ⟨ht, x, ?_, ?_, ?_⟩
  · intro q hq q' hq' he'
    obtain ⟨v, hv, e1⟩ := hx q hq
    obtain ⟨v', hv', e2⟩ := hx q' hq'
    obtain rfl : v = v' := Encodable.encode_injective (e1.symm.trans (he'.trans e2))
    exact congrArg Prod.fst (m0.right ⟨v, hv, hv⟩ ⟨v, hv, hv'⟩)
  · intro q hq
    obtain ⟨v, hv, e1⟩ := hx q hq
    rw [e1]
    exact listed h0 (named_bound hW.ok hW.reads hv)
  · intro z hz hbz
    have hzr : passageRecord e r P (actualView e r a z.1) = R := record_eq allNames hz
    have hs1 : R.helper.isSome = true := by
      have := hR.2.2.2.2.2.2.2.2.2.2.2
      rw [hh] at this
      obtain ⟨B, hB, -⟩ := this
      exact Option.isSome_iff_exists.2 ⟨B, hB⟩
    have hs2 : decide (R.tags.transfer ≠ .none) = true := by
      have : R.tags = e.tags := hR.2.2.2.2.2.1
      rw [this]
      rcases hkind with h | h <;> simp [PassageCase.tags, h]
    rw [hs1, hs2] at hbz
    obtain ⟨W', hW'⟩ := h3 r P (k3.trans hr) (k3.trans hP) _ buffers.red a z (hzr ▸ hR) hbz
    have tw : Twins W W' e r P R := ⟨hR, hW.ok, hW'.ok, hW.whole, hW.reads, hzr ▸ hW'.reads, by rw [hW.disk, hW'.disk]; rfl⟩
    obtain ⟨a1, a2⟩ := h4 r P (k4.trans hr) (k4.trans hP) _ _ _ _ W W' R tw hap
    obtain ⟨b1, b2⟩ := h5 r P (k5.trans hr) (k5.trans hP) _ _ _ _ W W' R tw hap
    refine carried_of hJ hW hW' hi (P1398.cut_le he.1 hr0 true) hw (match_of b1 a1) ?_ ?_ a2 b2 (h1 _ _ z) hd
    · intro u' hu
      exact (em (u' ∈ W'.seamFlags)).elim (fun h => b1.gapInside h hu) fun h => a1.gapInside h hu
    · intro u u' hu
      exact (em (u' ∈ W'.seamFlags)).elim (fun h => b1.inside h hu) fun h => a1.inside h hu

end CriticalFK.P1931
