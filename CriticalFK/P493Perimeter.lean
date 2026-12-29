import CriticalFK.P493TreeArea

/-! The perimeter of the open child is read from the matched jump. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P493
open S48

theorem run_piece_at {D : S08.Filling} {E : Piece D} {b : S08.SideLengths}
    {w : List F14.Step} {l : List (Piece D)} (h : Run D E b w l)
    {i : ℕ} {a : F14.Step} (hi : w[i]? = some a) :
    ∃ P, l[i]? = some P ∧ P.filling.1 = a.child := by
  induction h generalizing i with
  | stop => simp at hi
  | step E b c a' w l C E' hE hc hC h hr ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
      subst a'
      exact ⟨E.under C, rfl, hC⟩
    | succ i => exact ih (by simpa using hi)

theorem kid_perimeter_at {x : FDisk} {b : S08.SideLengths} {w : List F14.Step}
    {l : List (Piece x.1)} (h : Explores x b w l) {i : ℕ} {a : F14.Step}
    (hi : w[i]? = some a) : (kid x l i).1.1 = a.child := by
  obtain ⟨P, hP, hp⟩ := run_piece_at h.2.2.1 hi
  simpa only [kid, hP, Option.map_some, Option.getD_some] using hp

theorem component_perimeter_side {B : S07.Branch S05.D} (hM : S07.MatchedJumps B)
    {t : ℝ≥0} {a a' : S07.Side} {c : S05.PinchDisk S05.D}
    (hc : S07.jumpComponent B t a = some c) (ha : S07.toBool a' = c.side) :
    c.perimeter = |S07.sideJump (S07.branchPath B) a' c.time| := by
  unfold S07.jumpComponent at hc
  split_ifs at hc with he
  obtain ⟨c', h', -, -⟩ := Nat.find_spec he
  obtain rfl : c' = c := Option.some.inj (h'.symm.trans hc)
  obtain ⟨a'', ha'', -, hp, -⟩ := hM.1 _ c' h'
  have haa : a'' = a' := by cases a'' <;> cases a' <;> simp_all [S07.toBool]
  simpa only [haa] using hp

theorem piece_perimeter_side {S : StepData} (h : StepGeometry S) {j : ℕ}
    {c : S05.PinchDisk S05.D} (hc : S.piece j = some c)
    {a : S07.Side} (ha : S07.toBool a = c.side) :
    c.perimeter = |S07.sideJump S.path a c.time| := by
  unfold StepData.piece at hc
  cases he : S07.jumpEnumeration S.path j with
  | none => simp [he] at hc
  | some z =>
    simp only [he] at hc
    exact component_perimeter_side h.2.2.2.2.2.2.1 hc ha

variable {Ω : Type} [MeasurableSpace Ω]

theorem level_child_ratio {T : TreeSpace Ω} {ω : Ω} {L : LevelData}
    (hL : Level T ω L) {j : ℕ} {c : S05.PinchDisk S05.D}
    (hc : T.piece ω j = some c) :
    Tendsto (fun n => ((L.child j n).1.1 : ℝ) / L.size n) atTop (𝓝 c.perimeter) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hL.2.2.2.2.2.1 j c hc ε hε] with n hn
  obtain ⟨a, ha, s, d, hs, hd, hside, hsign, htime, hincr, hchild, hrest⟩ := hn
  have hp := kid_perimeter_at (hL.2.1 n) hs
  change dist (((kid (L.x n) (L.pieces n) (L.step j n)).1.1 : ℝ) / L.size n) c.perimeter < ε
  rw [hp, Real.dist_eq, piece_perimeter_side hL.2.2.2.1 hc ha]
  exact hchild

theorem treeNear_area {T : TreeSpace Ω} {d : ℕ} {ε : ℝ} {x : FDisk}
    {cell : S03.DiskDart x.1.2 → Set ST3.Sphere} {ω : Ω} {view : ℂ → ℂ}
    (h : TreeNear T ε d x cell ω view) : |finiteArea x - (T.disk ω).totalArea| < ε := by
  cases d with
  | zero => exact h.1
  | succ d => exact h.1.1

theorem near_area {T : TreeSpace Ω} {d : ℕ} {ε : ℝ} {x : FDisk} {ω : Ω}
    (h : Near T d ε x ω) : |finiteArea x - (T.disk ω).totalArea| < ε := by
  obtain ⟨F, -, hF⟩ := h
  exact treeNear_area hF

theorem near_area_tendsto {T : TreeSpace Ω} {d : ℕ} {x : ℕ → FDisk} {ω : Ω}
    (h : ∀ ε > 0, ∀ᶠ n in atTop, Near T d ε (x n) ω) :
    Tendsto (fun n => finiteArea (x n)) atTop (𝓝 (T.disk ω).totalArea) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [h ε hε] with n hn
  simpa only [Real.dist_eq] using near_area hn

#print axioms level_child_ratio
end CriticalFK.P493
