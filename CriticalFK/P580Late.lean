import CriticalFK.P580Helper

/-! P580: a late base behind which a helper starts next to the target has a regular buffered record
(pp. 184--187). -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped Classical BigOperators ENNReal
namespace CriticalFK.P580
open I01 F14 S19 P587 S20

variable {c : ScaleParameters} {s : ℕ → LargeParameters} {e : PassageCase} {D : ℚ} {j n : ℕ}
  {a : Fin c.moment} {z : (HelperSample × (Fin c.moment → ℤ)) × ℤ}

theorem view_read (hR : Ready c s e j n a z) :
    (actualView e (levelTime c (s n) z.2) a z.1).aperture =
      readAperture z.1.1 z.1.2 (levelTime c (s n) z.2) a e.half.coordinate (!e.half.forward) := hR.aperture

theorem charge_view (hR : Ready c s e j n a z) (hk : e.kind ≠ .none) :
    (actualView e (levelTime c (s n) z.2) a z.1).charge = chargeAt z.1.1 z.1.2 (levelTime c (s n) z.2) a
      e.half.coordinate (!e.half.forward) e.prescription := by
  refine charge_congr ?_ _
  rw [← view_read hR]
  unfold actualView readAperture
  dsimp only
  rw [ite_eq_right hk, Nat.ceil_natCast]
  cases e.half.forward <;> rfl

theorem main_band (z : FiniteBalancedSample) {u : ℕ} (hu : u < (balancedTrace z.code).steps.length) :
    0 ≤ (balancedTrace z.code).height u - (balancedTrace z.code).floor u + 1 ∧
      (balancedTrace z.code).height u - (balancedTrace z.code).floor u + 1 ≤ 2 * z.1 := by
  obtain ⟨h1,h2,-⟩ := code_facts z.disk.1 z.disk.2
  have hv : ValidWord (balancedTrace z.code).perimeter ((balancedTrace z.code).steps.map Prod.fst) := by
    rw [P574.trace_word]; exact run_valid _ _ _ h1
  have h3 := (run_band z.code.perimeter (segmentBudget z.code.perimeter) z.code h1 u (by
    rw [main_length] at hu; exact hu)).2
  rw [width _ hv hu.le, P574.trace_word]
  have h4 : z.code.perimeter = z.1 := h2
  have h5 : (endPerimeter (balancedTrace z.code).perimeter ((balancedSegment z.code).word.take u) : ℤ) ≤
      2 * z.1 := by rw [← h4]; exact_mod_cast h3
  omega

/-- Runs of a ring step before the stopping time which is not exceptional. -/
theorem ring_good {K ε : ℝ} (hz : z.1.1.main.1 = (s n).p) (hbad : z ∉ BadRing c s K ε n) {u : ℕ}
    {side : Side} {runs : List ℕ} (hx : z.1.1.trace.steps[u]?.map Prod.fst = some (.face side runs))
    (hu : u + 1 < z.1.1.trace.steps.length) :
    runs ∉ P394.badChunks K ε (levelPerimeter c (s n) z.2) := by
  intro hr
  have hword : z.1.1.trace.steps.map Prod.fst = z.1.1.main.word := P574.main_word _
  have hx' : (z.1.1.trace.steps.map Prod.fst)[u]? = some (.face side runs) := by
    rw [List.getElem?_map]; exact hx
  refine hbad ⟨_, hword ▸ List.mem_of_getElem? hx', side, runs, rfl, ?_, hr⟩
  have h1 := (main_band z.1.1.main (u := u) (by change u < z.1.1.trace.steps.length; omega)).1
  have h2 := (main_band z.1.1.main hu).2
  obtain ⟨h3,h4⟩ := step_values _ hx
  change 0 ≤ z.1.1.trace.height u - z.1.1.trace.floor u + 1 at h1
  change z.1.1.trace.height (u+1 : ℕ) - z.1.1.trace.floor (u+1 : ℕ) + 1 ≤ _ at h2
  have h5 := part_add (.face side runs)
  simp only [Step.increment] at h5
  rw [h3, h4, hz] at h2
  omega

theorem seam_numbers (he : e.regime = reg D j) (hD : 0 < D) {P : ℝ} (hP : 1 ≤ P) (hDP : 10 ≤ D*P) :
    (D:ℝ)/21*P ≤ seamNear e P ∧ (seamNear e P : ℝ) < D/21*P + 1 ∧ (seamFar e P : ℝ) ≤ D*P ∧
      seamNear e P ≤ seamFar e P ∧ 0 < seamNear e P := by
  have hv : (e.regime.v : ℝ) = D/21 := by rw [he]; simp only [reg]; push_cast; rfl
  have hd : (e.regime.D : ℝ) = D := by rw [he]; rfl
  have hD' : (0:ℝ) < D := by exact_mod_cast hD
  have h1 : (D:ℝ)/21*P ≤ seamNear e P := by rw [← hv]; exact Nat.le_ceil _
  have h2 : (seamNear e P : ℝ) < D/21*P + 1 := by rw [← hv]; exact Nat.ceil_lt_add_one (by rw [hv]; positivity)
  have h3 : (D:ℝ)*P < seamFar e P + 1 := by rw [← hd]; exact Nat.lt_floor_add_one _
  refine ⟨h1,h2,by rw [← hd]; exact Nat.floor_le (by rw [hd]; positivity),?_,?_⟩
  · have : (seamNear e P : ℝ) < seamFar e P + 1 := by linarith
    exact Nat.lt_succ_iff.1 (by exact_mod_cast this)
  · have : (0:ℝ) < seamNear e P := by linarith
    exact_mod_cast this

section Views
variable (z : FiniteBalancedSample) {T : SegmentTrace} (hT : T = balancedTrace z.code) {A : Aperture} {H : ℤ}
  {u₀ u₁ near far y : ℕ} {B : ℝ} (hB : (near:ℝ) + 2 ≤ B) (hA : ¬ (A.kind = .none ∨ A.kind = .initialWall))
  (hy : T.apertureSlot A.step H = some y)
include hT hB hA hy

omit hB hA hy in
theorem child_size {u : ℕ} {x : Step} (hx : T.steps[u]?.map Prod.fst = some x) :
    (T.fillingAt u).1 = x.child := by
  rw [hT]
  refine (disk_perimeter z u).trans (child_get _ _ _ _ ?_)
  rw [List.getElem?_map, ← hx, hT]

/-- The disk which is lost in the future, or the final one. -/
theorem loss_view (hc : Cleared T H true A u₁ B) (hAe : A = T.aperture H false u₀) :
    (A.kind = .survivor ∨ A.kind = .negative) ∧
      Slots T A.step (T.fillingAt A.step).1 H (-(near:ℤ)) y near near := by
  obtain ⟨f1,f2,f3,-⟩ := hc.future rfl
  have hin := hc.inside A.step (by simp only [ite_true]; exact ⟨f1,le_rfl⟩)
  have hrg : Range true A u₁ A.step := by simp only [Range, ite_true]; exact ⟨f1,by omega⟩
  have hr0 := hc.far A.step f2 hrg
  have hcases := aperture_future_cases T (H := H) u₀
  rw [← hAe] at hcases
  rcases hcases with h | ⟨h,h1,-⟩ | ⟨h,-,h1,h2,-⟩
  · exact absurd (Or.inl h) hA
  · refine ⟨Or.inl h,?_⟩
    obtain ⟨g1,g2⟩ := hc.signed f2 hrg hin
    have g1' : (near:ℤ) + 2 < T.height A.step - H := by exact_mod_cast hB.trans_lt g1
    have g2' : (near:ℤ) + 2 < H - T.floor A.step := by exact_mod_cast hB.trans_lt g2
    have hg := survivor_slots z (H := H) (near := near)
    rw [← hT, ← h1] at hg
    obtain ⟨y',hy'⟩ := hg (by omega) (by omega)
    obtain rfl : y' = y := Option.some.inj (hy'.mid.symm.trans hy)
    exact hy'
  · have hx : T.steps[A.step]?.map Prod.fst = some (T.steps[A.step].1) := by
      rw [List.getElem?_eq_getElem h1]; rfl
    have hr1 := hc.far (A.step+1) h1 (by simp only [Range, ite_true]; exact ⟨by omega,le_rfl⟩)
    obtain ⟨y',hy'⟩ := loss_slots hx hB hr0 (by exact_mod_cast hr1) hin h2
    refine ⟨Or.inr h,?_⟩
    rw [child_size z hT hx]
    obtain rfl : y' = y := Option.some.inj (hy'.mid.symm.trans hy)
    exact hy'

/-- The ring behind the target in the past. -/
theorem ring_view (hc : Cleared T H false A u₁ B) (hAe : A = T.aperture H true u₀)
    (hJ : 0 < (T.fillingAt A.step).1) (hnf : near ≤ far) (hfB : (far:ℝ) + 1 ≤ B) {ε : ℝ}
    (hgood : ∀ side runs, T.steps[A.step]?.map Prod.fst = some (.face side runs) →
      ∀ l : List ℕ, (l = runs ∨ l = runs.reverse) → ∀ x y : ℕ, x ≤ y → y ≤ l.length → y - x ≤ far + 1 →
        |((l.take y).sum : ℝ) - (l.take x).sum - (y-x : ℕ)| ≤ ε) :
    A.kind = .positive ∧
    (∃ s₁ s₂ : ℕ, Slots T A.step (T.fillingAt A.step).1 H near y s₁ s₂ ∧
      |(s₁:ℝ) - near| ≤ ε ∧ |(s₂:ℝ) - near| ≤ ε) ∧
    ∃ l m, T.seam A.step H = (l,m) ∧ far ≤ m ∧ m + far + 1 ≤ l.length ∧
      ∀ x y : ℕ, x ≤ y → y ≤ l.length → y - x ≤ far + 1 →
        |((l.take y).sum : ℝ) - (l.take x).sum - (y-x : ℕ)| ≤ ε := by
  obtain ⟨f1,f2,-,-⟩ := hc.past rfl
  have hnw : A.kind ≠ .initialWall := fun h => hA (Or.inr h)
  have f2' := f2 hnw
  have hr0 := hc.far A.step (by omega) (by
    simp only [Range, Bool.false_eq_true, ite_false]; exact ⟨le_rfl,by omega⟩)
  have hr1 := hc.far (A.step+1) (by omega) (by
    simp only [Range, Bool.false_eq_true, ite_false]; exact ⟨by omega,f2'⟩)
  have hin := hc.inside (A.step+1) (by
    simp only [Bool.false_eq_true, ite_false, hnw]; exact ⟨le_rfl,f2'⟩)
  have hcases := aperture_past_cases T (H := H) u₀
  rw [← hAe] at hcases
  rcases hcases with h | ⟨h,-⟩ | ⟨h,h1,h2,h3,-⟩
  · exact absurd (Or.inl h) hA
  · exact absurd (Or.inr h) hA
  have hx : T.steps[A.step]?.map Prod.fst = some (T.steps[A.step].1) := by
    rw [List.getElem?_eq_getElem (h1.trans_le h2)]; rfl
  obtain ⟨side,runs,l,m,hxe,hl,hseam,hm1,hm2,hsl⟩ := ring_slots hx hB hr0 (by exact_mod_cast hr1) h3
    (by exact_mod_cast hin)
  have hchunk := hgood side runs (hx.trans (congrArg some hxe)) l hl
  rw [child_size z hT hx] at hJ ⊢
  have hsum : 0 < l.sum := by
    rw [hxe] at hJ
    rcases hl with rfl | rfl
    · exact hJ
    · rw [List.sum_reverse]; exact hJ
  have hm3 : far + 1 < m := by exact_mod_cast hfB.trans_lt hm1
  have hm4 : far + 1 + m < l.length := by
    have : ((far:ℝ) + 1) + m < l.length := by linarith
    exact_mod_cast this
  have hS := hsl hsum
  have hyl : innerSlot l m = y := Option.some.inj (hS.mid.symm.trans hy)
  rw [hyl] at hS
  have hmono : Monotone fun i => (l.take i).sum := fun a b hab =>
    (List.take_sublist_take_left hab).sum_le_sum (fun _ _ => Nat.zero_le _)
  refine ⟨h, ⟨_,_,hS,?_,?_⟩, l, m, hseam, by omega, by omega, hchunk⟩
  · have := hchunk (m-near) m (by omega) (by omega) (by omega)
    rwa [show m - (m-near) = near by omega, ← Nat.cast_sub (hmono (by omega : m-near ≤ m))] at this
  · have := hchunk m (m+near) (by omega) (by omega) (by omega)
    rwa [show m + near - m = near by omega, ← Nat.cast_sub (hmono (by omega : m ≤ m+near))] at this

end Views

end CriticalFK.P580
