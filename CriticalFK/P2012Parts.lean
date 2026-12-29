import CriticalFK.P2012Stage

/-! P2012, transfer: the parts of the near and far pieces, the limit sets of the gate, and small lemmas on `Tends`, `Away`, `Spread`. -/
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped Classical BigOperators ENNReal NNReal
namespace CriticalFK.P2012
open I01 P579 P1491

section Finite
variable (red : Bool) (e : PassageCase) (r P : ℝ) (y : TargetedSample) (J : JoinedDisk y.main.1 y.main.2)

/-- Near pieces of the main trunk: trunk and detached disks in the gap, and the bands at the two inner cuts. -/
def nearCore : Set (ST1.FlagSphere (ST1.representative J.sample.1).1.val) :=
  let Z := passagePieces red e r P y J
  Z.mainGap ∪ Z.gapOffspring ∪ Z.innerFrontierBands
/-- Far pieces of the main trunk: trunk and detached disks outside the outer cuts, the slots at the disk in use, and the first slot of the whole disk. -/
def farCore : Set (ST1.FlagSphere (ST1.representative J.sample.1).1.val) :=
  let Z := passagePieces red e r P y J
  Z.mainOuter ∪ Z.outerOffspringExceptJ ∪ Z.retainedPinch ∪ ((drawnMain red y J).state 0).slotTrace 0
/-- The state whose frontier carries the seam: the first one for an initial wall, the one behind the disk in use for a gain. -/
def seamState : ℕ := if e.kind = .initialWall then 0 else (y.aperture e r).step + 1
/-- The edges of this state at labels in the distance `S` from the label of the base. -/
def seam (S : Set ℝ) : Set (ST1.FlagSphere (ST1.representative J.sample.1).1.val) :=
  (drawnMain red y J).frontier (seamState e r y) {L | |((L - y.trace.label y.base e.half.coordinate : ℤ) : ℝ)| ∈ S}
end Finite

section Limit
variable (e : PassageCase) (τ : ℚ) (s : ℝ) (X : S48.StepData) (g₀ g₁ : ℝ)
/-- The far set, the near pieces, the bands. -/
def farSet (m : ℝ) : Set ℂ := outer X (T₁ e τ s) (T₂ e τ s) (low e τ s X) (high e τ s X) (mid τ s X) (half e) g₀ g₁ m
def nearSet : Set ℂ := mix X (fun a => Icc (inn₁ e τ s X a) (inn₂ e τ s X a)) (JN X (S₁ e τ s) (S₂ e τ s)) ∪
  ⋃ a, (band X (mid τ s X) (vv e s) a (inn₁ e τ s X a) ∪ band X (mid τ s X) (vv e s) a (inn₂ e τ s X a))
/-- The points of the gate within `l` of the label, and beyond. -/
def arcSet (l : ℝ) : Set ℂ := ⋃ a, S09.branchPoint X.branch a '' {r | Arc X.branch (mid τ s X) (half e) g₀ g₁ l a r}
def offSet (l : ℝ) : Set ℂ := ⋃ a, S09.branchPoint X.branch a '' {r | r ∈ Icc 0 (en X.branch a) ∧ Gate (half e) g₀ g₁ a r ∧ l ≤ |ht X.branch a r - mid τ s X a|}
end Limit

section Tend
variable {X : ℕ → Type*} {Y : Type*} [PseudoMetricSpace Y] {A B : ∀ n, Set (X n)} {h : ∀ n, X n → Y} {Q Q' : Set Y}

theorem tends_mono (H : Tends A h Q) (hA : ∀ᶠ n in atTop, B n ⊆ A n) (hQ : Q ⊆ Q') : Tends B h Q' := fun ε hε => by
  filter_upwards [H ε hε, hA] with n h1 h2 p hp
  obtain ⟨u, hu, h3⟩ := h1 p (h2 hp); exact ⟨u, hQ hu, h3⟩

theorem tends_union (H : Tends A h Q) (H' : Tends B h Q) : Tends (fun n => A n ∪ B n) h Q := fun ε hε => by
  filter_upwards [H ε hε, H' ε hε] with n h1 h2 p hp using hp.elim (h1 p) (h2 p)

theorem tends_empty (hA : ∀ n, A n = ∅) : Tends A h Q := fun _ _ => .of_forall fun n p hp => absurd (hA n ▸ hp) (notMem_empty p)

theorem away_of [T2Space Y] (H : Tends A h Q) (hQ : IsCompact Q) (hQ' : IsCompact Q') (hd : Disjoint Q Q') : Away A h Q' := by
  obtain ⟨a, ha, h1⟩ := far_apart hQ hQ' hd
  refine ⟨a/2, half_pos ha, (H (a/2) (half_pos ha)).mono fun n h2 p hp u hu => ?_⟩
  obtain ⟨v, hv, h3⟩ := h2 p hp
  linarith [h1 v hv u hu, dist_triangle_left v u (h n p)]

theorem spread_mono (H : Spread A h) (hA : ∀ n, A n ⊆ B n) : Spread B h := by
  obtain ⟨ε, hε, h1⟩ := H
  exact ⟨ε, hε, h1.mono fun n ⟨p, hp, q, hq, h2⟩ => ⟨p, hA n hp, q, hA n hq, h2⟩⟩
end Tend

theorem outer_anti {X : S48.StepData} {t₁ t₂ : ℝ≥0} {lo hi z : S07.Side → ℝ} {P : Option (S07.Side × Bool)} {g₀ g₁ m m' : ℝ} (hm : m ≤ m') :
    outer X t₁ t₂ lo hi z P g₀ g₁ m' ⊆ outer X t₁ t₂ lo hi z P g₀ g₁ m :=
  union_subset_union_left _ (iUnion_mono fun _ => image_mono fun _ hr => ⟨hr.1, fun h => hm.trans (hr.2 h)⟩)

section Stage
variable {red : Bool} {d : ℕ} {e : PassageCase} {ρ : ℕ → ℝ} {w : ℕ → PalmSample × TargetedSample}
  {J : ∀ n, JoinedDisk (w n).2.main.1 (w n).2.main.2} {h : ∀ n, ST1.FlagSphere (ST1.representative (J n).sample.1).1.val → ST1.Sphere}
  {τ : ℚ} {s : ℝ} {X : S48.StepData} {view : ℂ → ST1.Sphere} {σ : ℕ → ℕ → ℕ} {g₀ g₁ : ℝ}

/-- The gate lies outside of the window, so its places off the label are far places. -/
theorem off_far (S : Stage red d e ρ w J h τ s X view σ) (C : Cut e τ s X) {y : ℕ → TargetedSample} {ρ' : ℕ → ℝ} (D : Gated e τ s X y ρ' σ g₀ g₁) (l : ℝ) :
    offSet e τ s X g₀ g₁ l ⊆ farSet e τ s X g₀ g₁ l := by
  refine subset_union_of_subset_left (iUnion_mono fun a => image_mono ?_) _
  rintro r ⟨h1, h2, h3⟩
  have w := C.win.bounds S.traced.geometry.2.2.1 a
  refine ⟨⟨h1, ?_⟩, fun _ => h3⟩
  obtain ⟨⟨b, hb⟩, h2⟩ := h2
  cases b
  · obtain ⟨-, k2, k3, -⟩ := D.past a hb
    rw [uIcc_of_le k2.le] at h2; exact .inl (h2.2.trans k3)
  · obtain ⟨-, k2, k3, -⟩ := D.future a hb
    rw [uIcc_of_ge k2.le] at h2; exact .inr (k3.trans h2.1)

/-- The disk in use is large: its perimeter is the height of the gate. -/
theorem used_large (S : Stage red d e ρ w J h τ s X view σ) (D : Gated e τ s X (fun n => (w n).2) ρ σ g₀ g₁) (hh : e.hasHelper = true) :
    ∀ᶠ n in atTop, 2 * (e.regime.D : ℝ) * unitPerimeter (ρ n) ≤ (usedDisk red e (ρ n) (w n).2 (J n)).filling.1 := by
  obtain ⟨j, c, hc, hσ, u1, u2⟩ := D.used hh
  have hs := S.traced.size_pos
  have hb := S.traced.geometry.2.2.1
  obtain ⟨v0, v1⟩ := S.nums
  have hD : 0 < DD e s := by linarith
  have hk : half e = some (sideOf e.half.coordinate, e.half.forward) := by
    have h0 : e.kind ≠ .none := fun h0 => by simp [PassageCase.hasHelper, h0] at hh
    unfold half; rw [ite_eq_right h0]
  obtain ⟨t1, t2⟩ := P142.height_tips (a := sideOf e.half.coordinate) hb.1 hc.2.jump.2.1
  have hc20 : 20 * DD e s ≤ c.perimeter := by
    rw [hc.2.per]
    unfold S07.sideJump
    cases hf : e.half.forward
    · obtain ⟨e0, e1⟩ := u1 hf
      obtain ⟨-, -, k3, k4, k5, -⟩ := D.past _ (hf ▸ hk)
      have := k5 g₁ ⟨le_rfl, k3⟩
      rw [e0, ht, t1] at k4; rw [e1, ht, t2] at this
      exact le_abs.2 (.inl (by linarith))
    · obtain ⟨e1, e0⟩ := u2 hf
      obtain ⟨-, -, k3, k4, k5, -⟩ := D.future _ (hf ▸ hk)
      have := k5 g₁ ⟨k3, le_rfl⟩
      rw [e0, ht, t2] at k4; rw [e1, ht, t1] at this
      exact le_abs.2 (.inr (by linarith))
  have hU := unit_tendsto S.clock
  filter_upwards [S.traced.jump j c hc.1 (DD e s) hD, S.traced.size.eventually_const_lt (half_lt_self hs), hU.eventually_gt_atTop 0,
    (S.traced.per_tendsto S.clock).eventually_gt_atTop 0] with n h1 h2 h3 h4
  have h5 := (abs_lt.1 h1.2.2.1).1
  have h6 : 4 * DD e s ≤ (((drawnMain red (w n).2 (J n)).child (σ j n)).filling.1 : ℝ) / (drawnMain red (w n).2 (J n)).trace.perimeter := by linarith
  rw [le_div_iff₀ h4] at h6
  rw [lt_div_iff₀ h3] at h2
  have e1 : (e.regime.D : ℝ) = DD e s * s := by unfold DD; field_simp
  have h7 : 2 * (e.regime.D : ℝ) * unitPerimeter (ρ n) ≤ 4 * DD e s * (drawnMain red (w n).2 (J n)).trace.perimeter := by
    rw [e1]; nlinarith
  refine h7.trans (h6.trans_eq ?_)
  rw [hσ]; rfl
end Stage

end CriticalFK.P2012
