import CriticalFK.P911Data
import CriticalFK.P911Cap
import CriticalFK.P910Regular

/-! P911: nearness passes from the frame of the source-rooted filling to the frame of the original filling of a caller. -/
noncomputable section
open Set Filter Topology Metric MeasureTheory
open scoped Classical
namespace CriticalFK.P911
open S48 I01 S03

theorem turn_label {y : LoopDisk} (hy : RegularDisk y) (u θ : ℝ) : (turn u y).label θ = y.label (u + θ) :=
  P114.label_add one_pos hy.2.1 (by simpa [S04.boundaryCircle] using hy.1) u θ

/-- The disk itself in its own frame. -/
theorem sits_self (hcap : S48.CapSphere) {D : S08.Filling} (F : Frame D) {ε : ℝ} (hε : 0 < ε) :
    Sits ε F (id : DiskDart D.2 → DiskDart D.2) id (([] : List ℕ) ≠ []) where
  emb := ⟨Function.injective_id, fun _ => rfl, fun _ => Iff.rfl, fun _ _ => rfl⟩
  near β q hq := by
    obtain ⟨v, hv, rfl⟩ := P492.frame_dart_closed hcap F β hq
    exact ⟨v, hv, by rw [id, dist_self]; exact hε⟩
  top _ _ h := h
  rim h := (h rfl).elim

variable {E E₀ : S08.Filling} {s : ℕ} {r : DiskDart E.2 ≃ DiskDart E₀.2}

theorem sits_turn (hr : IsReroot E E₀ s r) {ε : ℝ} {C : S08.Filling} {H : Frame E} {F : Frame E₀} {g : DiskDart C.2 → DiskDart E.2}
    {view : ℂ → ℂ} {deep : Prop} (S : Sits ε H g view deep)
    (h1 : ∀ a, F.place '' dartCell F.cap (r a) = H.place '' dartCell H.cap a)
    (h2 : ∀ a t, AtBase F.cap (r a) t → Small ε F t ∨ ∃ t', AtBase H.cap a t' ∧ (Small ε H t' → Small ε F t)) :
    Sits ε F (r ∘ g) view deep where
  emb := S.emb.comp (P491.reroot_embedding hr)
  near β q hq := S.near β q (by rwa [← h1])
  top h β hβ := (P490.reroot_slot hr).2 (S.top h β hβ)
  rim h β hβ t ht := by
    rcases h2 _ t ht with h3 | ⟨t', h3, h4⟩
    · exact h3
    · exact h4 (S.rim h β hβ t' h3)

theorem loops_turn {ε : ℝ} {K : Set (Set ℂ)} {D : S08.Filling} {F : Frame D} {y y' : LoopDisk} (h1 : y'.1.1 = y.1.1) (h2 : y'.2 = y.2)
    (h : LoopsNear ε K F y) : LoopsNear ε K F y' := by
  obtain ⟨⟨a, b⟩, c⟩ := y
  obtain ⟨⟨a', b'⟩, c'⟩ := y'
  dsimp only at h1 h2
  subst h1; subst h2
  exact h

/-- The frame of the original filling, with everything which is needed. -/
theorem fine_turn (hr : IsReroot E E₀ s r) {J : JoinedDisk E₀.1 E₀.2} (h : J.Exact) (hk : 0 < E₀.1)
    {H : Frame E} (hH : H.cap = turnCap hr hk J) :
    ∃ F : Frame E₀, F.cap = J ∧ (∀ ε K, FlagsNear ε K H → FlagsNear ε K F) ∧
      (∀ ε K y, LoopsNear ε K H y → LoopsNear ε K F y) ∧
      (∀ ε (C : S08.Filling) (g : DiskDart C.2 → DiskDart E.2) view deep, Sits ε H g view deep → Sits ε F (r ∘ g) view deep) ∧
      ∀ ε y, BoundaryNear ε H y → ∀ i b t, ringFlag F.cap ((i + s) % E₀.1) b = some t → i < E₀.1 → ∀ p,
        F.place (spot F.cap t p) ∈ closedDisc → dist (F.place (spot F.cap t p)) (OnePoint.some (y.label (i / E₀.1))) < ε := by
  obtain ⟨cap, exact, place, tour, spec, seam, outer⟩ := H
  dsimp only at hH
  subst hH
  have hE : (E.1 : ℝ) = E₀.1 := by rw [hr.1]
  refine ⟨⟨J, h, place, tour, spec, ?_, ?_⟩, rfl, fun ε K h => h, ?_, ?_, ?_⟩
  · rw [← turnCap_loop hr hk J h]; exact seam
  · rw [← turnCap_red hr hk J h]; exact outer
  · rintro ε K y ⟨A, B, e, h3, h4, h5, h6⟩
    have hl := turnCap_loop hr hk J h
    refine ⟨A, B, e, ?_, ?_, ?_, h6⟩
    · exact fun hh => h3 (by rw [hl]; exact hh)
    · intro i
      have := h4 i
      rw [hE] at this
      exact this
    · exact fun i hi hi' => h5 i hi (by rw [hl]; exact hi')
  · intro ε C g view deep S
    refine sits_turn hr S (fun a => ?_) fun a t ht => .inr ⟨t, ht, fun h => h⟩
    change place '' dartCell J (r a) = place '' dartCell (turnCap hr hk J) a
    rw [turnCap_cell]
  · intro ε y hb i b t ht hi p hp
    have h1 := hb i b t (by rw [turnCap_ring hr hk J i b (hr.1 ▸ hi)]; exact ht) p hp
    rw [hE] at h1
    exact h1

/-- **Transport.** `y'` is `y` with another root, at the distance `m`, and the source sits near `m`. -/
theorem space_turn (hr : IsReroot E E₀ s r) {J : JoinedDisk E₀.1 E₀.2} (h : J.Exact) (hk : 0 < E₀.1)
    {H : Frame E} (hH : H.cap = turnCap hr hk J) {y y' : LoopDisk} {ε δ m : ℝ} {K : Set (Set ℂ)} (hε : 0 < ε)
    (hδ : ∀ a b, |a - b| < δ → dist (OnePoint.some (y.label a) : ST3.Sphere) (OnePoint.some (y.label b)) < ε / 2)
    (space : SpatialNear (ε / 2) K H y) (h1 : y'.1.1 = y.1.1) (h2 : y'.2 = y.2) (hl : ∀ θ, y'.label θ = y.label (θ - m))
    (hs : |(s : ℝ) / E₀.1 - m| < δ) :
    ∃ F : Frame E₀, F.cap = J ∧ SpatialNear ε K F y' ∧
      ∀ ε (C : S08.Filling) (g : DiskDart C.2 → DiskDart E.2) view deep, Sits ε H g view deep → Sits ε F (r ∘ g) view deep := by
  obtain ⟨F, hF, f1, f2, f3, f4⟩ := fine_turn hr h hk hH
  refine ⟨F, hF, ⟨?_, ?_, ?_⟩, f3⟩
  · intro i b t ht p hp
    have hi : i < E₀.1 := by
      by_contra hn
      simp [ringFlag, hn] at ht
    -- the slot of `E` which is the slot `i`
    obtain ⟨j, hj, q, hq⟩ : ∃ j < E₀.1, ∃ q : ℕ, j + s = i + E₀.1 * q := by
      refine ⟨(i + (E₀.1 - s % E₀.1)) % E₀.1, Nat.mod_lt _ hk, ?_⟩
      have h3 := Nat.mod_lt s hk
      have h4 : ((i + (E₀.1 - s % E₀.1)) % E₀.1 + s) % E₀.1 = i := by
        rw [Nat.mod_add_mod, show i + (E₀.1 - s % E₀.1) + s = i + E₀.1 * (s / E₀.1 + 1) by
          have h5 := Nat.div_add_mod s E₀.1
          rw [Nat.mul_add]; omega, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi]
      have h5 := Nat.div_add_mod ((i + (E₀.1 - s % E₀.1)) % E₀.1 + s) E₀.1
      rw [h4] at h5
      exact ⟨_, h5.symm.trans (Nat.add_comm _ _)⟩
    have h3 := f4 (ε / 2) y space.1 j b t (by rw [hq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi]; exact ht) hj p hp
    have hk' : (0:ℝ) < E₀.1 := by exact_mod_cast hk
    have h4 : (i:ℝ) / E₀.1 - m = ((j:ℝ) / E₀.1 + (s / E₀.1 - m)) + ((-(q:ℤ) : ℤ) : ℝ) := by
      have : (j:ℝ) + s = i + E₀.1 * q := by exact_mod_cast hq
      push_cast
      field_simp
      linarith
    have h5 := hδ ((j:ℝ) / E₀.1) ((j:ℝ) / E₀.1 + (s / E₀.1 - m)) (by
      rw [show (j:ℝ) / E₀.1 - ((j:ℝ) / E₀.1 + (s / E₀.1 - m)) = -(s / E₀.1 - m) by ring, abs_neg]; exact hs)
    rw [hl, h4, P482.label_perZ]
    exact (dist_triangle _ _ _).trans_lt ((add_lt_add h3 h5).trans_eq (add_halves ε))
  · exact f1 ε K (P492.spatialNear_mono (half_le_self hε.le) space).2.1
  · exact loops_turn h1 h2 (f2 ε K y (P492.spatialNear_mono (half_le_self hε.le) space).2.2)

/-! The source of a caller. -/

/-- The slot which belongs to the source number of a caller. -/
def Sourced {k : ℕ} (x : FiniteSample k) (c : FanCaller (ST1.representative x.1.1)) : Prop :=
  (c.fresh = true → c.sourceIndex = ((cyclicSlot c.disk.filling.1 (sourceSeed x.2 c.disk.key)).map Fin.val).getD 0) ∧
  (c.fresh = false → c.sourceIndex = 0)

theorem slot_near {p : ℕ} (hp : 0 < p) {u : ℝ} (h0 : 0 ≤ u) (h1 : u < 1) :
    |((((cyclicSlot p u).map Fin.val).getD 0 : ℕ) : ℝ) / p - u| ≤ 1 / p := by
  have hp' : (0:ℝ) < p := by exact_mod_cast hp
  have h2 : ⌊u * p⌋₊ < p := (Nat.floor_lt (by positivity)).2 (by nlinarith)
  have h3 : ((cyclicSlot p u).map Fin.val).getD 0 = ⌊u * p⌋₊ := by
    simp [cyclicSlot, hp, Nat.mod_eq_of_lt h2]
  rw [h3, show ((⌊u * p⌋₊ : ℕ) : ℝ) / p - u = (⌊u * p⌋₊ - u * p) / p by field_simp, abs_div, abs_of_pos hp']
  refine div_le_div_of_nonneg_right (abs_le.2 ⟨?_, ?_⟩) hp'.le
  · linarith [Nat.lt_floor_add_one (u * p)]
  · linarith [Nat.floor_le (show 0 ≤ u * p by positivity)]

theorem sourced_fresh {k : ℕ} (x : FiniteSample k) (D b) : Sourced x (freshCaller x D b) :=
  ⟨fun _ => rfl, fun h => by simp [freshCaller] at h⟩

theorem sourced_detached {k : ℕ} (x : FiniteSample k) (c : FanCaller (ST1.representative x.1.1)) (ev) :
    Sourced x (detachedCaller x c ev) := by
  unfold detachedCaller
  split
  · exact sourced_fresh ..
  · dsimp only
    split_ifs
    · exact sourced_fresh ..
    · exact ⟨fun h => by simp at h, fun _ => rfl⟩

theorem sourced_start {D : S08.Filling} (J : JoinedDisk D.1 D.2) (u : Seeds) (w) : Sourced (seeded J u) (startCaller J u w) := by
  cases w with
  | none => exact sourced_fresh ..
  | some w => exact ⟨fun h => by simp [startCaller] at h, fun _ => rfl⟩

#print axioms space_turn
#print axioms slot_near
end CriticalFK.P911
