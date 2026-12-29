import CriticalFK.P1291Local
import CriticalFK.P659SideSeeds
import CriticalFK.P661Caller
import CriticalFK.I01DefsActualCharts
import CriticalFK.P1342Joined

/-! P1340: the root path of a fresh caller in a located disk is the root path of the fresh caller
of the capped disk with the localized seeds. -/
noncomputable section
open Set
open scoped Classical NNReal
namespace CriticalFK.P1340
open I01 S03 S08 S48 P656 P659

section seeds
variable {n : ℕ+} {M : ST1.Decorated n} {D : EmbeddedDisk M} {J : JoinedDisk D.filling.1 D.filling.2}

theorem occurrence_get {φ : ℕ → ℕ}
    (hφ : ∀ a, φ (sideNumber (J.interior.dart a)) = sideNumber (D.dart a)) {k : ℕ}
    (hk : k ∈ P1118.inside J) : translatedOccurrence D J k = some (φ k) := by
  have h : ∃ a, sideNumber (J.interior.dart a) = k := hk
  unfold translatedOccurrence
  rw [dite_eq_left h, ← hφ, h.choose_spec]

/-- The converse of `P1118.birth_map`. -/
theorem birth_get {φ : ℕ → ℕ}
    (hφ : ∀ a, φ (sideNumber (J.interior.dart a)) = sideNumber (D.dart a)) {l v : List ℕ}
    (h : birthMap φ D.blue (P1118.inside J) l = some v) : translatedBirth D J l = some v := by
  obtain ⟨c, bs, rfl, hc, hne, hp, hin, rfl⟩ := birthMap_some h
  have key : ∀ l : List ℕ, (∀ i ∈ l, i ∈ P1118.inside J) →
      l.mapM (translatedOccurrence D J) = some (l.map φ) := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons i l ih =>
      intro hl
      rw [List.mapM_cons, occurrence_get hφ (hl i (by simp)),
        ih fun j hj => hl j (by simp [hj])]
      rfl
  unfold translatedBirth
  dsimp only
  rw [ite_eq_left ⟨hc, rfl, hne, hp⟩, key bs hin]
  rfl
end seeds

/-- The capped disk with the localized seeds: loops, sources and targets of the original map. -/
theorem capped_marked {k : ℕ} (x : FiniteSample k) {D : EmbeddedDisk (ST1.representative x.1.1)}
    (hD : Located D) (hi : Function.Injective D.dart) {J : JoinedDisk D.filling.1 D.filling.2}
    (hJ : joinedDisk D.filling.2 = some J) :
    ∃ S : Across x (J.sample, localizedDiskSeeds x D J),
      Marked S (!D.blue) ∧ DiskRel S.rel D J.interior := by
  have hJ' := P1118.joined_exact hJ
  have hfit : P1118.Fit D := ⟨P1118.located_exact hD, hi⟩
  obtain ⟨φ, hφ⟩ := hfit.names (J := J)
  let A : SideData D := ⟨J, hJ', hD, hi, φ, hφ,
    P1118.exact_loopMatch (D := J.interior) (E := D) rfl
      (P1118.located_exact (cap_located hJ')) hfit.exact (P1118.joined_injective J) hi⟩
  have hu : ∀ q v, localKeys A.loopsMap A.births q = some v → localizedDiskSeeds x D J q = x.2 v := by
    intro q v h
    rcases localKeys_cases h with ⟨i, j, rfl, rfl, hl⟩ | ⟨c, a, b, j, hc, rfl, rfl, hb⟩
    · have hl : translatedLoop D J i = some j := hl
      obtain ⟨a, t, u, ha, rfl, -, -⟩ := translatedLoop_some hl
      exact P563.localizedDiskSeeds_physical x D J _ _ (P1291.cap_off hJ ha) hl
    · have hb : translatedBirth D J a = some b := birth_get hφ hb
      rcases hc with rfl | rfl <;> simp [localizedDiskSeeds, hb]
  exact ⟨A.across _ hu, A.marked _ hu, rfl, fun a => ⟨a, rfl, rfl⟩⟩

/-- Related callers have the same side path. -/
theorem related_path {k l : ℕ} {x : FiniteSample k} {y : FiniteSample l} {S : Across x y}
    {twist : Bool} {c : FanCaller (ST1.representative x.1.1)}
    {d : FanCaller (ST1.representative y.1.1)} (h : CallerRel S twist c d) (hv : CallerValid c)
    (hv' : CallerValid d) (hc : Located c.disk) (hd : Located d.disk) (P : ℝ) :
    callerPath x c P = callerPath y d P := by
  rw [P661.callerPath_eq, P661.callerPath_eq]
  congr 1
  funext i
  have h1 := P661.callerSides_run x c i
  rw [h.steps hv hv' hc hd, ← h.split hv hv', P661.callerSides_run y d i] at h1
  exact (Option.some.inj h1).symm

theorem step_const (δ : ℝ≥0) (v : EuclideanSpace ℝ (Fin 2)) (s : ℝ≥0) :
    GMCTilings.stepPath δ (fun _ => v) s = v := by
  unfold GMCTilings.stepPath
  split_ifs <;> rfl

theorem rootPath_const (s : ℝ≥0) : stepWordPath 0 [] s - stepWordPath 0 [] 0 = 0 := by
  unfold stepWordPath
  simp only [List.take_nil, List.map_nil, List.sum_nil, step_const, sub_self]

/-- A fresh caller of a disk of perimeter zero does not move. -/
theorem zero_path {k : ℕ} (x : FiniteSample k) {c : FanCaller (ST1.representative x.1.1)}
    (hv : CallerValid c) (hp : c.disk.filling.1 = 0) (P : ℝ) (s : ℝ≥0) :
    callerPath x c P s - callerPath x c P 0 = 0 := by
  have ht : callerTrace x c = [] := by simp [callerTrace, target_zero hv hp]
  have h : P661.callerSides x c = fun _ => callerSplit x c := by
    funext i
    simp [P661.callerSides, ht]
  rw [P661.callerPath_eq, h]
  unfold P661.sidesPath
  simp only [step_const, sub_self]

/-- **Query zero and a fresh caller** have the same root increments. -/
theorem fresh_root {k : ℕ} (x : FiniteSample k) {D : EmbeddedDisk (ST1.representative x.1.1)}
    (hD : Located D) (hi : Function.Injective D.dart) (sgn : Bool) (P unit : ℝ) (u : Seeds)
    (hu : ∀ J, joinedDisk D.filling.2 = some J → u = localizedDiskSeeds x D J) (s : ℝ≥0) :
    rootPath (diskFreshTree D.filling.2 u P unit) s - rootPath (diskFreshTree D.filling.2 u P unit) 0 =
      callerPath x (freshCaller x D sgn) P s - callerPath x (freshCaller x D sgn) P 0 := by
  have hv := fresh_valid (x := x) D hi sgn
  cases hj : joinedDisk D.filling.2 with
  | none =>
    have hp : D.filling.1 = 0 := by
      by_contra hn
      obtain ⟨J, hJ, -⟩ := P1342.joined_exists _ (Nat.pos_of_ne_zero hn) D.filling.2
      rw [hj] at hJ
      cases hJ
    rw [zero_path x hv hp]
    simp only [diskFreshTree, hj]
    exact rootPath_const s
  | some J =>
    obtain rfl := hu J hj
    obtain ⟨S, hM, hS⟩ := capped_marked x hD hi hj
    have hb : J.interior.blue = (!D.blue ^^ D.blue) := by
      change true = _
      cases D.blue <;> rfl
    have hrel := fresh_related hM hS hb sgn
    have he : callerPath (J.sample, localizedDiskSeeds x D J)
        (freshCaller (J.sample, localizedDiskSeeds x D J) J.interior true) P =
          callerPath x (freshCaller x D sgn) P :=
      (related_path hrel hv (fresh_valid _ (P1118.joined_injective J) _) hD
        (cap_located (P1118.joined_exact hj)) P).symm
    rw [← he]
    simp only [diskFreshTree, hj]
    rfl

#print axioms fresh_root
end CriticalFK.P1340
