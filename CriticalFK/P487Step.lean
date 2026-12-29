import CriticalFK.P487Attach
import CriticalFK.P487Mirror
import CriticalFK.S09StatementsOccurrences

/-! One step of the peeling: the occurrences of the survivor and of a detached disk. -/
noncomputable section
open scoped Classical
namespace CriticalFK.P487
open S03 Function I01 S08 P160 S48 F14

theorem reroot_vertex {E E₀ : Filling} {i : ℕ} {r : DiskDart E.2 ≃ DiskDart E₀.2}
    (h : IsReroot E E₀ i r) (hp : 0 < E.1) : ∃ ρ : FillingVertex E → FillingVertex E₀,
      Injective ρ ∧ (∀ a, ρ (diskVertex E.2 a) = diskVertex E₀.2 (r a)) ∧
      ∀ m, ρ (boundaryVertex E.2 m) = boundaryVertex E₀.2 (m + i) := by
  obtain ⟨h1, h2, h3, -, h5⟩ := h
  obtain ⟨a₀, -⟩ := bd_exists E.2 hp 0
  obtain ⟨ρ, a1, -, a3⟩ := disk_lift E.2 (fun a => diskVertex E₀.2 (r a))
    (diskVertex E₀.2 (r a₀)) (fun a => by rw [h3, h2, vertex_step])
  have h6 : ∀ m < E.1, ρ (boundaryVertex E.2 m) = boundaryVertex E₀.2 (m + i) := by
    intro m hm
    obtain ⟨a, ha⟩ := bd_exists E.2 hp m
    have := h5 m hm
    rw [ha, boundary_mod] at this
    rw [← bd_vertex _ ha, ← bd_vertex _ this.symm]; exact a1 a
  refine ⟨ρ, ?_, a1, fun m => ?_⟩
  · intro v w hvw
    obtain ⟨a, rfl⟩ := (a3 v).resolve_left hp.ne'
    obtain ⟨b, rfl⟩ := (a3 w).resolve_left hp.ne'
    rw [a1, a1] at hvw
    have := vertex_factor E₀.2 (fun a => diskVertex E.2 (r.symm a)) (fun a => by
      obtain ⟨x, rfl⟩ := r.surjective a
      rw [← h2, ← h3, r.symm_apply_apply, r.symm_apply_apply, vertex_step]) hvw
    simpa only [r.symm_apply_apply] using this
  · rw [bv_mod E.2 (show m % E.1 = (m % E.1) % E.1 by simp), h6 _ (Nat.mod_lt _ hp)]
    refine bv_mod _ ?_
    rw [← h1]; simp

theorem bv_eq {p : ℕ} (D : Disk p) {i j : ℕ} (h : i = j ∨ i = j + p ∨ j = i + p ∨ i = j + 2 * p) :
    boundaryVertex D i = boundaryVertex D j := by
  rcases h with rfl | rfl | rfl | rfl
  · rfl
  · exact boundaryVertex_period D j
  · exact (boundaryVertex_period D i).symm
  · rw [show j + 2 * p = (j + p) + p by omega, boundaryVertex_period, boundaryVertex_period]

/-- The slot of an occurrence, between `1` and the perimeter. -/
def tslot (b : SideLengths) (o : Occurrence) : ℕ :=
  match o.side with | .left => b.left + 1 - o.height | .right => b.left + 2 + o.height

theorem bv_slot {T : Filling} {b : SideLengths} (hT : T.1 = b.perimeter) (o : Occurrence) :
    boundaryVertex T.2 (occSlot b o) = boundaryVertex T.2 (tslot b o) := by
  unfold occSlot tslot
  cases o.side
  · rfl
  · exact bv_mod _ (by simp [hT])

/-- What one step does to the occurrences. -/
structure StepFacts {T : Filling} (b : SideLengths) (a : Step) (c : SideLengths) (C E : Piece T)
    (ι : FillingVertex E.filling → FillingVertex T) : Prop where
  inj : Injective ι
  dart : ∀ x, ι (diskVertex E.filling.2 x) = diskVertex T.2 (E.dart x)
  stay : ∀ o o' : Occurrence, o.Valid b.left b.right → S09.nextOccurrence b a o = some o' →
    ι (boundaryVertex E.filling.2 (occSlot c o')) = boundaryVertex T.2 (occSlot b o)
  gone : ∀ o : Occurrence, o.Valid b.left b.right → S09.nextOccurrence b a o = none →
    ∀ v, ι v ≠ boundaryVertex T.2 (occSlot b o)
  detach : ∀ s j, a = .bridge s j → ∃ C' : Disk j,
    (∀ ε : ℝ, C' ∈ S09.pinchEvent j ε → C.filling.2 ∈ S09.pinchEvent C.filling.1 ε) ∧
    ∀ h k, b.get s - j ≤ h → h ≤ b.get s → b.get s - j ≤ k → k ≤ b.get s →
      (boundaryVertex T.2 (occSlot b ⟨s, h⟩) = boundaryVertex T.2 (occSlot b ⟨s, k⟩) ↔
        S09.boundaryEqual C' ((b.get s - h) % j) ((b.get s - k) % j))

variable {T : Filling} {b c : SideLengths} {C E : Piece T}

theorem bridge_left_facts {j : ℕ} (hT : T.1 = b.perimeter)
    (hc : lengthStep b (.bridge .left j) = some c) (h : Attach T (.bridge .left j) C E) :
    E.filling.1 = c.perimeter ∧ ∃ ι, StepFacts b (.bridge .left j) c C E ι := by
  obtain ⟨hj, E₀, r, e, hr, hper, hjn, hCd, hEd⟩ := h
  obtain ⟨hL, rfl⟩ := step_left hc
  simp only [SideLengths.perimeter] at hT ⊢
  have hE1 := hr.1
  have hq : E₀.1 = b.left + b.right - j := by omega
  refine ⟨by omega, ?_⟩
  obtain ⟨ρ, ρ1, ρ2, ρ3⟩ := reroot_vertex hr (by omega)
  obtain ⟨jA, jB, a1, a2, a3, a4, a5, a6, a7⟩ := bridge_join C.filling.2 E₀.2 T hper.symm e hjn
  simp only [newRoot, Nat.add_zero] at ρ3
  have hE' : E.filling.1 = SideLengths.perimeter ⟨b.left - j - 2, b.right⟩ := by
    simp only [SideLengths.perimeter]; omega
  have hB : ∀ t, j + 2 ≤ t → t ≤ j + 2 + E₀.1 →
      boundaryVertex T.2 t = jB (boundaryVertex E₀.2 (t - j - 2)) := by
    intro t h1 h2
    have := a7 (t - j - 2) (by omega)
    rwa [show C.filling.1 + 2 + (t - j - 2) = t by omega] at this
  have hA : ∀ t, 1 ≤ t → t ≤ j + 1 →
      boundaryVertex T.2 t = jA (boundaryVertex C.filling.2 (t - 1)) := by
    intro t h1 h2
    have := a6 (t - 1) (by omega)
    rwa [show t - 1 + 1 = t by omega] at this
  refine ⟨fun v => jB (ρ v), a2.comp ρ1, fun x => ?_, ?_, ?_, ?_⟩
  · rw [ρ2, a5, hEd]
  · rintro ⟨s, h⟩ o' ho hn
    rw [bv_slot hE', bv_slot (T := T) hT, ρ3]
    simp only [S09.nextOccurrence, bridgeOccurrence, bridgeTrack] at hn
    cases s with
    | right =>
      simp only [Occurrence.Valid, Option.some.injEq] at ho hn
      subst hn
      simp only [tslot]
      rw [hB _ (by omega) (by omega)]
      exact congrArg jB (bv_eq _ (by omega))
    | left =>
      simp only [Occurrence.Valid] at ho hn
      split_ifs at hn with h1 h2
      · obtain rfl := Option.some.inj hn
        simp only [tslot]
        rw [hB _ (by omega) (by omega)]
        exact congrArg jB (bv_eq _ (by omega))
      · obtain rfl := Option.some.inj hn
        simp only [tslot]
        rw [hB _ (by omega) (by omega)]
        exact congrArg jB (bv_eq _ (by omega))
  · rintro ⟨s, h⟩ ho hn v
    rw [bv_slot (T := T) hT]
    simp only [S09.nextOccurrence, bridgeOccurrence, bridgeTrack] at hn
    cases s with
    | right => simp at hn
    | left =>
      simp only [Occurrence.Valid] at ho hn
      split_ifs at hn with h1 h2
      simp only [tslot]
      rw [hA _ (by omega) (by omega)]
      exact fun h => a3 _ _ h.symm
  · intro s j' h1
    cases h1
    obtain ⟨⟨p, C₀⟩, Cd⟩ := C
    obtain rfl : p = j := hj
    refine ⟨C₀, fun _ h => h, fun h k h1 h2 h3 h4 => ?_⟩
    simp only [SideLengths.get] at h1 h2 h3 h4 ⊢
    rw [bv_slot (T := T) hT, bv_slot (T := T) hT, ← P182.boundaryEqual_mod, bd_equal]
    simp only [tslot]
    rw [hA _ (by omega) (by omega), hA _ (by omega) (by omega), a1.eq_iff,
      show b.left + 1 - h - 1 = b.left - h by omega, show b.left + 1 - k - 1 = b.left - k by omega]

theorem right_next (b : SideLengths) (j h : ℕ) : bridgeOccurrence b .right j ⟨.right, h⟩ =
    if h ≤ b.right - j - 2 then some ⟨.right, h⟩ else
      if h = b.right - j - 1 then some ⟨.left, b.left⟩ else none := by
  simp only [bridgeOccurrence, bridgeTrack, Side.other]
  split_ifs <;> rfl

theorem right_next_left (b : SideLengths) (j h : ℕ) :
    bridgeOccurrence b .right j ⟨.left, h⟩ = some ⟨.left, h⟩ := rfl

theorem bridge_right_facts {j : ℕ} (hT : T.1 = b.perimeter)
    (hc : lengthStep b (.bridge .right j) = some c) (h : Attach T (.bridge .right j) C E) :
    E.filling.1 = c.perimeter ∧ ∃ ι, StepFacts b (.bridge .right j) c C E ι := by
  obtain ⟨hj, E₀, r, e, hr, hper, hjn, hCd, hEd⟩ := h
  obtain ⟨hL, rfl⟩ := step_right hc
  simp only [SideLengths.perimeter] at hT ⊢
  have hE1 := hr.1
  have hq : E₀.1 = b.left + b.right - j := by omega
  refine ⟨by omega, ?_⟩
  obtain ⟨ρ, ρ1, ρ2, ρ3⟩ := reroot_vertex hr (by omega)
  obtain ⟨jA, jB, a1, a2, a3, a4, a5, a6, a7⟩ := bridge_join E₀.2 C.filling.2 T hper.symm e hjn
  simp only [newRoot] at ρ3
  have hE' : E.filling.1 = SideLengths.perimeter ⟨b.left, b.right - j - 2⟩ := by
    simp only [SideLengths.perimeter]; omega
  have hA : ∀ t, 1 ≤ t → t ≤ E₀.1 + 1 →
      boundaryVertex T.2 t = jA (boundaryVertex E₀.2 (t - 1)) := by
    intro t h1 h2
    have := a6 (t - 1) (by omega)
    rwa [show t - 1 + 1 = t by omega] at this
  have hB : ∀ t, E₀.1 + 2 ≤ t → t ≤ E₀.1 + 2 + j →
      boundaryVertex T.2 t = jB (boundaryVertex C.filling.2 (t - E₀.1 - 2)) := by
    intro t h1 h2
    have := a7 (t - E₀.1 - 2) (by omega)
    rwa [show E₀.1 + 2 + (t - E₀.1 - 2) = t by omega] at this
  refine ⟨fun v => jA (ρ v), a1.comp ρ1, fun x => ?_, ?_, ?_, ?_⟩
  · rw [ρ2, a4, hEd]
  · rintro ⟨s, h⟩ o' ho hn
    rw [bv_slot hE', bv_slot (T := T) hT, ρ3]
    simp only [S09.nextOccurrence] at hn
    cases s with
    | left =>
      simp only [Occurrence.Valid, right_next_left, Option.some.injEq] at ho hn
      subst hn
      simp only [tslot]
      rw [hA _ (by omega) (by omega)]
      exact congrArg jA (bv_eq _ (by omega))
    | right =>
      simp only [Occurrence.Valid, right_next] at ho hn
      split_ifs at hn with h1 h2
      · obtain rfl := Option.some.inj hn
        simp only [tslot]
        rw [hA _ (by omega) (by omega)]
        exact congrArg jA (bv_eq _ (by omega))
      · obtain rfl := Option.some.inj hn
        simp only [tslot]
        rw [hA _ (by omega) (by omega)]
        exact congrArg jA (bv_eq _ (by omega))
  · rintro ⟨s, h⟩ ho hn v
    rw [bv_slot (T := T) hT]
    simp only [S09.nextOccurrence] at hn
    cases s with
    | left => simp [right_next_left] at hn
    | right =>
      simp only [Occurrence.Valid, right_next] at ho hn
      split_ifs at hn with h1 h2
      simp only [tslot]
      rw [hB _ (by omega) (by omega)]
      exact a3 _ _
  · intro s j' h1
    cases h1
    obtain ⟨⟨p, C₀⟩, Cd⟩ := C
    obtain rfl : p = j := hj
    obtain ⟨C', hm, hpin⟩ := exists_reflect C₀ 0
    refine ⟨C', hpin, fun h k h1 h2 h3 h4 => ?_⟩
    simp only [SideLengths.get] at h1 h2 h3 h4 ⊢
    rw [bv_slot (T := T) hT, bv_slot (T := T) hT]
    simp only [tslot]
    rw [hB _ (by omega) (by omega), hB _ (by omega) (by omega), a2.eq_iff]
    rcases Nat.eq_zero_or_pos p with rfl | hp
    · obtain rfl : h = k := by omega
      exact iff_of_true rfl (S09.boundaryEqual_refl _ _)
    · rw [hm _ (Nat.mod_lt _ hp) _ (Nat.mod_lt _ hp), ← P182.boundaryEqual_mod, bd_equal]
      have key : ∀ h, b.right - p ≤ h → h ≤ b.right →
          boundaryVertex C₀ (b.left + 2 + h - E₀.1 - 2) =
            boundaryVertex C₀ (0 + p - (b.right - h) % p) := by
        intro h h1 h2
        rcases Nat.lt_or_ge (b.right - h) p with h3 | h3
        · rw [Nat.mod_eq_of_lt h3]; exact bv_eq _ (by omega)
        · rw [show b.right - h = p by omega, Nat.mod_self]; exact bv_eq _ (by omega)
      rw [key h h1 h2, key k h3 h4]

theorem face_facts {s : Side} {runs : List ℕ} (hT : T.1 = b.perimeter)
    (hc : lengthStep b (.face s runs) = some c) (h : Attach T (.face s runs) C E) :
    E.filling.1 = c.perimeter ∧ ∃ ι, StepFacts b (.face s runs) c C E ι := by
  obtain ⟨hn0, hC, E₀, r, e, hr, hper, hjn, hCd, hEd⟩ := h
  obtain ⟨hL, hc'⟩ := step_face hc
  have hT' := hT
  simp only [SideLengths.perimeter] at hT
  have hE1 := hr.1
  have hcp : c.perimeter = E₀.1 := by
    subst hc'
    cases s <;> simp only [SideLengths.perimeter, SideLengths.set, SideLengths.get] at hL ⊢ <;> omega
  refine ⟨hE1.trans hcp.symm, ?_⟩
  obtain ⟨ρ, ρ1, ρ2, ρ3⟩ := reroot_vertex hr (by omega)
  have H := run_RW C.filling.2 E₀.2 s (runs := runs) hn0 hC (by omega)
  obtain ⟨jE, a1, a2, a3⟩ := ring_join C.filling.2 E₀.2 _ H T (by rw [run_ct]; omega) (by omega) e hjn
  rw [run_ct] at a3
  refine ⟨fun v => jE (ρ v), a1.comp ρ1, fun x => ?_, ?_, ?_, ?_⟩
  · rw [ρ2, a2, hEd]
  · rintro ⟨t, h⟩ o' ho hn
    rw [bv_slot (hE1.trans hcp.symm), bv_slot (T := T) hT', ρ3]
    have hran : 1 ≤ tslot b ⟨t, h⟩ ∧ tslot b ⟨t, h⟩ ≤ T.1 := by
      cases t <;> simp only [Occurrence.Valid, tslot] at ho ⊢ <;> omega
    rw [a3 _ hran.1 hran.2]
    refine congrArg jE ?_
    subst hc'
    have hmod : s = .right → boundaryVertex E₀.2
        (tslot (b.set s (b.get s + runs.length - 2)) o' + newRoot E₀.1 (.face s runs)) =
        boundaryVertex E₀.2 (tslot (b.set s (b.get s + runs.length - 2)) o' +
          (runs.length + E₀.1 - 2)) := by
      rintro rfl
      refine bv_mod _ ?_
      change (_ + (runs.length + E₀.1 - 2) % E₀.1) % E₀.1 = _
      simp
    simp only [S09.nextOccurrence] at hn
    split_ifs at hn with h1
    · obtain ⟨h1, h2, h3⟩ := h1
      have h2 : t = s := h2
      have h3 : h = b.get s := h3
      subst h2
      obtain rfl := Option.some.inj hn
      cases t with
      | left =>
        simp only [newRoot, tslot, SideLengths.get, SideLengths.set, Side.other] at h3 hL ⊢
        exact bv_eq _ (by omega)
      | right =>
        rw [hmod rfl]
        simp only [tslot, SideLengths.get, SideLengths.set, Side.other] at h3 hL ⊢
        exact bv_eq _ (by omega)
    · obtain rfl := Option.some.inj hn
      cases s with
      | left =>
        cases t <;> simp only [Occurrence.Valid, newRoot, tslot, SideLengths.get, SideLengths.set,
          true_and, not_and, reduceCtorEq, false_and, and_false, not_false_eq_true] at ho hL h1 ⊢ <;>
          exact bv_eq _ (by omega)
      | right =>
        rw [hmod rfl]
        cases t <;> simp only [Occurrence.Valid, tslot, SideLengths.get, SideLengths.set,
          true_and, not_and, reduceCtorEq, false_and, and_false, not_false_eq_true] at ho hL h1 ⊢ <;>
          exact bv_eq _ (by omega)
  · intro o ho hn
    simp only [S09.nextOccurrence] at hn
    split_ifs at hn
  · intro s' j h1; cases h1

theorem step_facts {a : Step} (hT : T.1 = b.perimeter) (hc : lengthStep b a = some c)
    (h : Attach T a C E) : E.filling.1 = c.perimeter ∧ ∃ ι, StepFacts b a c C E ι := by
  rcases a with ⟨_ | _, j⟩ | ⟨s, runs⟩
  · exact bridge_left_facts hT hc h
  · exact bridge_right_facts hT hc h
  · exact face_facts hT hc h

#print axioms step_facts
end CriticalFK.P487
