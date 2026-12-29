import CriticalFK.P659Located
import CriticalFK.P84Labels
import CriticalFK.P70ColorUniqueness
import CriticalFK.I01DefsLocalReadouts

/-! P2127: a disk which is drawn in two maps with the same filling and the same colour. Every crossed dart is a flag; its half, the side of its base, the other flag of its triangle
and the base of its triangle are read from the filling and the colour alone. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2127
open I01 S03 P490 P656 P659

/-- The other crossed dart of the triangle of a crossed dart. -/
def twin (F : S08.Filling) (a : DiskDart F.2) : DiskDart F.2 := if diskCrossed F.2 (diskNext F.2 a) then diskNext F.2 a else diskNext F.2 (diskNext F.2 a)
/-- The base of the triangle of a crossed dart. -/
def base (F : S08.Filling) (a : DiskDart F.2) : DiskDart F.2 := if diskCrossed F.2 (diskNext F.2 a) then diskNext F.2 (diskNext F.2 a) else diskNext F.2 a

section one
variable {n : ℕ+} {M : ST1.Decorated n} {D : EmbeddedDisk M}

theorem around (h : Located D) {a : DiskDart D.filling.2} {t : ST1.Flag n} (ha : D.dart a = .inl t) :
    D.dart (twin D.filling a) = .inl (seam M t) ∧ D.dart (base D.filling a) = .inr (triangleOf M t) := by
  have h0 : ¬ Slot D.filling.2 a := fun hs => hs.uncrossed ((h.cross a).2 ⟨t, ha⟩)
  have h1 := h.next a h0
  have h2 := h.next (diskNext D.filling.2 a) fun hs => h0 (slot_of_next hs)
  rw [ha] at h1
  by_cases hf : P70.firstFlag M t
  · rw [P70.tutteNext_first M t hf] at h1
    have hc : diskCrossed D.filling.2 (diskNext D.filling.2 a) := (h.cross _).2 ⟨_, h1⟩
    rw [h1, P70.tutteNext_second M _ (fun h' => (P70.firstFlag_seam M t).1 h' hf), P70.triangleOf_seam] at h2
    simp only [twin, base, hc, ite_true]
    exact ⟨h1, h2⟩
  · rw [P70.tutteNext_second M t hf] at h1
    have hc : ¬ diskCrossed D.filling.2 (diskNext D.filling.2 a) := fun hc => by
      obtain ⟨u, hu⟩ := (h.cross _).1 hc
      rw [h1] at hu; cases hu
    have h3 : tutteNext M (.inr (triangleOf M t)) = .inl (seam M t) := congrArg Sum.inl (P70.triangleFlag_of_second M t hf)
    rw [h1, h3] at h2
    simp only [twin, base, hc, ite_false]
    exact ⟨h2, h1⟩
end one

section two
variable {n m : ℕ+} {M : ST1.Decorated n} {N : ST1.Decorated m} {F : S08.Filling} {b : Bool}
  {d : DiskDart F.2 → TutteSide M} {d' : DiskDart F.2 → TutteSide N} {u : ST1.Flag n} {u' : ST1.Flag m}

theorem coloring {p : ℕ} {T : PositiveDisk p} {d : DiskDart (.inr T : Disk p) → TutteSide M} (h : Placed (⟨⟨p, .inr T⟩, d, u, b⟩ : EmbeddedDisk M)) :
    IsColoring (ST1.representative T.2.val) fun a => P70.sideColor M (d a) := by
  rw [P84.coloring_iff]
  refine ⟨fun x => (h.color.next x).symm, fun x => ?_⟩
  have h1 : P70.sideColor M (d (ST1.edgeFlip T.1 x)) = P70.sideColor M (tutteFlip M (d x)) := congrArg (P70.sideColor M) (h.flip x)
  dsimp only
  rw [h1]
  exact (h.cross x).trans (P70.sideColor_flip M _).symm

/-- **Same filling, same colour of the rim: same colours of all darts.** -/
theorem hue (h : Placed (⟨F, d, u, b⟩ : EmbeddedDisk M)) (h' : Placed (⟨F, d', u', b⟩ : EmbeddedDisk N)) (a : DiskDart F.2) :
    P70.sideColor M (d a) = P70.sideColor N (d' a) := by
  obtain ⟨p, T | T⟩ := F
  · exact a.elim0
  · have h0 : Slot (.inr T : Disk p) (ST1.root T.1) := ⟨0, rfl⟩
    exact congrFun (P70.coloring_unique _ (coloring h) (coloring h') ((h.rim _ h0).trans (h'.rim _ h0).symm)) a

/-- The half of a flag, and whether its base joins two vertices. -/
theorem half (h : Located (⟨F, d, u, b⟩ : EmbeddedDisk M)) (h' : Located (⟨F, d', u', b⟩ : EmbeddedDisk N)) {a : DiskDart F.2} {t t'}
    (ha : d a = .inl t) (ha' : d' a = .inl t') : t.2 = t'.2 ∧ (t.1.1 ∈ M.2 ↔ t'.1.1 ∈ N.2) := by
  constructor
  · have h1 := hue h.toPlaced h'.toPlaced a
    rw [ha, ha'] at h1
    exact Bool.not_inj h1
  · have h1 := hue h.toPlaced h'.toPlaced (base F a)
    have h2 : d (base F a) = .inr (triangleOf M t) := (around h ha).2
    have h3 : d' (base F a) = .inr (triangleOf N t') := (around h' ha').2
    rw [h2, h3, P84.base_color, P84.base_color] at h1
    exact decide_eq_decide.1 h1

theorem crossed_iff (h : Placed (⟨F, d, u, b⟩ : EmbeddedDisk M)) (h' : Placed (⟨F, d', u', b⟩ : EmbeddedDisk N)) (a : DiskDart F.2) :
    (∃ t, d a = .inl t) ↔ ∃ t, d' a = .inl t := (h.cross a).symm.trans (h'.cross a)
end two

/-- The dart at a place of the list of sides. -/
def spotDart (F : S08.Filling) (n : ℕ) (b : Bool) : Option (DiskDart F.2) :=
  ((diskDarts F.2)[n]?.bind fun a => if diskCrossed F.2 a then some a else none).map fun a => if b then twin F a else a

/-- The dart at a place of the rim. -/
def rimDart (F : S08.Filling) (n : ℕ) : Option (DiskDart F.2) := if n < F.1 then boundaryDart F.2 n else none

theorem rimDart_isSome (F : S08.Filling) (n : ℕ) : (∃ r, rimDart F n = some r) ↔ n < F.1 := by
  unfold rimDart
  split_ifs with h
  · exact ⟨fun _ => h, fun _ => P487.bd_exists F.2 (by omega) n⟩
  · simp [h]

section flag
variable {n : ℕ+} {M : ST1.Decorated n} {D : EmbeddedDisk M}

theorem spot_flag (h : Located D) (i : ℕ) (b : Bool) (t : ST1.Flag n) :
    ((D.sides[i]?.bind crossedFlag).map fun t => if b then seam M t else t) = some t ↔ ∃ a, spotDart D.filling i b = some a ∧ D.dart a = .inl t := by
  unfold EmbeddedDisk.sides spotDart
  rw [List.getElem?_map]
  cases (diskDarts D.filling.2)[i]? with
  | none => simp
  | some a =>
    simp only [Option.map_some, Option.bind_some]
    by_cases hc : diskCrossed D.filling.2 a
    · obtain ⟨u, hu⟩ := (h.cross a).1 hc
      have h1 := (around h hu).1
      cases b <;> simp [hc, hu, h1, crossedFlag]
    · have : crossedFlag (D.dart a) = none := by
        cases hd : D.dart a with
        | inl u => exact absurd ((h.cross a).2 ⟨u, hd⟩) hc
        | inr q => rfl
      simp [hc, this]

theorem rim_label (i v : ℕ) : D.boundary[i]? = some v ↔ ∃ r, rimDart D.filling i = some r ∧ sideNumber (D.dart r) = v := by
  unfold rimDart
  split_ifs with h
  · obtain ⟨r, hr⟩ := P487.bd_exists D.filling.2 (by omega) i
    rw [boundary_get_eq D h hr, hr]; simp
  · rw [List.getElem?_eq_none (by rw [boundary_length]; omega)]; simp

theorem spot_crossed (h : Located D) {i : ℕ} {b : Bool} {a} (ha : spotDart D.filling i b = some a) : ∃ t, D.dart a = .inl t := by
  unfold spotDart at ha
  obtain ⟨a₀, h1, rfl⟩ := Option.map_eq_some_iff.1 ha
  obtain ⟨a₁, -, h2⟩ := Option.bind_eq_some_iff.1 h1
  split_ifs at h2 with hc
  obtain rfl := Option.some.inj h2
  obtain ⟨u, hu⟩ := (h.cross a₁).1 hc
  cases b
  · exact ⟨u, hu⟩
  · exact ⟨_, (around h hu).1⟩
end flag
end CriticalFK.P2127
#print axioms CriticalFK.P2127.hue
#print axioms CriticalFK.P2127.spot_flag
