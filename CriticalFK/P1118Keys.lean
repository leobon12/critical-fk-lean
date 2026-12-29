import CriticalFK.P872Geometry
import CriticalFK.P804Outline
import CriticalFK.I01DefsDiskQueries

/-! P1118: the seed coordinates which one retained disk reads. They are an injective function of
the local key, and disks without a common dart read different coordinates. Only the exact dart
incidences of the disk are used. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1118
open I01 S03 S08 S48 ST1 P84 P486 P490 P659

section one
variable {n : ℕ+} {M : Decorated n}

theorem exact_has_seam {D : EmbeddedDisk M} (hD : P872.Exact D) {a : DiskDart D.filling.2}
    {t : Flag n} (ha : D.dart a = .inl t) : D.dart (P804.diskSeam D.filling.2 a) = .inl (seam M t) := by
  have hc := (hD.2.1 a).2 ⟨t, ha⟩
  have hs : ¬ Slot D.filling.2 a := fun h => h.uncrossed hc
  have hn := hD.2.2 a hc
  rw [ha] at hn
  unfold P804.diskSeam
  split_ifs with h1
  · obtain ⟨u, hu⟩ := (hD.2.1 _).1 h1
    rw [hu] at hn
    rw [hu, P874.next_flag hn.symm]
  · obtain ⟨h3, h | h | h⟩ := P490.triangle hs
    · exact absurd h.2.1 h1
    · obtain ⟨u, hu⟩ := (hD.2.1 _).1 h.2.2
      have h4 := hD.2.2 _ h.2.2
      rw [h3, ha, hu] at h4
      rw [hu, P874.next_flag h4.symm, P70.seam_involutive M u]
    · exact absurd hc h.1

theorem exact_whole {D : EmbeddedDisk M} (hD : P872.Exact D) {a : DiskDart D.filling.2}
    {t u : Flag n} (ha : D.dart a = .inl t) (he : physicalLoopKey M t = physicalLoopKey M u) :
    ∃ b, D.dart b = .inl u := by
  apply (P804.component_invariant M (fun v => ∃ b, D.dart b = .inl v) ?_ ?_
    ((loopKey_iff M t u).1 he)).mp ⟨a, ha⟩
  · rintro v ⟨b, hb⟩
    exact ⟨diskFlip _ b, by rw [hD.1, hb]; rfl⟩
  · rintro v ⟨b, hb⟩
    exact ⟨_, exact_has_seam hD hb⟩
end one

theorem exact_transfer {n m : ℕ+} {M : Decorated n} {N : Decorated m}
    {D : EmbeddedDisk M} {E : EmbeddedDisk N}
    (h : D.filling = E.filling) (hD : P872.Exact D) (hE : P872.Exact E)
    {a : DiskDart D.filling.2} {t u : Flag n} {v : Flag m}
    (ha : D.dart a = .inl t) (hb : E.dart (h ▸ a) = .inl v)
    (he : comp M t = comp M u) :
    ∃ b w, D.dart b = .inl u ∧ E.dart (h ▸ b) = .inl w ∧ comp N v = comp N w := by
  rcases D with ⟨F,f,s,c⟩; rcases E with ⟨G,g,s',c'⟩
  dsimp only at h
  subst G
  let Q : Flag n → Prop := fun u =>
    ∃ b w, f b = .inl u ∧ g b = .inl w ∧ comp N v = comp N w
  apply (P804.component_invariant M Q ?_ ?_ he).mp ⟨a,v,ha,hb,rfl⟩
  · rintro u ⟨b,w,hf,hg,hw⟩
    refine ⟨diskFlip F.2 b,across N.1.val 1 w,?_,?_,?_⟩
    · exact (hD.1 b).trans (congrArg (tutteFlip M) hf)
    · exact (hE.1 b).trans (congrArg (tutteFlip N) hg)
    · exact hw.trans (P70.link_component N w).symm
  · rintro u ⟨b,w,hf,hg,hw⟩
    exact ⟨P804.diskSeam F.2 b,seam N w,exact_has_seam hD hf,exact_has_seam hE hg,
      hw.trans (P70.seam_component N w).symm⟩

theorem exact_loopMatch {n m : ℕ+} {M : Decorated n} {N : Decorated m}
    {D : EmbeddedDisk M} {E : EmbeddedDisk N}
    (h : D.filling = E.filling) (hD : P872.Exact D) (hE : P872.Exact E)
    (hiD : Function.Injective D.dart) (hiE : Function.Injective E.dart) :
    LoopMatch D E h := by
  rcases D with ⟨F,f,s,c⟩; rcases E with ⟨G,g,s',c'⟩
  dsimp only at h
  subst G
  intro a b t u v w ha hb hc hd
  rw [loopKey_iff,loopKey_iff]
  constructor
  · intro he
    obtain ⟨b',w',hb',hd',he'⟩ := exact_transfer
      (D := ⟨F,f,s,c⟩) (E := ⟨F,g,s',c'⟩) rfl hD hE ha hc he
    obtain rfl := hiD (hb'.trans hb.symm)
    obtain rfl := Sum.inl.inj (hd'.symm.trans hd)
    exact he'
  · intro he
    obtain ⟨b',u',hb',hd',he'⟩ := exact_transfer
      (D := ⟨F,g,s',c'⟩) (E := ⟨F,f,s,c⟩) rfl hE hD hc ha he
    obtain rfl := hiE (hb'.trans hd.symm)
    obtain rfl := Sum.inl.inj (hd'.symm.trans hb)
    exact he'

theorem located_exact {n : ℕ+} {M : Decorated n} {D : EmbeddedDisk M} (h : Located D) :
    P872.Exact D :=
  ⟨h.flip, h.cross, fun a ha => h.next a fun hs => hs.uncrossed ha⟩

theorem joined_exact {p : ℕ} {D : Disk p} {J : JoinedDisk p D} (h : joinedDisk D = some J) :
    J.Exact := by
  unfold joinedDisk at h
  split at h
  · rename_i hh
    cases h
    exact hh.choose_spec
  · cases h

theorem joined_injective {p : ℕ} {D : Disk p} (J : JoinedDisk p D) :
    Function.Injective J.interior.dart :=
  J.darts.symm.injective.comp (Sum.inl_injective.comp Sum.inl_injective)

/-- A disk with a cap has positive perimeter. -/
theorem joined_pos {p : ℕ} {D : Disk p} {J : JoinedDisk p D} (h : joinedDisk D = some J) :
    0 < p := by
  obtain ⟨-, -, -, -, i, -⟩ := joined_exact h
  have := i.isLt
  omega

section disk
variable {n : ℕ+} {M : Decorated n} (D : EmbeddedDisk M) (J : JoinedDisk D.filling.1 D.filling.2)

/-- The coordinate of the common tape which a transported local key reads. -/
def moved (q : SeedKey) : Option SeedKey :=
  if q.1 = 0 ∧ q.2.1 = [] then
    if q.2.2 = physicalLoopKey (representative J.sample.1) J.anchor then none
    else (translatedLoop D J q.2.2).map fun l => (0,[],l)
  else if q.1 = 1 ∨ q.1 = 2 then
    (translatedBirth D J q.2.1).map fun b => (q.1,b,q.2.2)
  else none

/-- The private coordinate of a local key which is not transported. -/
def spare (q : SeedKey) : SeedKey :=
  (5,[Encodable.encode D.key,q.1.val,Encodable.encode q.2.1],q.2.2)

def diskIndex (q : SeedKey) : SeedKey := (moved D J q).getD (spare D q)

theorem seeds_index {k : ℕ} (x : FiniteSample k)
    (D : EmbeddedDisk (representative x.1.1)) (J : JoinedDisk D.filling.1 D.filling.2)
    (q : SeedKey) : localizedDiskSeeds x D J q = x.2 (diskIndex D J q) := by
  unfold localizedDiskSeeds diskIndex moved
  dsimp only
  split_ifs
  · rfl
  · cases translatedLoop D J q.2.2 <;> rfl
  · cases translatedBirth D J q.2.1 <;> rfl
  · rfl

variable {D J}

theorem moved_local {q v : SeedKey} (h : moved D J q = some v) :
    localKeys (translatedLoop D J) (translatedBirth D J) q = some v := by
  unfold moved at h
  unfold localKeys
  split_ifs at h ⊢ <;> exact h

theorem moved_channel {q v : SeedKey} (h : moved D J q = some v) : v.1 ≠ 5 := by
  rcases localKeys_cases (moved_local h) with ⟨i,j,-,rfl,-⟩ | ⟨c,a,b,j,hc,-,rfl,-⟩
  · change (0 : Fin 6) ≠ 5; decide
  · rcases hc with rfl | rfl
    · change (1 : Fin 6) ≠ 5; decide
    · change (2 : Fin 6) ≠ 5; decide

/-- Local occurrences of the disk itself. -/
def inside (J : JoinedDisk D.filling.1 D.filling.2) : Set ℕ :=
  range fun a => sideNumber (J.interior.dart a)

theorem occurrence_some {φ : ℕ → ℕ}
    (hφ : ∀ a, φ (sideNumber (J.interior.dart a)) = sideNumber (D.dart a)) {k v : ℕ}
    (h : translatedOccurrence D J k = some v) : k ∈ inside J ∧ v = φ k := by
  unfold translatedOccurrence at h
  split at h
  · rename_i hh
    have h1 := hφ hh.choose
    rw [hh.choose_spec] at h1
    exact ⟨hh, (Option.some.inj h).symm.trans h1.symm⟩
  · cases h

theorem birth_map {φ : ℕ → ℕ}
    (hφ : ∀ a, φ (sideNumber (J.interior.dart a)) = sideNumber (D.dart a)) {l v : List ℕ}
    (h : translatedBirth D J l = some v) : birthMap φ D.blue (inside J) l = some v := by
  rcases l with - | ⟨c, - | ⟨a, l⟩⟩
  · simp [translatedBirth] at h
  · simp [translatedBirth] at h
  · by_cases hc : c ≤ 1 ∧ a = 0 ∧ l ≠ [] ∧ l.Pairwise (· ≤ ·)
    swap
    · simp only [translatedBirth, ite_eq_right hc] at h
      cases h
    simp only [translatedBirth, ite_eq_left hc] at h
    obtain ⟨bs, hb, hv⟩ := Option.bind_eq_some_iff.mp h
    have key : ∀ (l bs : List ℕ), l.mapM (translatedOccurrence D J) = some bs →
        bs = l.map φ ∧ ∀ i ∈ l, i ∈ inside J := by
      intro l
      induction l with
      | nil => intro bs h; simp at h; simp [h]
      | cons i l ih =>
        intro bs h
        rw [List.mapM_cons] at h
        obtain ⟨y, hy, h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨ys, hys, h⟩ := Option.bind_eq_some_iff.mp h
        cases Option.some.inj h
        obtain ⟨h1, h2⟩ := occurrence_some hφ hy
        obtain ⟨h3, h4⟩ := ih ys hys
        exact ⟨by rw [h2, h3]; rfl, by simpa using ⟨h1, h4⟩⟩
    obtain ⟨h1, h2⟩ := key l bs hb
    simp only [birthMap, ite_eq_left (show c ≤ 1 ∧ a = 0 ∧ l ≠ [] ∧ l.Pairwise (· ≤ ·) ∧
      ∀ i ∈ l, i ∈ inside J from ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2, h2⟩)]
    rw [← hv, h1]
    rfl

/-- What is needed of a retained disk. -/
structure Fit (D : EmbeddedDisk M) : Prop where
  exact : P872.Exact D
  injective : Function.Injective D.dart

theorem Fit.names (hD : Fit D) : ∃ φ : Equiv.Perm ℕ,
    ∀ a, φ (sideNumber (J.interior.dart a)) = sideNumber (D.dart a) :=
  occurrence_permutation J.interior.dart D.dart (joined_injective J) hD.injective

theorem moved_injective (hD : Fit D) (hJ : J.Exact) {a b v : SeedKey}
    (ha : moved D J a = some v) (hb : moved D J b = some v) : a = b := by
  obtain ⟨φ, hφ⟩ := hD.names (J := J)
  refine localKeys_injective ?_ ?_ (moved_local ha) (moved_local hb)
  · intro i j v hi hj
    exact translatedLoop_injective D J (exact_loopMatch (D := J.interior) (E := D) rfl (located_exact (cap_located hJ))
      hD.exact (joined_injective J) hD.injective) hi hj
  · intro a b v ha hb
    exact birthMap_injective φ.injective _ _ (birth_map hφ ha) (birth_map hφ hb)

theorem spare_injective {a b : SeedKey} (h : spare D a = spare D b) : a = b := by
  simp only [spare, Prod.mk.injEq, List.cons.injEq, true_and, and_true,
    Encodable.encode_inj, Fin.val_inj] at h
  exact Prod.ext h.1.1 (Prod.ext h.1.2 h.2)

theorem diskIndex_injective (hD : Fit D) (hJ : J.Exact) : Function.Injective (diskIndex D J) := by
  intro a b h
  unfold diskIndex at h
  cases ha : moved D J a with
  | none =>
    cases hb : moved D J b with
    | none => rw [ha, hb] at h; exact spare_injective h
    | some w =>
      rw [ha, hb] at h
      exact absurd (congrArg Prod.fst h).symm (moved_channel hb)
  | some v =>
    cases hb : moved D J b with
    | none =>
      rw [ha, hb] at h
      exact absurd (congrArg Prod.fst h) (moved_channel ha)
    | some w =>
      rw [ha, hb] at h
      obtain rfl : v = w := h
      exact moved_injective hD hJ ha hb

theorem key_ne {E : EmbeddedDisk M} (hp : 0 < D.filling.1) (hq : 0 < E.filling.1)
    (hs : Disjoint (range D.dart) (range E.dart)) : D.key ≠ E.key := by
  intro h
  simp only [EmbeddedDisk.key, Nat.ne_of_gt hp, Nat.ne_of_gt hq, ite_false, List.cons.injEq,
    true_and] at h
  have hm : ∀ i, i ∈ D.boundary ↔ i ∈ E.boundary := fun i => by
    rw [← (List.mergeSort_perm D.boundary (· ≤ ·)).mem_iff, h.2,
      (List.mergeSort_perm E.boundary (· ≤ ·)).mem_iff]
  obtain ⟨i, hi⟩ := List.exists_mem_of_length_pos
    (show 0 < D.boundary.length by rw [P656.boundary_length]; exact hp)
  obtain ⟨-, -, d, -, hd⟩ := (P656.boundary_mem D).mp hi
  obtain ⟨-, -, e, -, he⟩ := (P656.boundary_mem E).mp ((hm i).mp hi)
  exact Set.disjoint_left.mp hs ⟨d, rfl⟩ ⟨e, P656.sideNumber_injective (he.trans hd.symm)⟩

theorem moved_separate {E : EmbeddedDisk M} {K : JoinedDisk E.filling.1 E.filling.2}
    (hD : Fit D) (hE : Fit E) (hs : Disjoint (range D.dart) (range E.dart)) {a b v : SeedKey}
    (ha : moved D J a = some v) (hb : moved E K b = some v) : False := by
  obtain ⟨φ, hφ⟩ := hD.names (J := J)
  obtain ⟨ψ, hψ⟩ := hE.names (J := K)
  refine localKeys_separate ?_ ?_ (moved_local ha) (moved_local hb)
  · intro i j v hi hj
    obtain ⟨a, t, u, -, -, hu, he⟩ := translatedLoop_some hi
    obtain ⟨b, t', u', -, -, hu', he'⟩ := translatedLoop_some hj
    obtain ⟨a', ha'⟩ := exact_whole hD.exact hu (he.trans he'.symm)
    exact Set.disjoint_left.mp hs ⟨a', ha'⟩ ⟨b, hu'⟩
  · intro a b v ha hb
    apply birthMap_separate (φ := φ) (ψ := ψ) ?_ (birth_map hφ ha) (birth_map hψ hb)
    rintro i ⟨d, rfl⟩ j ⟨d', rfl⟩ he
    rw [hφ, hψ] at he
    exact Set.disjoint_left.mp hs ⟨d, rfl⟩ ⟨d', (P656.sideNumber_injective he).symm⟩

theorem diskIndex_separate {E : EmbeddedDisk M} {K : JoinedDisk E.filling.1 E.filling.2}
    (hD : Fit D) (hE : Fit E) (hp : 0 < D.filling.1) (hq : 0 < E.filling.1)
    (hs : Disjoint (range D.dart) (range E.dart)) (a b : SeedKey) :
    diskIndex D J a ≠ diskIndex E K b := by
  intro h
  unfold diskIndex at h
  cases ha : moved D J a with
  | none =>
    cases hb : moved E K b with
    | none =>
      rw [ha, hb] at h
      simp only [Option.getD_none, spare, Prod.mk.injEq, List.cons.injEq,
        Encodable.encode_inj] at h
      exact key_ne hp hq hs h.2.1.1
    | some w =>
      rw [ha, hb] at h
      exact absurd (congrArg Prod.fst h).symm (moved_channel hb)
  | some v =>
    cases hb : moved E K b with
    | none =>
      rw [ha, hb] at h
      exact absurd (congrArg Prod.fst h) (moved_channel ha)
    | some w =>
      rw [ha, hb] at h
      obtain rfl : v = w := h
      exact moved_separate hD hE hs ha hb

/-- A key of a disk never has the five entries of a rank key. -/
theorem diskIndex_rank (a : SeedKey) (l₁ l₂ l₃ l₄ l₅ j : ℕ) :
    diskIndex D J a ≠ (5,[l₁,l₂,l₃,l₄,l₅],j) := by
  intro h
  unfold diskIndex at h
  cases ha : moved D J a with
  | none => rw [ha] at h; simp [spare] at h
  | some v =>
    rw [ha] at h
    exact moved_channel ha (congrArg Prod.fst h)

end disk

#print axioms diskIndex_injective
#print axioms diskIndex_separate
end CriticalFK.P1118
