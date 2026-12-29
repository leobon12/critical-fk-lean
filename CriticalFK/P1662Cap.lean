import CriticalFK.P1662Zone
import CriticalFK.P1662Fresh
import CriticalFK.P957Match
import CriticalFK.P843
import CriticalFK.P967Query

/-! P1662: start callers with a fixed target list, and the comparison of a child with the start caller of its cap. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal
namespace CriticalFK.P1662
open I01 S03 S08 S48 P490 P656 P657 P659 F14 P842 P957

/-- The target list of one birth is replaced. -/
def put (key : List ℕ) (r : ℕ → ℝ) (u : Seeds) : Seeds := fun q => if q.1 = 2 ∧ q.2.1 = key then r q.2.2 else u q

theorem put_target (key : List ℕ) (r : ℕ → ℝ) (u : Seeds) (j : ℕ) : targetSeed (put key r u) key j = r j := by
  simp [targetSeed,put]

theorem put_other {key : List ℕ} (r : ℕ → ℝ) (u : Seeds) {q : SeedKey} (h : q.2.1 ≠ key) : put key r u q = u q := by
  simp [put,h]

theorem put_low (key : List ℕ) (r : ℕ → ℝ) (u : Seeds) {q : SeedKey} (h : q.1 ≠ 2) : put key r u q = u q := by
  simp [put,h]

theorem put_dense {key : List ℕ} {r : ℕ → ℝ} {u : Seeds} (hr : DenseList r) (hu : DenseSeeds u) :
    DenseSeeds (put key r u) := by
  intro key' p i
  by_cases h : key' = key
  · subst h
    simpa only [put_target] using hr p i
  · have h1 : targetSeed (put key r u) key' = targetSeed u key' := funext fun j => put_other r u h
    rw [h1]; exact hu key' p i

/-- A caller at the rim, with source slot `s`, rim read from slot `ρ`, and the slots of `Z` eligible. -/
def start {D : Filling} (J : JoinedDisk D.1 D.2) (ρ s : ℕ) (Z : Set ℕ) : FanCaller (ST1.representative J.sample.1) :=
  ⟨J.interior,J.interior.key,J.interior.boundary.rotate ρ,
    J.interior.boundary.filter fun v => J.interior.boundary.idxOf v ∈ Z,s,false,false⟩

variable {D : Filling} {J : JoinedDisk D.1 D.2}

theorem bd_length (J : JoinedDisk D.1 D.2) : J.interior.boundary.length = D.1 := boundary_length J.interior
theorem bd_nodup (J : JoinedDisk D.1 D.2) : J.interior.boundary.Nodup := boundary_nodup _ (cap_injective J)

theorem mem_start {ρ s : ℕ} {Z : Set ℕ} {v : ℕ} : v ∈ (start J ρ s Z).eligible ↔
    v ∈ J.interior.boundary ∧ J.interior.boundary.idxOf v ∈ Z := by simp [start]

theorem start_sub {ρ s : ℕ} {Z : Set ℕ} : ∀ t ∈ (start J ρ s Z).eligible, t ∈ (start J ρ s Z).originalRim :=
  fun _ ht => List.mem_rotate.2 (mem_start.1 ht).1

theorem start_valid {ρ s : ℕ} {Z : Set ℕ} (u : Seeds) (hs : s < D.1 ∨ D.1 = 0) :
    CallerValid (x := seeded J u) (start J ρ s Z) :=
  ⟨cap_injective J,fun _ ht => (mem_start.1 ht).1,hs⟩

/-- The slot named by entry `j`, for every caller which reads the list of the root. -/
theorem start_at (hD : 0 < D.1) {ρ : ℕ} (r : ℕ → ℝ) (u : Seeds) {c : FanCaller (ST1.representative J.sample.1)}
    (hk : c.poolKey = J.interior.key) (hr : c.originalRim = J.interior.boundary.rotate ρ) (j : ℕ) :
    c.targetAt (seeded J (put J.interior.key r u)) j = J.interior.boundary[named D.1 ρ r j]? := by
  have hl : c.originalRim.length = D.1 := by rw [hr,List.length_rotate,bd_length]
  refine (targetAt_slot (seeded J (put J.interior.key r u)) c (by rw [hl]; exact hD) j).trans ?_
  rw [hl,hr,hk]
  change (J.interior.boundary.rotate ρ)[slot D.1 (targetSeed (put J.interior.key r u) J.interior.key j)]? = _
  rw [put_target,List.getElem?_rotate (by rw [bd_length]; exact slot_lt hD _),bd_length]
  rfl

theorem named_lt {k ρ : ℕ} (hk : 0 < k) (r : ℕ → ℝ) (j : ℕ) : named k ρ r j < k := Nat.mod_lt _ hk

theorem named_get (hD : 0 < D.1) (ρ : ℕ) (r : ℕ → ℝ) (j : ℕ) : ∃ v ∈ J.interior.boundary,
    J.interior.boundary[named D.1 ρ r j]? = some v ∧ J.interior.boundary.idxOf v = named D.1 ρ r j := by
  have h : named D.1 ρ r j < J.interior.boundary.length := by rw [bd_length]; exact named_lt hD _ _
  exact ⟨_,List.getElem_mem h,List.getElem?_eq_getElem h,(bd_nodup J).idxOf_getElem _ h⟩

theorem entry_labels {n : ℕ} {x : FiniteSample n} {e : FanCaller (ST1.representative x.1.1)} {rim B L : List ℕ}
    {ρ : ℕ} {Z : Set ℕ} {r : ℕ → ℝ} (hnd : rim.Nodup) (hD : 0 < rim.length)
    (hat : ∀ j, e.targetAt x j = rim[named rim.length ρ r j]?)
    (hmem : ∀ t, t ∈ e.eligible ↔ t ∈ rim ∧ rim.idxOf t ∈ Z ∧ t ∈ B) (hL : L = B.map (lab rim))
    (hr : DenseList r) (hLk : Labels rim.length L) (hn : (zone L Z).Nonempty) (m : ℕ) :
    ∃ t, entry x e m = some t ∧ B[ent rim.length ρ Z r L m]? = some t := by
  have hgood : (fun j => ∃ t, e.targetAt x j = some t ∧ t ∈ e.eligible) = Good rim.length ρ Z r L := by
    funext j
    apply propext
    have h : named rim.length ρ r j < rim.length := named_lt hD _ _
    have h1 := List.getElem?_eq_getElem h
    have h2 := hnd.idxOf_getElem _ h
    have hw := List.getElem_mem h
    rw [hat j]
    generalize rim[named rim.length ρ r j] = w at h1 h2 hw
    rw [h1]
    simp only [Option.some.injEq,exists_eq_left']
    rw [hmem,h2]
    refine ⟨fun ⟨_,h3,h4⟩ => ⟨h3,?_⟩,fun ⟨h3,h4⟩ => ⟨hw,h3,?_⟩⟩
    · rw [hL]; exact List.mem_map.2 ⟨w,h4,lab_eq.2 ⟨h1,h2⟩⟩
    · rw [hL] at h4
      obtain ⟨w',hw',h5⟩ := List.mem_map.1 h4
      rwa [Option.some.inj (h1.symm.trans (lab_eq.1 h5).1)]
  have h1 := (ent_get (ρ := ρ) hr hLk hn m).2
  have h3 (i : ℕ) : L[i]? = (B[i]?).map (lab rim) := by rw [hL,List.getElem?_map]
  rw [h3,Option.map_eq_some_iff] at h1
  obtain ⟨t,ht,h2⟩ := h1
  refine ⟨t,?_,ht⟩
  unfold entry
  rw [hgood,hat]
  exact (lab_eq.1 h2).1

theorem entry_cap {n : ℕ} {x : FiniteSample n} {d : FanCaller (ST1.representative x.1.1)} {B : List ℕ} {W : Set ℕ}
    {r : ℕ → ℝ} (hnd : B.Nodup) (hB : 0 < B.length) (hat : ∀ j, d.targetAt x j = B[slot B.length (r j)]?)
    (hmem : ∀ t, t ∈ d.eligible ↔ t ∈ B ∧ B.idxOf t ∈ W) (m : ℕ) :
    entry x d m = B[slot B.length (r (Nat.nth (fun j => slot B.length (r j) ∈ W) m))]? := by
  have h4 : (fun j => ∃ t, d.targetAt x j = some t ∧ t ∈ d.eligible) = fun j => slot B.length (r j) ∈ W := by
    funext j
    apply propext
    have h : slot B.length (r j) < B.length := slot_lt hB _
    rw [hat j,List.getElem?_eq_getElem h]
    simp only [Option.some.injEq,exists_eq_left']
    rw [hmem,hnd.idxOf_getElem _ h]
    exact and_iff_right (List.getElem_mem h)
  unfold entry
  rw [h4,hat]

theorem zone_iff {rim B L el : List ℕ} {Z : Set ℕ} (hL : L = B.map (lab rim))
    (hmem : ∀ t, t ∈ el ↔ t ∈ rim ∧ rim.idxOf t ∈ Z ∧ t ∈ B) {i t : ℕ} (ht : B[i]? = some t) :
    i ∈ zone L Z ↔ t ∈ el := by
  have hi : L[i]? = some (lab rim t) := by rw [hL,List.getElem?_map,ht]; rfl
  rw [hmem]
  constructor
  · rintro ⟨q,hq,h⟩
    rw [hi] at h
    obtain ⟨h1,h2⟩ := lab_eq.1 (Option.some.inj h)
    exact ⟨List.mem_of_getElem? h1,h2 ▸ hq,List.mem_of_getElem? ht⟩
  · rintro ⟨h1,h2,-⟩
    exact ⟨_,h2,by rw [hi,lab,ite_eq_left h1]⟩

/-- **A child which keeps the list of the root.** -/
theorem match_kept {n : ℕ} {x : FiniteSample n} {rim : List ℕ} (hnd : rim.Nodup) (hD : 0 < rim.length) {ρ : ℕ} {Z : Set ℕ}
    {r : ℕ → ℝ} (hr : DenseList r) (hx : DenseSeeds x.2) {E : EmbeddedDisk (ST1.representative x.1.1)}
    {e : FanCaller (ST1.representative x.1.1)} (A : SideData E) (heE : e.disk = E)
    (hv : CallerValid e) (hat : ∀ j, e.targetAt x j = rim[named rim.length ρ r j]?)
    (hrim : ∀ t ∈ e.eligible, t ∈ e.originalRim) (hf : e.fresh = false)
    (hne : e.eligible ≠ []) (hned : e.eligible.Nodup)
    (hmem : ∀ t, t ∈ e.eligible ↔ t ∈ rim ∧ rim.idxOf t ∈ Z ∧ t ∈ E.boundary)
    {L : List ℕ} (hL : L = E.boundary.map (lab rim)) {v : Seeds} (hdv : DenseSeeds v)
    (hc : Copies A (put A.cap.interior.key (listOf rim.length ρ Z r L) v)) :
    SeedMatch x (seeded A.cap (put A.cap.interior.key (listOf rim.length ρ Z r L) v)) e
      (start A.cap 0 e.sourceIndex (zone L Z)) A.names := by
  have hnE : E.boundary.Nodup := boundary_nodup _ A.injective
  have hrb : E.boundary = A.cap.interior.boundary.map A.names := root_boundary A
  have hLk : Labels rim.length L := by rw [hL]; exact labels_map hnE
  have hBl : A.cap.interior.boundary.length = E.filling.1 := bd_length A.cap
  have hlen : L.length = A.cap.interior.boundary.length := by rw [hL,List.length_map,boundary_length,hBl]
  have hzone {i t : ℕ} (ht : E.boundary[i]? = some t) := zone_iff hL hmem ht
  obtain ⟨t₀,ht₀⟩ := List.exists_mem_of_ne_nil _ hne
  have hp : 0 < E.filling.1 := by
    rw [← boundary_length]
    exact List.length_pos_of_mem ((hmem t₀).1 ht₀).2.2
  have hn : (zone L Z).Nonempty := ⟨_,(hzone (List.getElem?_idxOf ((hmem t₀).1 ht₀).2.2)).2 ht₀⟩
  have hsv : e.sourceIndex < E.filling.1 ∨ E.filling.1 = 0 := heE ▸ hv.2.2
  refine match_of hc hp hx (put_dense (listOf_dense _ _ _ _ _) hdv) hv
    (start_valid _ hsv) heE rfl hne hrim start_sub rfl hf ?_ ?_
  · apply (List.perm_ext_iff_of_nodup hned (((bd_nodup A.cap).filter _).map A.names.injective)).2
    intro t
    constructor
    · intro ht
      have ht2 := ((hmem t).1 ht).2.2
      rw [hrb] at ht2
      obtain ⟨t',h1,rfl⟩ := List.mem_map.1 ht2
      have h5 : E.boundary[A.cap.interior.boundary.idxOf t']? = some (A.names t') := by
        rw [hrb,List.getElem?_map,List.getElem?_idxOf h1]; rfl
      exact List.mem_map.2 ⟨t',(mem_start (ρ := 0) (s := e.sourceIndex)).2 ⟨h1,(hzone h5).2 ht⟩,rfl⟩
    · intro ht
      obtain ⟨t',h1,rfl⟩ := List.mem_map.1 ht
      obtain ⟨h1,h2⟩ := (mem_start (ρ := 0) (s := e.sourceIndex)).1 h1
      refine (hzone ?_).1 h2
      rw [hrb,List.getElem?_map,List.getElem?_idxOf h1]; rfl
  · intro m
    obtain ⟨t,h1,h2⟩ := entry_labels hnd hD hat hmem hL hr hLk hn m
    have h3 (j : ℕ) : (start A.cap 0 e.sourceIndex (zone L Z)).targetAt
        (seeded A.cap (put A.cap.interior.key (listOf rim.length ρ Z r L) v)) j =
          A.cap.interior.boundary[slot A.cap.interior.boundary.length (listOf rim.length ρ Z r L j)]? := by
      refine (start_at (J := A.cap) hp (ρ := 0) (listOf rim.length ρ Z r L) v
        (c := start A.cap 0 e.sourceIndex (zone L Z)) rfl rfl j).trans ?_
      rw [named,Nat.add_zero,Nat.mod_eq_of_lt (slot_lt hp _),hBl]
    have h4 := entry_cap (bd_nodup A.cap) (by rw [hBl]; exact hp) h3 (fun t => mem_start (ρ := 0) (s := e.sourceIndex)) m
    rw [← hlen,listOf_spec hr hLk hn] at h4
    rw [h1,h4]
    rw [hrb,List.getElem?_map] at h2
    exact h2.symm

/-- What the tape of a piece copies. -/
theorem copies_tape {K : List ℕ} {r : ℕ → ℝ} {u : Seeds} {E : EmbeddedDisk (ST1.representative J.sample.1)}
    (A : SideData E) (hav : ∀ b, b ≠ A.cap.interior.key → A.births b ≠ some K) (τ : Tapes) (r' : ℕ → ℝ) :
    Copies (x := seeded J (put K r u)) A (put A.cap.interior.key r' (tapeOf A (u,τ))) := by
  constructor
  · intro i v h
    have hv : v.1 ≠ 2 := by
      rcases localKeys_cases h with ⟨_,_,_,rfl,_⟩ | ⟨c,_,_,_,_,h1,_,_⟩
      · simp
      · have := congrArg Prod.fst h1
        rcases ‹c = 1 ∨ c = 2› with rfl | rfl <;> norm_num at this
    rw [put_low _ _ _ (by simp),tapeOf_copied A _ h]
    exact (put_low _ _ _ hv).symm
  · intro b v h
    unfold sourceSeed
    rw [put_low _ _ _ (by simp),tapeOf_copied A _ (r := (1,v,0)) (by simp [localKeys,h])]
    exact (put_low K r u (q := (1,v,0)) (by simp)).symm
  · intro b v hb h j
    unfold targetSeed
    rw [put_other _ _ (by exact hb),tapeOf_copied A _ (r := (2,v,j)) (by simp [localKeys,h])]
    exact (put_other _ _ (fun he => hav b hb (by rw [h]; exact congrArg some he))).symm

/-- The same for a birth: the whole list is copied. -/
theorem copies_birth {K : List ℕ} {r : ℕ → ℝ} {u : Seeds} {E : EmbeddedDisk (ST1.representative J.sample.1)}
    (A : SideData E) (hav : ∀ b, A.births b ≠ some K) (τ : Tapes) :
    Copies (x := seeded J (put K r u)) A (tapeOf A (u,τ)) ∧ (0 < E.filling.1 →
      ∀ j, targetSeed (tapeOf A (u,τ)) A.cap.interior.key j = targetSeed (put K r u) E.key j) := by
  have ht (b v : List ℕ) (h : A.births b = some v) (j : ℕ) :
      targetSeed (tapeOf A (u,τ)) b j = targetSeed (put K r u) v j := by
    unfold targetSeed
    rw [tapeOf_copied A _ (r := (2,v,j)) (by simp [localKeys,h])]
    exact (put_other _ _ (fun he => hav b (by rw [h]; exact congrArg some he))).symm
  refine ⟨⟨?_,?_,fun b v _ h j => ht b v h j⟩,fun hp j => ht A.cap.interior.key E.key (root_key (x := seeded J u) A hp) j⟩
  · intro i v h
    have hv : v.1 ≠ 2 := by
      rcases localKeys_cases h with ⟨_,_,_,rfl,_⟩ | ⟨c,_,_,_,_,h1,_,_⟩
      · simp
      · have := congrArg Prod.fst h1
        rcases ‹c = 1 ∨ c = 2› with rfl | rfl <;> norm_num at this
    rw [tapeOf_copied A _ h]
    exact (put_low _ _ _ hv).symm
  · intro b v h
    unfold sourceSeed
    rw [tapeOf_copied A _ (r := (1,v,0)) (by simp [localKeys,h])]
    exact (put_low K r u (q := (1,v,0)) (by simp)).symm

end CriticalFK.P1662
