import CriticalFK.P1615
import CriticalFK.P1616Gap5
import CriticalFK.P1291Entry

/-! P1619: disks and callers apart from D. The same filling, the same rerooting, the same local tape,
the same mode and the same continuation tree in both maps. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1619
open I01 P594 S03 P656 P1158 P1616

variable {x x' : PalmSample} {D : ED x} {D' : ED x'} {ρ : Sd x → Sd x' → Prop}

theorem reroot_rel {n m : ℕ+} {M : ST1.Decorated n} {N : ST1.Decorated m} {R : TutteSide M → TutteSide N → Prop}
    {E : EmbeddedDisk M} {E' : EmbeddedDisk N} (h : P659.DiskRel R E E') (i : ℕ) :
    P659.DiskRel R (E.rerootAt i) (E'.rerootAt i) := by
  rcases E with ⟨F, d, t, b⟩
  rcases E' with ⟨F', d', t', b'⟩
  obtain ⟨h, hd⟩ := h
  dsimp only at h
  subst h
  unfold EmbeddedDisk.rerootAt
  split_ifs with hc
  · exact ⟨rfl, fun a => hd _⟩
  · exact ⟨rfl, hd⟩

theorem reroot_blue {n : ℕ+} {M : ST1.Decorated n} (E : EmbeddedDisk M) (i : ℕ) : (E.rerootAt i).blue = E.blue := by
  unfold EmbeddedDisk.rerootAt
  split_ifs <;> rfl

theorem reroot_per {n : ℕ+} {M : ST1.Decorated n} (E : EmbeddedDisk M) (i : ℕ) :
    (E.rerootAt i).filling.1 = E.filling.1 := by
  unfold EmbeddedDisk.rerootAt
  split_ifs <;> rfl

/-! The local tape. -/

theorem occurrence_lift {E : ED x} {E' : ED x'} (hf : E'.filling = E.filling)
    (J : JoinedDisk E.filling.1 E.filling.2) (J' : JoinedDisk E'.filling.1 E'.filling.2) (hJ : HEq J' J)
    (h : P659.DiskRel ρ E E') (k : ℕ) :
    Option.Rel (Lab ρ) (translatedOccurrence E J k) (translatedOccurrence E' J' k) := by
  rcases E with ⟨F, d, t, b⟩
  rcases E' with ⟨F', d', t', b'⟩
  dsimp only at hf
  subst hf
  obtain rfl := eq_of_heq hJ
  obtain ⟨h0, hd⟩ := h
  unfold translatedOccurrence
  split_ifs with hc
  · exact .some ⟨_, _, hd _, rfl, rfl⟩
  · exact .none

theorem mapM_lift {R : ℕ → ℕ → Prop} {f g : ℕ → Option ℕ} (h : ∀ k, Option.Rel R (f k) (g k)) (l : List ℕ) :
    Option.Rel (List.Forall₂ R) (l.mapM f) (l.mapM g) := by
  induction l with
  | nil => exact .some .nil
  | cons a l ih =>
    simp only [List.mapM_cons, bind, pure]
    have h1 := h a
    cases hf : f a <;> cases hg : g a <;> rw [hf, hg] at h1 <;> cases h1
    · exact .none
    · rename_i h1
      cases hf' : l.mapM f <;> cases hg' : l.mapM g <;> rw [hf', hg'] at ih <;> cases ih
      · exact .none
      · rename_i h2; exact .some (.cons h1 h2)

theorem mapM_length {f : ℕ → Option ℕ} {l v : List ℕ} (h : l.mapM f = some v) : v.length = l.length := by
  induction l generalizing v with
  | nil => simp at h; simp [← h]
  | cons a l ih =>
    simp only [List.mapM_cons, bind, pure, Option.bind_eq_some_iff] at h
    obtain ⟨b, -, w, hw, h⟩ := h
    cases h
    simp [ih hw]

theorem birth_lift {E : ED x} {E' : ED x'} (hf : E'.filling = E.filling) (hb : E'.blue = E.blue)
    (J : JoinedDisk E.filling.1 E.filling.2) (J' : JoinedDisk E'.filling.1 E'.filling.2) (hJ : HEq J' J)
    (h : P659.DiskRel ρ E E') (K : List ℕ) :
    Option.Rel (KeyLift ρ) (translatedBirth E J K) (translatedBirth E' J' K) := by
  rcases K with _ | ⟨c, _ | ⟨a, l⟩⟩
  · exact .none
  · exact .none
  simp only [translatedBirth, hb]
  by_cases hc : c ≤ 1 ∧ a = 0 ∧ l ≠ [] ∧ l.Pairwise (· ≤ ·)
  · rw [ite_eq_left hc, ite_eq_left hc]
    have h1 := mapM_lift (occurrence_lift hf J J' hJ h) l
    cases h2 : l.mapM (translatedOccurrence E J) <;> cases h3 : l.mapM (translatedOccurrence E' J') <;>
      rw [h2, h3] at h1 <;> cases h1
    · exact .none
    · rename_i v v' h1
      refine .some ⟨if E.blue then c else 1 - c, v, v', ?_, ?_, h1, rfl, rfl⟩
      · split_ifs <;> omega
      · rintro rfl
        have := mapM_length h2
        exact hc.2.2.1 (List.length_eq_zero_iff.1 this.symm)
  · rw [ite_eq_right hc, ite_eq_right hc]; exact .none

theorem joined_located {F : S08.Filling} {J : JoinedDisk F.1 F.2} (hJ : joinedDisk F.2 = some J) :
    P659.Located J.interior := P659.cap_located (D := F) (P1118.joined_exact hJ)

theorem loop_lift (h : Outside x x' D D' ρ) (ht : Tape x x' ρ) {E : ED x} {E' : ED x'} (hf : E'.filling = E.filling)
    (hE : P659.Located E) (hE' : P659.Located E') (i : Function.Injective E.dart) (i' : Function.Injective E'.dart)
    (J : JoinedDisk E.filling.1 E.filling.2) (J' : JoinedDisk E'.filling.1 E'.filling.2) (hJ : HEq J' J)
    (hj : joinedDisk E.filling.2 = some J) (hr : P659.DiskRel ρ E E') (k : ℕ) :
    (translatedLoop E' J' k).map (fun l => x'.2.1.2 (0,[],l)) = (translatedLoop E J k).map (fun l => x.2.1.2 (0,[],l)) := by
  rcases E with ⟨F, d, t, b⟩
  rcases E' with ⟨F', d', t', b'⟩
  dsimp only at hf
  subst hf
  obtain rfl := eq_of_heq hJ
  obtain ⟨h0, hd⟩ := hr
  replace hd : ∀ a, ρ (d a) (d' a) := hd
  have hL := P1118.located_exact (joined_located hj)
  have hi := P1118.joined_injective J'
  have m1 : P659.LoopMatch J'.interior (⟨F',d,t,b⟩ : ED x) rfl :=
    P1118.exact_loopMatch (D := J'.interior) (E := (⟨F',d,t,b⟩ : ED x)) rfl hL (P1118.located_exact hE) hi i
  have m2 : P659.LoopMatch J'.interior (⟨F',d',t',b'⟩ : ED x') rfl :=
    P1118.exact_loopMatch (D := J'.interior) (E := (⟨F',d',t',b'⟩ : ED x')) rfl hL (P1118.located_exact hE') hi i'
  by_cases hc : ∃ a s v, J'.interior.dart a = .inl s ∧
      physicalLoopKey (ST1.representative J'.sample.1) s = k ∧ d a = .inl v
  · obtain ⟨a, s, v, h1, rfl, h2⟩ := hc
    have h3 := hd a
    rw [h2] at h3
    obtain ⟨v', h4⟩ := (h.link _ _ h3).1 ⟨v, rfl⟩
    rw [h4] at h3
    have e1 := P659.translatedLoop_eq (⟨F',d,t,b⟩ : ED x) J' m1 h1 h2
    have e2 := P659.translatedLoop_eq (⟨F',d',t',b'⟩ : ED x') J' m2 h1 h4
    refine (congrArg (Option.map _) e2).trans (Eq.trans ?_ (congrArg (Option.map _) e1).symm)
    exact congrArg some (ht.loops v v' h3).symm
  · have e1 : translatedLoop (⟨F',d,t,b⟩ : ED x) J' k = none := dite_eq_right hc
    have e2 : translatedLoop (⟨F',d',t',b'⟩ : ED x') J' k = none := by
      refine dite_eq_right ?_
      rintro ⟨a, s, v', h1, h2, h3⟩
      have h4 := hd a
      change d' a = .inl v' at h3
      rw [h3] at h4
      obtain ⟨v, h5⟩ := (h.link _ _ h4).2 ⟨v', rfl⟩
      exact hc ⟨a, s, v, h1, h2, h5⟩
    exact (congrArg (Option.map fun l => x'.2.1.2 (0,[],l)) e2).trans (congrArg (Option.map fun l => x.2.1.2 (0,[],l)) e1).symm

/-- The local tape of a disk apart from D. -/
theorem seeds_lift (h : Outside x x' D D' ρ) (ht : Tape x x' ρ) {E : ED x} {E' : ED x'}
    (hl : DiskLift D D' ρ E E') (hd : Disjoint (rg E) (rg D))
    (hE : P659.Located E) (hE' : P659.Located E') (i : Function.Injective E.dart) (i' : Function.Injective E'.dart)
    (J : JoinedDisk E.filling.1 E.filling.2) (J' : JoinedDisk E'.filling.1 E'.filling.2) (hJ : HEq J' J)
    (hj : joinedDisk E.filling.2 = some J) : localizedDiskSeeds x'.2.1 E' J' = localizedDiskSeeds x.2.1 E J := by
  have hr := P1615.lift_apart h hl hd
  have hf : E'.filling = E.filling := hr.choose.symm
  have hp : 0 < E.filling.1 := P1118.joined_pos hj
  have ha : physicalLoopKey (ST1.representative J'.sample.1) J'.anchor =
      physicalLoopKey (ST1.representative J.sample.1) J.anchor := by
    have : ∀ {F F' : S08.Filling} (e : F' = F) (J : JoinedDisk F.1 F.2) (J' : JoinedDisk F'.1 F'.2), HEq J' J →
        physicalLoopKey (ST1.representative J'.sample.1) J'.anchor =
          physicalLoopKey (ST1.representative J.sample.1) J.anchor := by
      rintro F _ rfl J J' h; rw [eq_of_heq h]
    exact this hf J J' hJ
  funext ⟨q, K, j⟩
  have hback : augmentationSeed x'.2.1.2 [Encodable.encode E'.key,q.val,Encodable.encode K] j =
      augmentationSeed x.2.1.2 [Encodable.encode E.key,q.val,Encodable.encode K] j :=
    (ht.localTape _ _ (hl.keys hp) _ _ _).symm
  unfold localizedDiskSeeds
  simp only [hback, ha]
  split_ifs with h1 h2 h3
  · rfl
  · rw [loop_lift h ht hf hE hE' i i' J J' hJ hj hr j]
  · have hb := birth_lift hf hl.blue J J' hJ hr K
    cases e1 : translatedBirth E J K <;> cases e2 : translatedBirth E' J' K <;> rw [e1, e2] at hb <;> cases hb
    · rfl
    · rename_i hb
      exact (ht.births q h3 _ _ hb j).symm
  · rfl

/-! Callers apart from D. -/

variable {c : FC x} {c' : FC x'}

theorem node_eq (h : Outside x x' D D' ρ) (ht : Tape x x' ρ) (hp : Pair D D' ρ c c')
    (hd : Disjoint (rg c.disk) (rg D)) (b : ℕ) (P unit : ℝ) :
    callerNode x'.2.1 c' b P unit = callerNode x.2.1 c b P unit := by
  obtain ⟨φ, hφ⟩ := h.names
  have hn := hp.lift.node ht hφ hp.valid hp.valid' (hp.trace P1615.Gap4_of h ht (.inl hd)) b P unit
    (ENNReal.ofReal (unit * (diskVolume c.disk.filling.2 : ℝ)))
  have hf : diskVolume c'.disk.filling.2 = diskVolume c.disk.filling.2 := by
    rw [(P1615.lift_apart h hp.lift.disk hd).choose]
  have e1 : setArea (ENNReal.ofReal (unit * (diskVolume c.disk.filling.2 : ℝ)))
      (.inr (callerNode x'.2.1 c' b P unit)) = .inr (callerNode x'.2.1 c' b P unit) := by
    rw [← hf]; rfl
  exact Sum.inr_injective (e1.symm.trans hn)

theorem mode_eq (h : Outside x x' D D' ρ) (ht : Tape x x' ρ) (hp : Pair D D' ρ c c')
    (hd : Disjoint (rg c.disk) (rg D)) : callerMode x'.2.1 c' = callerMode x.2.1 c := by
  unfold callerMode
  rw [node_eq h ht hp hd, hp.lift.fresh, hp.lift.positive, hp.lift.direction]

theorem tree_eq (h : Outside x x' D D' ρ) (ht : Tape x x' ρ) (hp : Pair D D' ρ c c')
    (hd : Disjoint (rg c.disk) (rg D)) (P unit : ℝ) : callerTree x'.2.1 c' P unit = callerTree x.2.1 c P unit := by
  funext a
  have away : ∀ {b : List ℕ} {g : FC x}, descendCaller x.2.1 c b = some g → Disjoint (rg g.disk) (rg D) :=
    fun hg => hd.mono_left (P913.descend_subset (x := x.2.1) _ hg)
  have hr := descend_pair P1615.Gap4_of h ht a hp (.inl (.inl hd)) fun b _ _ g hg hc => by
    obtain ⟨u, hu⟩ := disk_nonempty h.pos
    exact disjoint_left.1 (away hg) ((core_range hc).symm.subset hu) hu
  unfold callerTree
  cases h1 : descendCaller x.2.1 c a <;> cases h2 : descendCaller x'.2.1 c' a <;> rw [h1, h2] at hr <;> cases hr
  · rename_i hr
    exact congrArg (Sum.inr : S12.PrimaryNode → Unit ⊕ S12.PrimaryNode) (node_eq h ht hr.1 (away h1) _ P unit)

end CriticalFK.P1619
