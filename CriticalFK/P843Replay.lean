import CriticalFK.P843Plan

/-! P843: a caller run depends on its eligible stream, not on the raw pool. -/
noncomputable section
open scoped Classical
namespace CriticalFK.P843
open I01 S03 S08 S48 P656 P659 P657

variable {k l : ℕ} {x : FiniteSample k} {y : FiniteSample l}
  {S : Across x y} {twist : Bool}
  {c : FanCaller (ST1.representative x.1.1)}
  {d : FanCaller (ST1.representative y.1.1)}

theorem Replay.active (h : Replay S twist c d) (hp : 0 < c.disk.filling.1) :
    d.active = S.names c.active := by
  unfold FanCaller.active
  rw [← h.source,h.disks.boundary S.number]
  exact getD_map_of_lt
    (by rw [boundary_length]; exact h.validLeft.2.2.resolve_right (by omega)) _

theorem Replay.target (h : Replay S twist c d) (hq : Gap1)
    (hx : DenseSeeds x.2) (hy : DenseSeeds y.2) :
    d.target y = (c.target x).map S.names := by
  rcases Nat.eq_zero_or_pos c.disk.filling.1 with hp | hp
  · rw [target_zero h.validLeft hp,target_zero h.validRight (h.per.symm.trans hp)]
    rfl
  have he := (hq k l x y S c d hx hy h.validLeft h.validRight
    (h.nonemptyLeft hp) (h.nonemptyRight (h.per ▸ hp)) h.supportedLeft h.supportedRight
    h.disks h.source h.eligible (h.entries hp)).1
  have hh := congrArg (Option.map S.names) he
  simpa [Option.map_map,Function.comp_def] using hh.symm

theorem Replay.split (h : Replay S twist c d) (hq : Gap1)
    (hx : DenseSeeds x.2) (hy : DenseSeeds y.2) : callerSplit y d = callerSplit x c := by
  rcases Nat.eq_zero_or_pos c.disk.filling.1 with hp | hp
  · have hb : c.disk.boundary = [] :=
      List.length_eq_zero_iff.mp ((boundary_length c.disk).trans hp)
    simp [callerSplit,h.disks.boundary S.number,hb,frameAt,SlotFrame.lengths]
  · unfold callerSplit
    rw [h.disks.boundary S.number,← h.source,h.target hq hx hy,h.active hp,
      Option.getD_map,idxOf_map_perm,
      frameAt_map (by rw [boundary_length]; exact hp),frameMap_lengths]

theorem Replay.trace (h : Replay S twist c d) (hq : Gap1)
    (hx : DenseSeeds x.2) (hy : DenseSeeds y.2) :
    List.Forall₂ (EventRel S twist) (callerTrace x c) (callerTrace y d) := by
  unfold callerTrace
  rw [h.target hq hx hy]
  cases ht : c.target x with
  | none => exact .nil
  | some t =>
    have ht' : d.target y = some (S.names t) := by rw [h.target hq hx hy,ht]; rfl
    have hp : 0 < c.disk.boundary.length := by
      rw [boundary_length]
      have := target_perimeter h.validLeft (by simp [ht])
      omega
    apply traces_related S (6*(k+1)+1) (6*(l+1)+1) _ _
      (caller_initial h.validLeft ht) (caller_initial h.validRight ht')
      h.locatedLeft h.locatedRight
    · refine ⟨h.disks,?_⟩
      dsimp only
      rw [h.disks.boundary S.number,← h.source,idxOf_map_perm,frameAt_map hp]
    · exact h.blue
    · have hh := Fintype.card_le_of_injective c.disk.dart h.validLeft.1
      rw [P70.tutteSide_card] at hh
      exact Nat.lt_succ_of_le hh
    · have hh := Fintype.card_le_of_injective d.disk.dart h.validRight.1
      rw [P70.tutteSide_card] at hh
      exact Nat.lt_succ_of_le hh

theorem Replay.sameRun (h : Replay S twist c d) (hq : Gap1)
    (hx : DenseSeeds x.2) (hy : DenseSeeds y.2) (hp : 0 < c.disk.filling.1) :
    SameRun x y c d S.names.symm := by
  refine ⟨⟨h.disks.symm.choose,?_⟩,h.source,h.fresh,(h.split hq hx hy).symm,
    forall₂_map_eq (h.trace hq hx hy) _ _ (fun _ _ he => he.1),
    h.eligible,h.entries hp,h.seeds hp⟩
  intro a
  exact S.symm.number _ _ (h.disks.symm.choose_spec a)

theorem raw_entries (h : CallerRel S twist c d) (hp : 0 < c.disk.filling.1) :
    ∀ m, entry x c m = (entry y d m).map S.names.symm := by
  have he (j : ℕ) : (∃ t, d.targetAt y j = some t ∧ t ∈ d.eligible) ↔
      (∃ t, c.targetAt x j = some t ∧ t ∈ c.eligible) := by
    rw [h.targetAt hp,h.eligible]
    constructor
    · rintro ⟨t,ht,hm⟩
      obtain ⟨u,hu,rfl⟩ := Option.map_eq_some_iff.mp ht
      exact ⟨u,hu,by simpa using hm⟩
    · rintro ⟨t,ht,hm⟩
      exact ⟨S.names t,by simp [ht],List.mem_map.mpr ⟨t,hm,rfl⟩⟩
  have heq : (fun j => ∃ t, d.targetAt y j = some t ∧ t ∈ d.eligible) =
      (fun j => ∃ t, c.targetAt x j = some t ∧ t ∈ c.eligible) :=
    funext fun j => propext (he j)
  intro m
  unfold entry
  rw [heq,h.targetAt hp]
  simp [Option.map_map,Function.comp_def]

theorem fresh_raw {D : EmbeddedDisk (ST1.representative x.1.1)}
    {E : EmbeddedDisk (ST1.representative y.1.1)}
    (h : DiskRel S.rel D E) (hb : E.blue = (twist ^^ D.blue))
    (hs : 0 < D.filling.1 → sourceSeed x.2 D.key = sourceSeed y.2 E.key ∧
      ∀ j, targetSeed x.2 D.key j = targetSeed y.2 E.key j) (pos : Bool) :
    CallerRel S twist (freshCaller x D pos) (freshCaller y E pos) := by
  have hp := congrArg Sigma.fst h.choose
  have hsource : (freshCaller y E pos).sourceIndex = (freshCaller x D pos).sourceIndex := by
    rcases Nat.eq_zero_or_pos D.filling.1 with h0 | h0
    · simp [freshCaller,← hp,h0,cyclicSlot]
    · simp [freshCaller,cyclicSlot,← hp,(hs h0).1]
  refine ⟨h,hb,hsource,rfl,rfl,?_,h.boundary S.number,?_⟩
  · change E.boundary.rotate (freshCaller y E pos).sourceIndex =
      (D.boundary.rotate (freshCaller x D pos).sourceIndex).map S.names
    rw [hsource,h.boundary S.number,List.map_rotate]
  · exact fun hp => (hs hp).2

theorem fresh_replay {D : EmbeddedDisk (ST1.representative x.1.1)}
    {E : EmbeddedDisk (ST1.representative y.1.1)}
    (h : DiskRel S.rel D E) (hb : E.blue = (twist ^^ D.blue))
    (hD : Function.Injective D.dart) (hE : Function.Injective E.dart)
    (hlD : Located D) (hlE : Located E)
    (hs : 0 < D.filling.1 → sourceSeed x.2 D.key = sourceSeed y.2 E.key ∧
      ∀ j, targetSeed x.2 D.key j = targetSeed y.2 E.key j) (pos : Bool) :
    Replay S twist (freshCaller x D pos) (freshCaller y E pos) := by
  have hr := fresh_raw h hb hs pos
  refine ⟨fresh_valid D hD pos,fresh_valid E hE pos,hlD,hlE,?_,?_,?_,?_,
    h,hb,hr.source.symm,rfl,?_,raw_entries hr,fun hp _ => (hs hp).1⟩
  · intro t ht; exact List.mem_rotate.mpr ht
  · intro t ht; exact List.mem_rotate.mpr ht
  · intro hp he
    change 0 < D.filling.1 at hp
    have hh := boundary_length D
    change D.boundary = [] at he
    rw [he] at hh
    simp only [List.length_nil] at hh
    omega
  · intro hp he
    change 0 < E.filling.1 at hp
    have hh := boundary_length E
    change E.boundary = [] at he
    rw [he] at hh
    simp only [List.length_nil] at hh
    omega
  · change D.boundary.Perm (E.boundary.map S.names.symm)
    rw [h.boundary S.number,List.map_map]
    simp [Function.comp_def]

theorem Replay.inherit (h : Replay S twist c d) (hq : Gap1)
    (hx : DenseSeeds x.2) (hy : DenseSeeds y.2) (hp : 0 < c.disk.filling.1)
    {D : EmbeddedDisk (ST1.representative x.1.1)}
    {E : EmbeddedDisk (ST1.representative y.1.1)}
    (hDE : DiskRel S.rel D E) (hb : E.blue = (twist ^^ D.blue))
    (hD : Located D) (hE : Located E) (L R : List ℕ) (i j : ℕ)
    (hL : L ≠ []) (hR : R ≠ [])
    (hLc : ∀ t ∈ L, t ∈ c.eligible) (hRd : ∀ t ∈ R, t ∈ d.eligible)
    (hperm : L.Perm (R.map S.names.symm)) (hij : i = j)
    (hv : CallerValid (⟨D,c.poolKey,c.originalRim,L,i,false,false⟩ : FanCaller _))
    (hv' : CallerValid (⟨E,d.poolKey,d.originalRim,R,j,false,false⟩ : FanCaller _)) :
    Replay S twist ⟨D,c.poolKey,c.originalRim,L,i,false,false⟩
      ⟨E,d.poolKey,d.originalRim,R,j,false,false⟩ := by
  refine ⟨hv,hv',hD,hE,fun t ht => h.supportedLeft t (hLc t ht),
    fun t ht => h.supportedRight t (hRd t ht),fun _ => hL,fun _ => hR,
    hDE,hb,hij,rfl,hperm,?_,by simp⟩
  intro _
  exact (hq k l x y S c d hx hy h.validLeft h.validRight
    (h.nonemptyLeft hp) (h.nonemptyRight (h.per ▸ hp)) h.supportedLeft h.supportedRight
    h.disks h.source h.eligible (h.entries hp)).2 L R hL hR hLc hRd hperm

theorem perm_filter {L R : List ℕ} {φ : ℕ → ℕ} (h : L.Perm (R.map φ))
    (p q : ℕ → Bool) (hp : ∀ t, p (φ t) = q t) :
    (L.filter p).Perm ((R.filter q).map φ) := by
  have hh := h.filter p
  rw [List.filter_map] at hh
  simpa [Function.comp_def,hp] using hh

theorem boundary_mem_translate {D : EmbeddedDisk (ST1.representative x.1.1)}
    {E : EmbeddedDisk (ST1.representative y.1.1)} (h : DiskRel S.rel D E) (t : ℕ) :
    S.names.symm t ∈ D.boundary ↔ t ∈ E.boundary := by
  rw [h.boundary S.number]
  simp only [List.mem_map]
  constructor
  · intro ht; exact ⟨_,ht,S.names.apply_symm_apply t⟩
  · rintro ⟨u,hu,rfl⟩; simpa using hu

end CriticalFK.P843

#print axioms CriticalFK.P843.Replay.sameRun
#print axioms CriticalFK.P843.fresh_replay
