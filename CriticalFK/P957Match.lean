import CriticalFK.P957Slots

/-! P957: comparison of a detached child with its cap, for a tape which differs
from the copied one only in the target list of the root. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P957
open I01 S03 S48 P656 P659 P657 P842

variable {k : ℕ} {x : FiniteSample k} {D : EmbeddedDisk (ST1.representative x.1.1)}
  (A : SideData D)

theorem cap_injective {D : S08.Filling} (J : JoinedDisk D.1 D.2) :
    Function.Injective J.interior.dart :=
  J.darts.symm.injective.comp (Sum.inl_injective.comp Sum.inl_injective)

theorem root_related : DiskRel A.relation D A.cap.interior :=
  ⟨rfl,fun a => ⟨a,rfl,rfl⟩⟩

theorem root_boundary : D.boundary = A.cap.interior.boundary.map A.names := by
  have h := (root_related A).boundary (φ := A.names.symm) (fun _ _ => A.relation_number)
  rw [h,List.map_map]
  simp

/-- The key of a related disk is transported by the birth map. -/
theorem births_key {E : EmbeddedDisk (ST1.representative x.1.1)}
    {F : EmbeddedDisk (ST1.representative A.cap.sample.1)}
    (h : DiskRel A.relation E F) (hblue : F.blue = (!D.blue ^^ E.blue))
    (hp : 0 < E.filling.1) : A.births F.key = some E.key := by
  have hper := congrArg Sigma.fst h.choose
  have hbound : E.boundary = F.boundary.map A.names := by
    rw [h.boundary (φ := A.names.symm) (fun _ _ => A.relation_number),List.map_map]
    simp
  have hins : ∀ i ∈ F.boundary, i ∈ A.inside := by
    intro i hi
    obtain ⟨j,hj,a,ha,rfl⟩ := (boundary_mem F).mp hi
    obtain ⟨hfill,hrel⟩ := h
    rcases E with ⟨EF,ed,et,eb⟩
    rcases F with ⟨FF,fd,ft,fb⟩
    dsimp only at hfill hrel a ⊢
    subst FF
    obtain ⟨b,hb,hb'⟩ := hrel a
    exact ⟨b,congrArg sideNumber hb'⟩
  have hcol : (if E.blue then 1 else 0) = turnColor D.blue (if F.blue then 1 else 0) := by
    cases hd : D.blue <;> cases he : E.blue <;> simp_all [turnColor]
  exact birthMap_key F E A.names D.blue A.inside (by omega) hp hbound hcol hins

theorem root_key (hp : 0 < D.filling.1) : A.births A.cap.interior.key = some D.key :=
  births_key A (root_related A) (by cases h : D.blue <;> simp [JoinedDisk.interior]) hp

/-- What the final tape keeps of the copied coordinates. -/
structure Copies (u : Seeds) : Prop where
  loops : ∀ i v, localKeys A.loopsMap A.births (0,[],i) = some v → u (0,[],i) = x.2 v
  source : ∀ b v, A.births b = some v → sourceSeed u b = sourceSeed x.2 v
  target : ∀ b v, b ≠ A.cap.interior.key → A.births b = some v →
    ∀ j, targetSeed u b j = targetSeed x.2 v j

variable {A} {u : Seeds}

/-- The ambient correspondence reads the loop coins only. -/
def Copies.across (h : Copies A u) : Across x (seeded A.cap u) where
  rel := A.relation
  names := A.names.symm
  number := fun _ _ => A.relation_number
  coin := by
    let r : Seeds := fun q => ((localKeys A.loopsMap A.births q).map x.2).getD (u q)
    have hr : ∀ q v, localKeys A.loopsMap A.births q = some v → r q = x.2 v := by
      intro q v hq
      simp [r,hq]
    have h0 (i : ℕ) : r (0,[],i) = u (0,[],i) := by
      cases hq : localKeys A.loopsMap A.births (0,[],i) with
      | none => simp [r,hq]
      | some v => rw [hr _ _ hq,h.loops i v hq]
    intro s t hst
    refine ((A.across r hr).coin s t hst).trans ?_
    cases t with
    | inl t =>
      simp only [sideCoin,physicalDirection,loopSign,h0]
      rfl
    | inr t => rfl

/-- The common part of the comparison, for inherited and fresh roots. -/
theorem match_of (h : Copies A u) (hp : 0 < D.filling.1)
    (hx : DenseSeeds x.2) (hu : DenseSeeds u)
    {c : FanCaller (ST1.representative x.1.1)}
    {d : FanCaller (ST1.representative A.cap.sample.1)}
    (hc : CallerValid c) (hd : CallerValid (x := seeded A.cap u) d)
    (hcD : c.disk = D) (hdD : d.disk = A.cap.interior)
    (hcn : c.eligible ≠ []) (hcs : ∀ t ∈ c.eligible, t ∈ c.originalRim)
    (hds : ∀ t ∈ d.eligible, t ∈ d.originalRim)
    (hso : c.sourceIndex = d.sourceIndex) (hfr : c.fresh = d.fresh)
    (hel : c.eligible.Perm (d.eligible.map A.names))
    (hen : ∀ m, entry x c m = (entry (seeded A.cap u) d m).map A.names) :
    SeedMatch x (seeded A.cap u) c d A.names := by
  refine ⟨hx,hu,hc,hd,hcD ▸ A.located,hdD ▸ cap_located A.exact,hcn,?_,hcs,hds,
    h.across,!D.blue,fun _ => rfl,?_,?_,hso,hfr,hel,hen,?_,?_⟩
  · intro he
    rw [he] at hel
    exact hcn (List.perm_nil.mp hel)
  · rw [hcD,hdD]
    exact root_related A
  · rw [hcD,hdD]
    cases hb : D.blue <;> simp [JoinedDisk.interior]
  · intro _
    rw [hcD,hdD]
    exact (h.source _ _ (root_key A hp)).symm
  · intro E F hEF hb hE hne
    have hk := births_key A hEF hb hE
    refine ⟨(h.source _ _ hk).symm,fun j => (h.target _ _ ?_ hk j).symm⟩
    intro he
    rw [he,root_key A hp] at hk
    rw [hcD] at hne
    exact hne (Option.some.inj hk).symm

/-- A fresh root: the whole list is copied. -/
theorem match_fresh (h : Copies A u) (hp : 0 < D.filling.1)
    (hx : DenseSeeds x.2) (hu : DenseSeeds u)
    (ht : ∀ j, targetSeed u A.cap.interior.key j = targetSeed x.2 D.key j)
    (pos pos' : Bool) :
    SeedMatch x (seeded A.cap u) (freshCaller x D pos)
      (freshCaller (seeded A.cap u) A.cap.interior pos') A.names := by
  have hs : (freshCaller x D pos).sourceIndex =
      (freshCaller (seeded A.cap u) A.cap.interior pos').sourceIndex := by
    have := h.source _ _ (root_key A hp)
    change ((cyclicSlot D.filling.1 (sourceSeed x.2 D.key)).map Fin.val).getD 0 =
      ((cyclicSlot D.filling.1 (sourceSeed u A.cap.interior.key)).map Fin.val).getD 0
    rw [this]
  have hrim : (freshCaller x D pos).originalRim =
      (freshCaller (seeded A.cap u) A.cap.interior pos').originalRim.map A.names := by
    change D.boundary.rotate (freshCaller x D pos).sourceIndex =
      (A.cap.interior.boundary.rotate
        (freshCaller (seeded A.cap u) A.cap.interior pos').sourceIndex).map A.names
    rw [hs,root_boundary A,List.map_rotate]
  have hel : (freshCaller x D pos).eligible =
      (freshCaller (seeded A.cap u) A.cap.interior pos').eligible.map A.names :=
    root_boundary A
  have hat (j : ℕ) : (freshCaller x D pos).targetAt x j =
      ((freshCaller (seeded A.cap u) A.cap.interior pos').targetAt (seeded A.cap u) j).map
        A.names := by
    unfold FanCaller.targetAt
    rw [hrim,List.length_map]
    change (do
      let i ← cyclicSlot _ (targetSeed x.2 D.key j)
      _) = Option.map _ (do
        let i ← cyclicSlot _ (targetSeed u A.cap.interior.key j)
        _)
    rw [ht]
    cases cyclicSlot _ (targetSeed x.2 D.key j) with
    | none => rfl
    | some i => simp
  refine match_of h hp hx hu (fresh_valid D A.injective pos)
    (fresh_valid (x := seeded A.cap u) A.cap.interior (cap_injective A.cap) pos') rfl rfl
    ?_ ?_ ?_ hs rfl (.of_eq hel) ?_
  · intro he
    have := boundary_length D
    rw [show D.boundary = [] from he] at this
    simp at this
    omega
  · exact fun t ht => List.mem_rotate.mpr ht
  · exact fun t ht => List.mem_rotate.mpr ht
  · intro m
    have hq : (fun j => ∃ t, (freshCaller x D pos).targetAt x j = some t ∧
          t ∈ (freshCaller x D pos).eligible) =
        fun j => ∃ t, (freshCaller (seeded A.cap u) A.cap.interior pos').targetAt
          (seeded A.cap u) j = some t ∧
            t ∈ (freshCaller (seeded A.cap u) A.cap.interior pos').eligible := by
      funext j
      apply propext
      apply P843.option_pred (hat j)
      intro t
      rw [hel]
      simp
    unfold entry
    rw [hq]
    exact hat _

/-- An inherited root: the eligible entries were spliced into the list of the cap. -/
theorem match_inherited (h : Copies A u) (hp : 0 < D.filling.1)
    (hx : DenseSeeds x.2) (hu : DenseSeeds u)
    {c : FanCaller (ST1.representative x.1.1)} (hc : CallerValid c)
    (hcD : c.disk = D) (hcf : c.fresh = false) (hc0 : c.sourceIndex = 0)
    (hcn : c.eligible ≠ []) (hcs : ∀ t ∈ c.eligible, t ∈ c.originalRim)
    {lo hi : ℕ} (hel : c.eligible.Perm ((D.boundary.take hi).drop lo))
    {r : ℕ → ℝ}
    (hr : ∀ i : Fin D.filling.1, {j | cyclicSlot D.filling.1 (r j) = some i}.Infinite)
    (ht : ∀ j, targetSeed u A.cap.interior.key j = splice D.filling.1
      (c.eligible.map fun t => A.cap.interior.boundary.idxOf (A.names.symm t)).toFinset
      (fun m => A.cap.interior.boundary.idxOf (A.names.symm ((entry x c m).getD 0))) r j) :
    SeedMatch x (seeded A.cap u) c (startCaller A.cap u (some (lo,hi))) A.names := by
  have hsub : ∀ t ∈ (startCaller A.cap u (some (lo,hi))).eligible,
      t ∈ (startCaller A.cap u (some (lo,hi))).originalRim :=
    fun t ht => List.mem_of_mem_take (List.mem_of_mem_drop ht)
  have hel' : c.eligible.Perm
      ((startCaller A.cap u (some (lo,hi))).eligible.map A.names) := by
    change c.eligible.Perm (((A.cap.interior.boundary.take hi).drop lo).map A.names)
    rw [List.map_drop,List.map_take,← root_boundary A]
    exact hel
  refine match_of h hp hx hu hc
    (fan_valid D.filling A.cap u (some (lo,hi)) [] rfl) hcD rfl hcn hcs hsub hc0 hcf hel' ?_
  exact entry_splice (y := seeded A.cap u) hx A.names (boundary_length A.cap.interior)
    (boundary_nodup _ (cap_injective A.cap)) hcn hcs hsub hel' hr ht

end CriticalFK.P957

#print axioms CriticalFK.P957.match_fresh
#print axioms CriticalFK.P957.match_inherited
