import CriticalFK.P1664Defs
import CriticalFK.P843Birth

/-! P1664: matching callers have the same disk at every spot. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1664
open I01 S48 P659 P656 P657 P843

variable {k l : ℕ} {x : FiniteSample k} {y : FiniteSample l} {S : Across x y} {twist : Bool}
  {c : FanCaller (ST1.representative x.1.1)} {d : FanCaller (ST1.representative y.1.1)}

theorem forall₂_right {α β : Type*} {R : α → β → Prop} {a : List α} {b : List β}
    (h : List.Forall₂ R a b) {i : ℕ} {u} (hu : a[i]? = some u) : ∃ v, b[i]? = some v ∧ R u v := by
  have h1 := forall₂_get h i
  rw [hu] at h1
  generalize b[i]? = o at h1
  cases h1 with
  | some h => exact ⟨_, rfl, h⟩

theorem reroot_filling {n m : ℕ+} {M : ST1.Decorated n} {N : ST1.Decorated m} {D : EmbeddedDisk M}
    {E : EmbeddedDisk N} (h : D.filling = E.filling) (i : ℕ) :
    (D.rerootAt i).filling = (E.rerootAt i).filling := by
  obtain ⟨F, f, a, u⟩ := D
  obtain ⟨G, g, b, v⟩ := E
  dsimp only at h
  subst h
  unfold EmbeddedDisk.rerootAt
  dsimp only
  split_ifs <;> rfl

theorem StateRel.pointed {z : PeelState (ST1.representative x.1.1)}
    {z' : PeelState (ST1.representative y.1.1)} (h : StateRel S z z') :
    z.pointedDisk.filling = z'.pointedDisk.filling := by
  unfold PeelState.pointedDisk
  rw [h.2, h.1.boundary S.number]
  change _ = (z'.disk.rerootAt ((z.disk.boundary.map S.names).idxOf (S.names z.frame.active))).filling
  rw [idxOf_map_perm]
  exact reroot_filling h.1.choose _

/-- The survivors agree. -/
theorem front_replay (h : Replay S twist c d) (hx : DenseSeeds x.2) (hy : DenseSeeds y.2) (j : ℕ)
    {z} (hz : P660.stateOf x c j = some z) : ∃ z', P660.stateOf y d j = some z' ∧
      z.pointedDisk.filling = z'.pointedDisk.filling := by
  unfold P660.stateOf at hz ⊢
  split_ifs at hz ⊢ with h0
  · obtain rfl := Option.some.inj hz
    refine ⟨_, rfl, ?_⟩
    rcases Nat.eq_zero_or_pos c.disk.filling.1 with hp | hp
    · have hb : c.disk.boundary = [] := List.length_eq_zero_iff.mp ((boundary_length c.disk).trans hp)
      have hb' : d.disk.boundary = [] := by rw [h.disks.boundary S.number, hb]; rfl
      unfold PeelState.pointedDisk
      simp only [hb, hb', List.idxOf_nil]
      exact reroot_filling h.disks.choose _
    · refine StateRel.pointed (S := S) ⟨h.disks, ?_⟩
      dsimp only
      rw [h.disks.boundary S.number, ← h.source, h.target Gap1_of hx hy, h.active hp, Option.getD_map,
        idxOf_map_perm, frameAt_map (by rw [boundary_length]; exact hp)]
  · obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.1 hz
    obtain ⟨e', he', hr⟩ := forall₂_right (h.trace Gap1_of hx hy) he
    exact ⟨_, by rw [he']; rfl, StateRel.pointed hr.2.2.1⟩

theorem spot_replay (h : Replay S twist c d) (hx : DenseSeeds x.2) (hy : DenseSeeds y.2) (s : Spot)
    {D} (hD : spotAt x c s = some D) : ∃ D', spotAt y d s = some D' ∧ D'.filling = D.filling := by
  have hw : callerSteps x c = callerSteps y d :=
    forall₂_map_eq (h.trace Gap1_of hx hy) _ _ fun _ _ he => he.1
  cases s with
  | whole =>
    obtain rfl := Option.some.inj hD
    exact ⟨_, rfl, h.disks.choose.symm⟩
  | kid f =>
    obtain ⟨i, hi, hD⟩ := Option.bind_eq_some_iff.1 hD
    obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.1 hD
    obtain ⟨e', he', hr⟩ := forall₂_right (h.trace Gap1_of hx hy) he
    refine ⟨e'.child, ?_, hr.2.1.choose.symm⟩
    dsimp only [spotAt]
    rw [← hw, hi, Option.bind_some, he']; rfl
  | front f =>
    obtain ⟨i, hi, hD⟩ := Option.bind_eq_some_iff.1 hD
    split_ifs at hD with h0
    obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.1 hD
    obtain ⟨z', hz', he⟩ := front_replay h hx hy i hz
    refine ⟨z'.pointedDisk, ?_, he.symm⟩
    dsimp only [spotAt]
    rw [← hw, hi, Option.bind_some, ← h.fresh, ite_eq_right h0, hz']; rfl

/-- Newly born disks have matching numbers. -/
def Births (S : Across x y) (twist : Bool) (D₀ : EmbeddedDisk (ST1.representative x.1.1)) : Prop :=
  ∀ E F, DiskRel S.rel E F → F.blue = (twist ^^ E.blue) → 0 < E.filling.1 → E.key ≠ D₀.key →
    sourceSeed x.2 E.key = sourceSeed y.2 F.key ∧
      ∀ j, targetSeed x.2 E.key j = targetSeed y.2 F.key j

theorem found_replay {D₀ : EmbeddedDisk (ST1.representative x.1.1)} (hb : Births S twist D₀)
    (hx : DenseSeeds x.2) (hy : DenseSeeds y.2) (s : Spot) (fs : List Rule) :
    ∀ {c d}, Replay S twist c d → (c.disk = D₀ ∨ Lost D₀ c.disk) → ∀ {D}, found x c fs s = some D →
      ∃ D', found y d fs s = some D' ∧ D'.filling = D.filling := by
  induction fs with
  | nil => intro c d h _ D hD; exact spot_replay h hx hy s hD
  | cons f fs ih =>
    intro c d h hl D hD
    have hw : callerSteps x c = callerSteps y d :=
      forall₂_map_eq (h.trace Gap1_of hx hy) _ _ fun _ _ he => he.1
    unfold found walk at hD
    obtain ⟨c', hc', hD⟩ := Option.bind_eq_some_iff.1 hD
    obtain ⟨i, hi, hc'⟩ := Option.bind_eq_some_iff.1 hc'
    obtain ⟨e, he, hc'⟩ := Option.bind_eq_some_iff.1 hc'
    obtain ⟨e', he', hr⟩ := forall₂_right (h.trace Gap1_of hx hy) he
    have hm := List.mem_of_getElem? he
    have hlost := (caller_trace_lost hl hm).1
    have hp : 0 < c.disk.filling.1 := by
      by_contra h0
      have := target_zero h.validLeft (by omega)
      unfold callerTrace at he
      rw [this] at he
      cases he
    have h1 := detached_replay h Gap1_of hx hy hp hm (List.mem_of_getElem? he') hr fun h2 =>
      hb _ _ hr.2.1 hr.2.2.2.1 h2 hlost.key_ne
    obtain ⟨D', hD', hf⟩ := ih h1 (.inr (by rw [P843.detached_disk]; exact hlost))
      (show found x (detachedCaller x c e) fs s = some D by unfold found; rw [hc']; exact hD)
    refine ⟨D', ?_, hf⟩
    unfold found walk
    rw [← hw, hi, Option.bind_some, he', Option.bind_some]
    exact hD'

/-- **Replay of a spot** from the seed matching of P657. -/
theorem seed_replay {φ : ℕ → ℕ} (hm : SeedMatch x y c d φ) (fs : List Rule) (s : Spot) {D}
    (hD : found x c fs s = some D) : ∃ D', found y d fs s = some D' ∧ D'.filling = D.filling := by
  obtain ⟨hx,hy,hc,hd,hcl,hdl,hcn,hdn,hcs,hds,S,twist,hφ,
    hdis,hblue,hsource,hfresh,hel,hentry,hseed,hbirth⟩ := hm
  have hφ' : (S.names.symm : ℕ → ℕ) = φ := funext hφ
  have hr : Replay S twist c d :=
    ⟨hc,hd,hcl,hdl,hcs,hds,fun _ => hcn,fun _ => hdn,hdis,hblue,
      hsource,hfresh,by simpa only [hφ'] using hel,
      fun _ => by simpa only [hφ'] using hentry,fun _ => hseed⟩
  exact found_replay hbirth hx hy s fs hr (.inl rfl) hD

end CriticalFK.P1664
