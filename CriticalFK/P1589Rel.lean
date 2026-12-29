import CriticalFK.P1589Point
import CriticalFK.P955Geometry
import CriticalFK.P661Node

/-! P1589: replay of a caller in another map, with ALL its labels. A label may be the same dart in both maps, or it lies
OFF both disks; then it stays off every descendant and is printed as the slot "outside". -/
noncomputable section
open scoped Classical
namespace CriticalFK.P1589
open I01 S03 S08 S48 P656 P659

/-- The number `t` belongs to no dart of the disk. -/
def Off {n : ℕ+} {M : ST1.Decorated n} (D : EmbeddedDisk M) (t : ℕ) : Prop := ∀ a, sideNumber (D.dart a) ≠ t

/-- Every dart of `E` is a dart of `D`. -/
def Below {n : ℕ+} {M : ST1.Decorated n} (E D : EmbeddedDisk M) : Prop := ∀ b, ∃ a, E.dart b = D.dart a

theorem Below.refl {n : ℕ+} {M : ST1.Decorated n} (D : EmbeddedDisk M) : Below D D := fun b => ⟨b, rfl⟩
theorem Below.trans {n : ℕ+} {M : ST1.Decorated n} {D E F : EmbeddedDisk M} (h : Below D E) (h' : Below E F) : Below D F :=
  fun b => by obtain ⟨a, ha⟩ := h b; obtain ⟨a', ha'⟩ := h' a; exact ⟨a', ha.trans ha'⟩
theorem Off.below {n : ℕ+} {M : ST1.Decorated n} {D E : EmbeddedDisk M} {t : ℕ} (h : Off D t) (he : Below E D) : Off E t :=
  fun b hb => by obtain ⟨a, ha⟩ := he b; exact h a (ha ▸ hb)

theorem Off.not_mem {n : ℕ+} {M : ST1.Decorated n} {D : EmbeddedDisk M} {t : ℕ} (h : Off D t) : t ∉ D.boundary := by
  intro hm
  obtain ⟨i, -, d, -, hd⟩ := (boundary_mem D).1 hm
  exact h d hd

variable {k l : ℕ} {x : FiniteSample k} {y : FiniteSample l}

theorem trace_below (fuel : ℕ) {z : PeelState (ST1.representative x.1.1)} {a : PeelEvent (ST1.representative x.1.1)}
    (ha : a ∈ peelTrace x fuel z) : Below a.child z.disk ∧ Below a.after.disk z.disk := by
  induction fuel generalizing z with
  | zero => simp [peelTrace] at ha
  | succ fuel ih =>
    cases hn : nextPeel x z with
    | none => simp [peelTrace, hn] at ha
    | some b =>
      simp only [peelTrace, hn, List.mem_cons] at ha
      obtain ⟨⟨f, -, hf⟩, ⟨g, -, hg⟩⟩ := event_sub (nextPeel_some hn)
      rcases ha with rfl | ha
      · exact ⟨fun b => ⟨_, hf b⟩, fun b => ⟨_, hg b⟩⟩
      · obtain ⟨h1, h2⟩ := ih ha
        exact ⟨h1.trans fun b => ⟨_, hg b⟩, h2.trans fun b => ⟨_, hg b⟩⟩

theorem event_below {c : FanCaller (ST1.representative x.1.1)} {a : PeelEvent (ST1.representative x.1.1)}
    (ha : a ∈ callerTrace x c) : Below a.child c.disk ∧ Below a.after.disk c.disk := by
  unfold callerTrace at ha
  cases ht : c.target x with
  | none => simp [ht] at ha
  | some t => rw [ht] at ha; exact trace_below _ ha

def LabRel (S : Across x y) (D : EmbeddedDisk (ST1.representative x.1.1)) (E : EmbeddedDisk (ST1.representative y.1.1))
    (o o' : Option ℕ) : Prop :=
  o' = o.map S.names ∨ ∃ t s, o = some t ∧ o' = some s ∧ Off D t ∧ Off E s

theorem LabRel.below {S : Across x y} {D D' E E' o o'} (h : LabRel S D E o o') (hD : Below D' D) (hE : Below E' E) :
    LabRel S D' E' o o' :=
  h.imp id fun ⟨t, s, h1, h2, h3, h4⟩ => ⟨t, s, h1, h2, h3.below hD, h4.below hE⟩

/-- `c` in the map `x` and `d` in the map `y` are the same caller, up to labels outside of the disk. -/
structure Rel (S : Across x y) (twist : Bool) (c : FanCaller (ST1.representative x.1.1))
    (d : FanCaller (ST1.representative y.1.1)) : Prop where
  disks : DiskRel S.rel c.disk d.disk
  blue : d.disk.blue = (twist ^^ c.disk.blue)
  source : d.sourceIndex = c.sourceIndex
  fresh : d.fresh = c.fresh
  positive : d.positive = c.positive
  dir : callerDirection x c = callerDirection y d
  elig : ∀ t, S.names t ∈ d.eligible ↔ t ∈ c.eligible
  lab : ∀ j, LabRel S c.disk d.disk (c.targetAt x j) (d.targetAt y j)
  seed : 0 < c.disk.filling.1 → c.fresh = true → sourceSeed x.2 c.disk.key = sourceSeed y.2 d.disk.key

/-- What is known about a caller in its own map. -/
def Good (x : FiniteSample k) (c : FanCaller (ST1.representative x.1.1)) : Prop := CallerValid c ∧ Located c.disk

variable {S : Across x y} {twist : Bool} {c : FanCaller (ST1.representative x.1.1)}
  {d : FanCaller (ST1.representative y.1.1)}

theorem Rel.per (h : Rel S twist c d) : d.disk.filling.1 = c.disk.filling.1 := (congrArg Sigma.fst h.disks.choose).symm

theorem Rel.active (h : Rel S twist c d) (hv : CallerValid c) (hp : 0 < c.disk.filling.1) : d.active = S.names c.active := by
  unfold FanCaller.active
  rw [h.source, h.disks.boundary S.number]
  exact getD_map_of_lt (by rw [boundary_length]; exact hv.2.2.resolve_right (by omega)) _

theorem Rel.target (h : Rel S twist c d) (hv : CallerValid c) (hv' : CallerValid d) :
    d.target y = (c.target x).map S.names := by
  rcases Nat.eq_zero_or_pos c.disk.filling.1 with hp | hp
  · rw [target_zero hv hp, target_zero hv' (h.per.trans hp)]; rfl
  have ha := h.active hv hp
  have he (j : ℕ) : (∃ t, d.targetAt y j = some t ∧ t ∈ d.eligible ∧ t ≠ d.active) ↔
      (∃ t, c.targetAt x j = some t ∧ t ∈ c.eligible ∧ t ≠ c.active) := by
    rw [ha]
    rcases h.lab j with hl | ⟨t, s, ht, hs, h1, h2⟩
    · rw [hl]
      constructor
      · rintro ⟨t, ht, hm, hne⟩
        obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp ht
        exact ⟨u, hu, (h.elig u).1 hm, fun hh => hne (congrArg S.names hh)⟩
      · rintro ⟨t, ht, hm, hne⟩
        exact ⟨S.names t, by simp [ht], (h.elig t).2 hm, fun hh => hne (S.names.injective hh)⟩
    · rw [ht, hs]
      constructor
      · rintro ⟨_, h3, hm, -⟩
        cases h3
        exact absurd (hv'.2.1 _ hm) h2.not_mem
      · rintro ⟨_, h3, hm, -⟩
        cases h3
        exact absurd (hv.2.1 _ hm) h1.not_mem
  have heq : (fun j => ∃ t, d.targetAt y j = some t ∧ t ∈ d.eligible ∧ t ≠ d.active) =
      (fun j => ∃ t, c.targetAt x j = some t ∧ t ∈ c.eligible ∧ t ≠ c.active) := funext fun j => propext (he j)
  unfold FanCaller.target
  simp only [heq]
  split_ifs with hex
  · rcases h.lab (Nat.find hex) with hl | ⟨t, s, ht, -, h1, -⟩
    · exact hl
    · obtain ⟨t', h3, hm, -⟩ := Nat.find_spec hex
      rw [ht] at h3
      cases h3
      exact absurd (hv.2.1 _ hm) h1.not_mem
  · rfl

theorem Rel.split (h : Rel S twist c d) (hv : CallerValid c) (hv' : CallerValid d) : callerSplit y d = callerSplit x c := by
  rcases Nat.eq_zero_or_pos c.disk.filling.1 with hp | hp
  · have hb : c.disk.boundary = [] := List.length_eq_zero_iff.mp ((boundary_length c.disk).trans hp)
    simp [callerSplit, h.disks.boundary S.number, hb, frameAt, SlotFrame.lengths]
  · have ha := h.active hv hp
    unfold callerSplit
    rw [h.disks.boundary S.number, h.source, h.target hv hv', ha, Option.getD_map,
      idxOf_map_perm, frameAt_map (by rw [boundary_length]; exact hp), frameMap_lengths]

theorem Rel.trace (h : Rel S twist c d) (hc : Good x c) (hd : Good y d) :
    List.Forall₂ (EventRel S twist) (callerTrace x c) (callerTrace y d) := by
  obtain ⟨hv, hc⟩ := hc
  obtain ⟨hv', hd⟩ := hd
  unfold callerTrace
  rw [h.target hv hv']
  cases ht : c.target x with
  | none => exact .nil
  | some t =>
    have ht' : d.target y = some (S.names t) := by rw [h.target hv hv', ht]; rfl
    have hp : 0 < c.disk.boundary.length := by
      rw [boundary_length]; have := target_perimeter hv (by simp [ht]); omega
    apply traces_related S (6 * (k + 1) + 1) (6 * (l + 1) + 1) _ _ (caller_initial hv ht) (caller_initial hv' ht') hc hd
    · refine ⟨h.disks, ?_⟩
      dsimp only
      rw [h.disks.boundary S.number, h.source, idxOf_map_perm, frameAt_map hp]
    · exact h.blue
    · have hh := Fintype.card_le_of_injective c.disk.dart hv.1
      rw [P70.tutteSide_card] at hh
      exact Nat.lt_succ_of_le hh
    · have hh := Fintype.card_le_of_injective d.disk.dart hv'.1
      rw [P70.tutteSide_card] at hh
      exact Nat.lt_succ_of_le hh

theorem Rel.steps (h : Rel S twist c d) (hc : Good x c) (hd : Good y d) : callerSteps x c = callerSteps y d :=
  forall₂_map_eq (h.trace hc hd) _ _ (fun _ _ he => he.1)

theorem Rel.path (h : Rel S twist c d) (hc : Good x c) (hd : Good y d) (P : ℝ) : callerPath x c P = callerPath y d P := by
  rw [P661.callerPath_eq, P661.callerPath_eq]
  congr 1
  funext i
  have h1 := P661.callerSides_run x c i
  have h2 := P661.callerSides_run y d i
  rw [h.split hc.1 hd.1, ← h.steps hc hd, h1] at h2
  exact Option.some.inj h2

/-- The place of a label on the rim is the same. -/
theorem LabRel.index {D : EmbeddedDisk (ST1.representative x.1.1)} {E : EmbeddedDisk (ST1.representative y.1.1)}
    (hD : DiskRel S.rel D E) {o o' : Option ℕ} (h : LabRel S D E o o') :
    o'.map (E.boundary.idxOf ·) = o.map (D.boundary.idxOf ·) := by
  rcases h with rfl | ⟨t, s, rfl, rfl, h1, h2⟩
  · rw [Option.map_map, hD.boundary S.number]
    congr 1
    funext t
    exact idxOf_map_perm S.names _ t
  · simp only [Option.map_some, Option.some.injEq]
    rw [P661.idx_out _ h1.not_mem, P661.idx_out _ h2.not_mem]
    exact (congrArg Sigma.fst hD.choose).symm

theorem Rel.node (h : Rel S twist c d) (hc : Good x c) (hd : Good y d) (b : ℕ) (P unit : ℝ) :
    callerNode x c b P unit = callerNode y d b P unit := by
  have hlen : (callerTrace x c).length = (callerTrace y d).length := (h.trace hc hd).length_eq
  have hvol : diskVolume c.disk.filling.2 = diskVolume d.disk.filling.2 :=
    congrArg (fun F : Filling => diskVolume F.2) h.disks.choose
  have hl := fun j => (h.lab j).index h.disks
  unfold callerNode
  refine Prod.ext rfl (Prod.ext h.positive.symm (Prod.ext h.dir (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_
    (Prod.ext (h.path hc hd P) (Prod.ext ?_ ?_)))))))
  · dsimp only
    rw [h.fresh, h.per]
    split_ifs with hh
    · exact h.seed hh.2 hh.1
    · rfl
  · dsimp only; rw [hlen]
  · dsimp only; rw [hvol]
  · dsimp only
    funext j
    have := hl j
    rw [h.per]
    cases h1 : c.targetAt x j <;> cases h2 : d.targetAt y j <;> simp_all
  · dsimp only
    funext j
    have e1 := hl j.unpair.1
    have e2 := hl j.unpair.2
    cases h1 : c.targetAt x j.unpair.1 <;> cases h2 : d.targetAt y j.unpair.1 <;>
      cases h3 : c.targetAt x j.unpair.2 <;> cases h4 : d.targetAt y j.unpair.2 <;> simp_all

end CriticalFK.P1589
