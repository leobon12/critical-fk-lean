import CriticalFK.P1160Read
import CriticalFK.P1160Conv
import CriticalFK.P1691Slim

/-! P1691: one side of the finite tree is a function of the disk of this side and of independent seeds. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal CriticalFK.P912
namespace CriticalFK.P1691
open I01 S03 S48 ST1 P659

/-- The slim node of a caller. -/
def slimOf (P unit : ℝ) {k : ℕ} (x : FiniteSample k) (o : Option (FanCaller (ST1.representative x.1.1))) : Slim :=
  match o with
  | none => noNode
  | some c => slimNode (callerNode x c 0 P unit)

/-- The slim tree read from a disk and its seeds. -/
def capSlim (P unit : ℝ) (x : FanInput) : SideTree := fun a =>
  match joinedDisk x.1.2 with
  | none => noNode
  | some J => slimOf P unit (seeded J x.2) (capFan J x.2 a)

theorem side_finite (x : PalmSample) (P unit : ℝ) (s : Bool) (a : List ℕ) :
    side (finitePrimary x P unit) s a = slimOf P unit x.2.1 (finiteCaller x (sideAddress s a)) := by
  unfold side finitePrimary slimOf slim
  cases finiteCaller x (sideAddress s a) <;> rfl

theorem slim_related {k l : ℕ} {x : FiniteSample k} {y : FiniteSample l} {S : Across x y} {twist : Bool}
    {c : FanCaller (ST1.representative x.1.1)} {d : FanCaller (ST1.representative y.1.1)} (hM : Marked S twist) (h : CallerRel S twist c d)
    (hv : P656.CallerValid c) (hv' : P656.CallerValid d) (hl : Located c.disk) (hl' : Located d.disk) (hp : 0 < c.disk.filling.1) (P unit : ℝ) :
    slimNode (callerNode x c 0 P unit) = slimNode (callerNode y d 0 P unit) := by
  have h1 : (if c.fresh ∧ 0 < c.disk.filling.1 then sourceSeed x.2 c.disk.key else 0) =
      if d.fresh ∧ 0 < d.disk.filling.1 then sourceSeed y.2 d.disk.key else 0 := by
    rw [h.fresh, h.per, (hM.seeds _ _ h.disks h.blue hp).1]
  have h2 : diskVolume c.disk.filling.2 = diskVolume d.disk.filling.2 :=
    congrArg (fun D : S08.Filling => diskVolume D.2) h.disks.choose
  have h3 : callerPath x c P = callerPath y d P := by
    rw [← P1160.pathOf_caller, ← P1160.pathOf_caller, h.split hv hv', h.steps hv hv' hl hl']
  have h4 : ∀ j, place (match c.targetAt x j with
      | none => .inl ()
      | some slot => .inr ((c.disk.boundary.idxOf slot : ℝ) / c.disk.filling.1)) = place (match d.targetAt y j with
      | none => .inl ()
      | some slot => .inr ((d.disk.boundary.idxOf slot : ℝ) / d.disk.filling.1)) := by
    intro j
    rw [h.targetAt hp, h.per]
    cases c.targetAt x j with
    | none => rfl
    | some t =>
      simp only [Option.map_some]
      rw [h.disks.boundary S.number, idxOf_map_perm]
  refine Prod.ext rfl (Prod.ext h1 (Prod.ext ?_ (Prod.ext ?_ (funext h4))))
  · exact congrArg (fun v : ℕ => ENNReal.ofReal (unit * (v : ℝ))) h2
  · exact congrArg (fun q : S12.SidePath => q 0 0 + q 0 1) h3

/-- The slim nodes at every address of the two encodings of a side. -/
theorem side_slim {x : PalmSample} {c : P191.CutCode}
    {e : TutteSide (ST1.representative x.2.1.1.1) ≃ RingDart c.2.2.1 c.2.2.2}
    (hcut : embeddedCut (markedLoop x) = some (ringDisk e x.2.2 false, ringDisk e x.2.2 true))
    (s : Bool) (A : SideData (ringDisk e x.2.2 s)) (u : Seeds)
    (hu : ∀ q v, localKeys A.loopsMap A.births q = some v → u q = x.2.1.2 v) (a : List ℕ)
    (hp : ∀ c, finiteCaller x (sideAddress s a) = some c → 0 < c.disk.filling.1) (P unit : ℝ) :
    slimOf P unit x.2.1 (finiteCaller x (sideAddress s a)) = slimOf P unit (seeded A.cap u) (capFan A.cap u a) := by
  let S := A.across u hu
  have hM := A.marked u hu
  have hr : DiskRel S.rel (ringDisk e x.2.2 s) A.cap.interior := ⟨rfl, fun b => ⟨b, rfl, rfl⟩⟩
  have hb : A.cap.interior.blue = ((!(ringDisk e x.2.2 s).blue) ^^ (ringDisk e x.2.2 s).blue) := by cases s <;> rfl
  have hroot := fresh_related hM hr hb true
  have v1 := P656.fresh_valid (x := x.2.1) (ringDisk e x.2.2 s) A.injective true
  have v2 := P656.fresh_valid (x := seeded A.cap u) A.cap.interior
    (A.cap.darts.symm.injective.comp (Sum.inl_injective.comp Sum.inl_injective)) true
  rw [finiteCaller_cut hcut s a] at hp ⊢
  cases hc : capFan A.cap u a with
  | some c' =>
    obtain ⟨c₀, hc₀, hrel, hv, hl, hv', hl', -⟩ := descend_related hM a hroot v1 v2 A.located (cap_located A.exact) hc
    rw [hc₀]
    exact slim_related hM hrel hv hv' hl hl' (hp c₀ hc₀) P unit
  | none =>
    cases hc' : descendCaller x.2.1 (freshCaller x.2.1 (ringDisk e x.2.2 s) true) a with
    | none => rfl
    | some c₀ =>
      obtain ⟨e', he'⟩ := P1160.descend_forward hM a hroot v1 v2 A.located (cap_located A.exact) hc'
      have : capFan A.cap u a = some e' := he'
      rw [hc] at this
      cases this

/-- Split, word and perimeter of a caller. -/
abbrev Seen3 := S08.SideLengths × List F14.Step × ℕ
def lookOf {k : ℕ} (x : FiniteSample k) (c : FanCaller (ST1.representative x.1.1)) : Seen3 := (callerSplit x c, callerSteps x c, c.disk.filling.1)

/-- Split, word and perimeter at an address of the fan of a disk. -/
def capLook (x : FanInput) (a : List ℕ) : Option Seen3 :=
  match joinedDisk x.1.2 with
  | none => none
  | some J => (capFan J x.2 a).map (lookOf (seeded J x.2))

theorem side_look {x : PalmSample} {c : P191.CutCode}
    {e : TutteSide (ST1.representative x.2.1.1.1) ≃ RingDart c.2.2.1 c.2.2.2}
    (hcut : embeddedCut (markedLoop x) = some (ringDisk e x.2.2 false, ringDisk e x.2.2 true))
    (s : Bool) (A : SideData (ringDisk e x.2.2 s)) (u : Seeds)
    (hu : ∀ q v, localKeys A.loopsMap A.births q = some v → u q = x.2.1.2 v) (a : List ℕ) :
    (finiteCaller x (sideAddress s a)).map (lookOf x.2.1) = (capFan A.cap u a).map (lookOf (seeded A.cap u)) := by
  let S := A.across u hu
  have hM := A.marked u hu
  have hr : DiskRel S.rel (ringDisk e x.2.2 s) A.cap.interior := ⟨rfl, fun b => ⟨b, rfl, rfl⟩⟩
  have hb : A.cap.interior.blue = ((!(ringDisk e x.2.2 s).blue) ^^ (ringDisk e x.2.2 s).blue) := by cases s <;> rfl
  have hroot := fresh_related hM hr hb true
  have v1 := P656.fresh_valid (x := x.2.1) (ringDisk e x.2.2 s) A.injective true
  have v2 := P656.fresh_valid (x := seeded A.cap u) A.cap.interior
    (A.cap.darts.symm.injective.comp (Sum.inl_injective.comp Sum.inl_injective)) true
  rw [finiteCaller_cut hcut s a]
  cases hc : capFan A.cap u a with
  | some c' =>
    obtain ⟨c₀, hc₀, hrel, hv, hl, hv', hl', -⟩ := descend_related hM a hroot v1 v2 A.located (cap_located A.exact) hc
    rw [hc₀]
    simp only [Option.map_some, Option.some.injEq, lookOf, Prod.mk.injEq]
    exact ⟨(hrel.split hv hv').symm, hrel.steps hv hv' hl hl', hrel.per.symm⟩
  | none =>
    cases hc' : descendCaller x.2.1 (freshCaller x.2.1 (ringDisk e x.2.2 s) true) a with
    | none => rfl
    | some c₀ =>
      obtain ⟨e', he'⟩ := P1160.descend_forward hM a hroot v1 v2 A.located (cap_located A.exact) hc'
      have : capFan A.cap u a = some e' := he'
      rw [hc] at this
      cases this

def SlimKeys (k : ℕ) (M : ST1.F (ST4.size k)) (t : Flag (ST4.size k)) (f : ThreeKeys → SeedKey) : Prop :=
  Function.Injective f ∧ (t.2 = false → ∀ (y : Sample (ST4.size k)), y.1 = M → ∀ u : Seeds, ∀ s : Bool,
    0 < (codeDisk (readCode ⟨k, (y, u), t⟩) s).1 → ∀ a,
      (finiteCaller ⟨k, (y, u), t⟩ (sideAddress s a)).map (lookOf (k := k) (y, u)) =
        capLook (codeDisk (readCode ⟨k, (y, u), t⟩) s, groupSeeds f u (some s)) a) ∧
  (t.2 = false → ∀ (y : Sample (ST4.size k)), y.1 = M → ∀ u : Seeds, ∀ s : Bool,
    0 < (codeDisk (readCode ⟨k, (y, u), t⟩) s).1 → ∀ a,
      (∀ c, finiteCaller ⟨k, (y, u), t⟩ (sideAddress s a) = some c → 0 < c.disk.filling.1) → ∀ P unit,
      slimOf P unit (k := k) (y, u) (finiteCaller ⟨k, (y, u), t⟩ (sideAddress s a)) =
        capSlim P unit (codeDisk (readCode ⟨k, (y, u), t⟩) s, groupSeeds f u (some s)) a)

theorem slimKeys_exists (hr : U3_ring) (k : ℕ) (M : ST1.F (ST4.size k)) (t : Flag (ST4.size k)) : ∃ f, SlimKeys k M t f := by
  by_cases ht : t.2 = false
  · let x : PalmSample := ⟨k, (⟨M, ST1.cornerMarks _⟩, fun _ => 0), t⟩
    obtain ⟨e, hcut, he⟩ := chosen_cut hr x ht
    obtain ⟨i, hi, h0⟩ := hcut.2.2.2.2.2.2.2
    have H := ringSides_of_cut e hcut.2.1 hcut.1 hcut.2.2.2.2.1 hcut.2.2.2.2.2.1 hcut.2.2.2.2.2.2.1 h0
    refine ⟨H.keys, H.keys_injective, ?_, ?_⟩
    · intro _ y hy u s hp a
      rcases y with ⟨N, marks⟩
      dsimp only at hy
      subst N
      have hu : ∀ q v, localKeys (H.data s hp).loopsMap (H.data s hp).births q = some v → groupSeeds H.keys u (some s) q = u v := by
        intro q v hv
        change u (H.keys (some s, q)) = u v
        rw [H.keys_side s hp hv]
      refine (side_look (x := ⟨k, (⟨M, marks⟩, u), t⟩) he s (H.data s hp) (fun q => groupSeeds H.keys u (some s) q) hu a).trans ?_
      have hJ : joinedDisk (codeDisk (readCode ⟨k, (⟨M, marks⟩, u), t⟩) s).2 = some (H.data s hp).cap := H.data_cap s hp
      unfold capLook
      dsimp only
      rw [hJ]
      rfl
    intro _ y hy u s hp a hpos P unit
    rcases y with ⟨N, marks⟩
    dsimp only at hy
    subst N
    have hu : ∀ q v, localKeys (H.data s hp).loopsMap (H.data s hp).births q = some v → groupSeeds H.keys u (some s) q = u v := by
      intro q v hv
      change u (H.keys (some s, q)) = u v
      rw [H.keys_side s hp hv]
    refine (side_slim (x := ⟨k, (⟨M, marks⟩, u), t⟩) he s (H.data s hp) (fun q => groupSeeds H.keys u (some s) q) hu a hpos P unit).trans ?_
    have hJ : joinedDisk (codeDisk (readCode ⟨k, (⟨M, marks⟩, u), t⟩) s).2 = some (H.data s hp).cap := H.data_cap s hp
    unfold capSlim
    dsimp only
    rw [hJ]
    rfl
  · obtain ⟨f, h1, -⟩ := P659.goodKeys_exists hr k M t
    exact ⟨f, h1, fun h => (ht h).elim, fun h => (ht h).elim⟩

def skeys (k : ℕ) (M : ST1.F (ST4.size k)) (t : Flag (ST4.size k)) : ThreeKeys → SeedKey := (slimKeys_exists P660.ring_law k M t).choose

theorem skeys_good (k : ℕ) (M : ST1.F (ST4.size k)) (t : Flag (ST4.size k)) : SlimKeys k M t (skeys k M t) :=
  (slimKeys_exists P660.ring_law k M t).choose_spec

/-- The seeds of the two sides. -/
def stapes (x : PalmSample) : Bool → Seeds := fun s => groupSeeds (skeys x.1 x.2.1.1.1 x.2.2) x.2.1.2 (some s)

theorem stapes_measurable : Measurable stapes := by
  refine measurable_pi_iff.mpr fun s => measurable_pi_iff.mpr fun q => ?_
  exact readSeed_measurable (fun k M t => skeys k M t (some s, q))

abbrev twoTapes : Measure (Bool → Seeds) := Measure.pi fun _ : Bool => seedsLaw

/-- Code and seeds are independent. -/
theorem code_stapes_law {P : ℝ} (hP : 0 < P) :
    (pairLaw P).map (fun x => (readCode x, stapes x)) = (mixedCode P).prod twoTapes := by
  have : IsProbabilityMeasure seedsLaw := seeds_probability
  have : IsProbabilityMeasure fairBit := fairBit_probability
  refine pairLaw_independent P660.ring_law hP stapes stapes_measurable _ fun k y t => ?_
  have h := sign_groups_law (skeys_good k y.1 t).1
  have h2 := congrArg (fun μ => μ.map Prod.snd) h
  rw [Measure.map_snd_prod, measure_univ, one_smul] at h2
  unfold twoTapes
  rw [← h2, Measure.map_map measurable_snd]
  · rfl
  · refine Measurable.prodMk ?_ ?_
    · exact coin_measurable.comp (measurable_pi_apply _)
    · refine measurable_pi_iff.mpr fun s => measurable_pi_iff.mpr fun q => measurable_pi_apply _

/-- Disk and seeds of a side. -/
def sideInput (s : Bool) (z : P191.CutCode × (Bool → Seeds)) : FanInput := (codeDisk z.1 s, z.2 s)

theorem sideInput_measurable (s : Bool) : Measurable (sideInput s) :=
  ((measurable_of_countable (fun c => codeDisk c s)).comp measurable_fst).prodMk ((measurable_pi_apply s).comp measurable_snd)

theorem side_eq {x : PalmSample} (ht : x.2.2.2 = false) (s : Bool) (hp : 0 < (codeDisk (readCode x) s).1) (a : List ℕ)
    (h : ∀ c, finiteCaller x (sideAddress s a) = some c → 0 < c.disk.filling.1) (P unit : ℝ) :
    side (finitePrimary x P unit) s a = capSlim P unit (sideInput s (readCode x, stapes x)) a := by
  rw [side_finite]
  exact (skeys_good x.1 x.2.1.1.1 x.2.2).2.2 ht x.2.1.1 rfl x.2.1.2 s hp a h P unit

theorem look_eq {x : PalmSample} (ht : x.2.2.2 = false) (s : Bool) (hp : 0 < (codeDisk (readCode x) s).1) (a : List ℕ) :
    (finiteCaller x (sideAddress s a)).map (lookOf x.2.1) = capLook (sideInput s (readCode x, stapes x)) a :=
  (skeys_good x.1 x.2.1.1.1 x.2.2).2.1 ht x.2.1.1 rfl x.2.1.2 s hp a

/-! Measurability. -/

theorem record_measurable {D : S08.Filling} (J : JoinedDisk D.1 D.2) (N : ℕ) (c : P912.JCl J) {E : Type*} [MeasurableSpace E]
    (g : P912.Rec J N → E) : Measurable fun u : Seeds => g (P912.record J N u c) := by
  intro T _
  have e : (fun u : Seeds => g (P912.record J N u c)) ⁻¹' T = ⋃ r : P912.Rec J N, {u | P912.record J N u c = r} ∩ {_u | g r ∈ T} := by
    ext u; simp
  rw [e]
  exact .iUnion fun r => (P912.measurableSet_record J N c r).inter (.const _)

theorem capSlim_measurable (P unit : ℝ) : Measurable (capSlim P unit) := by
  refine measurable_pi_iff.2 fun a => ?_
  refine measurable_from_prod_countable_right fun D => ?_
  unfold capSlim
  dsimp only
  cases hJ : joinedDisk D.2 with
  | none => exact measurable_const
  | some J =>
    change Measurable fun u : Seeds => slimOf P unit (seeded J u) (fanFrom J u none a)
    refine P912.measurable_varying (B := Slim) (f := fun u (o : Option (P912.JCl J)) => slimOf P unit (seeded J u) o) (fun o => ?_)
      (P912.fanFrom_measurable J none a)
    cases o with
    | none => exact measurable_const
    | some c =>
      have h1 : Measurable fun u : Seeds => if c.fresh ∧ 0 < c.disk.filling.1 then sourceSeed u c.disk.key else 0 := by
        split_ifs
        · exact measurable_pi_apply _
        · exact measurable_const
      have h2 : Measurable fun u : Seeds => callerPath (seeded J u) c P 0 0 + callerPath (seeded J u) c P 0 1 := by
        have h := record_measurable J 0 c fun r => P1160.pathOf P r.2.2.1 r.2.2.2.1 0 0 + P1160.pathOf P r.2.2.1 r.2.2.2.1 0 1
        have e : (fun u : Seeds => callerPath (seeded J u) c P 0 0 + callerPath (seeded J u) c P 0 1) = fun u =>
            P1160.pathOf P (P912.record J 0 u c).2.2.1 (P912.record J 0 u c).2.2.2.1 0 0 +
              P1160.pathOf P (P912.record J 0 u c).2.2.1 (P912.record J 0 u c).2.2.2.1 0 1 := by
          funext u; rw [← P1160.pathOf_caller]; rfl
        rw [e]; exact h
      have h3 : ∀ j, Measurable fun u : Seeds => place (match c.targetAt (seeded J u) j with
          | none => .inl ()
          | some slot => .inr ((c.disk.boundary.idxOf slot : ℝ) / c.disk.filling.1)) := fun j =>
        record_measurable J (j + 1) c fun r => place (match r.2.2.2.2 (Fin.last j) with
          | none => .inl ()
          | some slot => .inr ((c.disk.boundary.idxOf slot : ℝ) / c.disk.filling.1))
      exact measurable_const.prodMk (h1.prodMk ((measurable_const (a := ENNReal.ofReal (unit * (diskVolume c.disk.filling.2 : ℝ)))).prodMk
        (h2.prodMk (measurable_pi_iff.2 h3))))

/-- Perimeter at an address, 0 if there is no disk. -/
def capSize (a : List ℕ) (x : FanInput) : ℕ := ((capLook x a).map (·.2.2)).getD 0

theorem capSize_measurable (a : List ℕ) : Measurable (capSize a) := by
  refine measurable_from_prod_countable_right fun D => ?_
  unfold capSize capLook
  dsimp only
  cases hJ : joinedDisk D.2 with
  | none => exact measurable_const
  | some J =>
    change Measurable fun u : Seeds => (((fanFrom J u none a).map (lookOf (seeded J u))).map (·.2.2)).getD 0
    have e : (fun u : Seeds => (((fanFrom J u none a).map (lookOf (seeded J u))).map (·.2.2)).getD 0) =
        fun u => (fun o : Option (P912.JCl J) => (o.map fun c => c.disk.filling.1).getD 0) (fanFrom J u none a) := by
      funext u; cases fanFrom J u none a <;> rfl
    rw [e]
    exact (Measurable.of_discrete (f := fun o : Option (P912.JCl J) => (o.map fun c => c.disk.filling.1).getD 0)).comp (P912.fanFrom_measurable J none a)

end CriticalFK.P1691
