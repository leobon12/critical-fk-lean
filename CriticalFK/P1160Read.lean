import CriticalFK.P660Cut
import CriticalFK.P912Code

/-! P1160: what a side of the freely mixed pair shows at one address (split, word, volume) is a function
of the code of the cut and of the seeds of this side, also at the addresses which are absent. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal CriticalFK.P912
namespace CriticalFK.P1160
open I01 S03 S48 ST1 P659

variable {k l : ℕ} {x : FiniteSample k} {y : FiniteSample l} {S : Across x y}
  {twist : Bool} {c : FanCaller (ST1.representative x.1.1)}
  {d : FanCaller (ST1.representative y.1.1)}

/-- `P659.descend_related` from the first map to the second one. -/
theorem descend_forward (hM : Marked S twist) (a : List ℕ)
    (h : CallerRel S twist c d) (hv : P656.CallerValid c) (hv' : P656.CallerValid d)
    (hc : Located c.disk) (hd : Located d.disk)
    {e : FanCaller (ST1.representative x.1.1)} (he : descendCaller x c a = some e) :
    ∃ e', descendCaller y d a = some e' := by
  induction a generalizing c d with
  | nil => exact ⟨d, rfl⟩
  | cons i a ih =>
    simp only [descendCaller, Option.bind_eq_some_iff] at he
    obtain ⟨f, hf, he⟩ := he
    have hrel := forall₂_get (children_direction hM h hv hv' hc hd) i
    rw [hf] at hrel
    generalize hq : (callerChildren y d)[i]? = o at hrel
    cases hrel with
    | some hff =>
      rename_i f'
      obtain ⟨e', he'⟩ := ih hff.1 (P656.child_valid hv (List.mem_of_getElem? hf))
        (P656.child_valid hv' (List.mem_of_getElem? hq)) (child_located hc (List.mem_of_getElem? hf))
        (child_located hd (List.mem_of_getElem? hq)) he
      exact ⟨e', by simp only [descendCaller, hq, Option.bind]; exact he'⟩

/-- Split, word and volume of a caller. -/
abbrev Val := S08.SideLengths × List F14.Step × ℕ

def valOf {k : ℕ} (x : FiniteSample k) (c : FanCaller (ST1.representative x.1.1)) : Val :=
  (callerSplit x c, callerSteps x c, diskVolume c.disk.filling.2)

/-- The same values at every address of the two encodings of a side. -/
theorem side_values {x : PalmSample} {c : P191.CutCode}
    {e : TutteSide (ST1.representative x.2.1.1.1) ≃ RingDart c.2.2.1 c.2.2.2}
    (hcut : embeddedCut (markedLoop x) = some (ringDisk e x.2.2 false, ringDisk e x.2.2 true))
    (s : Bool) (A : SideData (ringDisk e x.2.2 s)) (u : Seeds)
    (hu : ∀ q v, localKeys A.loopsMap A.births q = some v → u q = x.2.1.2 v) (a : List ℕ) :
    (finiteCaller x (sideAddress s a)).map (valOf x.2.1) = (capFan A.cap u a).map (valOf (seeded A.cap u)) := by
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
    simp only [Option.map_some, Option.some.injEq, valOf, Prod.mk.injEq]
    refine ⟨(hrel.split hv hv').symm, hrel.steps hv hv' hl hl', ?_⟩
    exact congrArg (fun D : S08.Filling => diskVolume D.2) hrel.disks.choose
  | none =>
    cases hc' : descendCaller x.2.1 (freshCaller x.2.1 (ringDisk e x.2.2 s) true) a with
    | none => rfl
    | some c₀ =>
      obtain ⟨e', he'⟩ := descend_forward hM a hroot v1 v2 A.located (cap_located A.exact) hc'
      have : capFan A.cap u a = some e' := he'
      rw [hc] at this
      cases this

/-- The value read from the capped disk of a filling. -/
def capVal (a : List ℕ) (D : S08.Filling) (u : Seeds) : Option Val :=
  match joinedDisk D.2 with
  | none => none
  | some J => (capFan J u a).map (valOf (seeded J u))

def GoodKeys (k : ℕ) (M : ST1.F (ST4.size k)) (t : Flag (ST4.size k)) (f : ThreeKeys → SeedKey) : Prop :=
  Function.Injective f ∧ f (none, (0, [], 0)) = (0, [], physicalLoopKey (representative M) t) ∧
  (t.2 = false → ∀ (y : Sample (ST4.size k)), y.1 = M → ∀ u : Seeds, ∀ s : Bool,
    0 < (codeDisk (readCode ⟨k, (y, u), t⟩) s).1 → ∀ a,
      (finiteCaller ⟨k, (y, u), t⟩ (sideAddress s a)).map (valOf (y, u)) =
        capVal a (codeDisk (readCode ⟨k, (y, u), t⟩) s) (groupSeeds f u (some s)))

theorem goodKeys_exists (hr : U3_ring) (k : ℕ) (M : ST1.F (ST4.size k)) (t : Flag (ST4.size k)) : ∃ f, GoodKeys k M t f := by
  by_cases ht : t.2 = false
  · let x : PalmSample := ⟨k, (⟨M, ST1.cornerMarks _⟩, fun _ => 0), t⟩
    obtain ⟨e, hcut, he⟩ := chosen_cut hr x ht
    obtain ⟨i, hi, h0⟩ := hcut.2.2.2.2.2.2.2
    have H := ringSides_of_cut e hcut.2.1 hcut.1 hcut.2.2.2.2.1 hcut.2.2.2.2.2.1 hcut.2.2.2.2.2.2.1 h0
    refine ⟨H.keys, H.keys_injective, H.keys_central, ?_⟩
    intro _ y hy u s hp a
    rcases y with ⟨N, marks⟩
    dsimp only at hy
    subst N
    have hu : ∀ q v, localKeys (H.data s hp).loopsMap (H.data s hp).births q = some v → groupSeeds H.keys u (some s) q = u v := by
      intro q v hv
      change u (H.keys (some s, q)) = u v
      rw [H.keys_side s hp hv]
    refine (side_values (x := ⟨k, (⟨M, marks⟩, u), t⟩) he s (H.data s hp) (fun q => groupSeeds H.keys u (some s) q) hu a).trans ?_
    have hJ : joinedDisk (codeDisk (readCode ⟨k, (⟨M, marks⟩, u), t⟩) s).2 = some (H.data s hp).cap := H.data_cap s hp
    unfold capVal
    rw [hJ]
    rfl
  · obtain ⟨f, h1, h2, -⟩ := P659.goodKeys_exists hr k M t
    exact ⟨f, h1, h2, fun h => (ht h).elim⟩

def keys (hr : U3_ring) (k : ℕ) (M : ST1.F (ST4.size k)) (t : Flag (ST4.size k)) : ThreeKeys → SeedKey := (goodKeys_exists hr k M t).choose

theorem keys_good (hr : U3_ring) (k : ℕ) (M : ST1.F (ST4.size k)) (t : Flag (ST4.size k)) : GoodKeys k M t (keys hr k M t) :=
  (goodKeys_exists hr k M t).choose_spec

/-- The seeds of the two sides. -/
def tapes (hr : U3_ring) (x : PalmSample) : Bool → Seeds := fun s => groupSeeds (keys hr x.1 x.2.1.1.1 x.2.2) x.2.1.2 (some s)

theorem tapes_measurable (hr : U3_ring) : Measurable (tapes hr) := by
  refine measurable_pi_iff.mpr fun s => measurable_pi_iff.mpr fun q => ?_
  exact readSeed_measurable (fun k M t => keys hr k M t (some s, q))

/-- Code and seeds are independent. -/
theorem code_tapes_law (hr : U3_ring) {P : ℝ} (hP : 0 < P) :
    (pairLaw P).map (fun x => (readCode x, tapes hr x)) = (mixedCode P).prod (Measure.pi fun _ : Bool => seedsLaw) := by
  have : IsProbabilityMeasure seedsLaw := seeds_probability
  have : IsProbabilityMeasure fairBit := fairBit_probability
  refine pairLaw_independent hr hP (tapes hr) (tapes_measurable hr) _ fun k y t => ?_
  have h := sign_groups_law (keys_good hr k y.1 t).1
  have h2 := congrArg (fun μ => μ.map Prod.snd) h
  rw [Measure.map_snd_prod, measure_univ, one_smul] at h2
  rw [← h2, Measure.map_map measurable_snd]
  · rfl
  · refine Measurable.prodMk ?_ ?_
    · exact coin_measurable.comp (measurable_pi_apply _)
    · refine measurable_pi_iff.mpr fun s => measurable_pi_iff.mpr fun q => measurable_pi_apply _

/-- Perimeter of a side and what is seen at one address; the discrete sigma algebra. -/
def Obs := ℕ × Option Val
instance : MeasurableSpace Obs := ⊤
instance : DiscreteMeasurableSpace Obs := ⟨fun _ => trivial⟩
instance : Countable Obs := inferInstanceAs (Countable (ℕ × Option Val))

/-- What side `s` shows at the address `a`. -/
def sideVal (s : Bool) (a : List ℕ) (x : PalmSample) : Obs :=
  ((codeDisk (readCode x) s).1, if 0 < (codeDisk (readCode x) s).1 then (finiteCaller x (sideAddress s a)).map (valOf x.2.1) else none)

def codeVal (a : List ℕ) (D : S08.Filling) (u : Seeds) : Obs :=
  (D.1, if 0 < D.1 then capVal a D u else none)

theorem sideVal_eq (hr : U3_ring) (s : Bool) (a : List ℕ) (x : PalmSample) (ht : x.2.2.2 = false) :
    sideVal s a x = codeVal a (codeDisk (readCode x) s) (tapes hr x s) := by
  unfold sideVal codeVal
  split_ifs with h
  · exact congrArg (Prod.mk _) ((keys_good hr x.1 x.2.1.1.1 x.2.2).2.2 ht x.2.1.1 rfl x.2.1.2 s h a)
  · rfl

/-- The same reading, from code and seeds; it is measurable. -/
def obs (hr : U3_ring) (s : Bool) (a : List ℕ) (x : PalmSample) : Obs :=
  codeVal a (codeDisk (readCode x) s) (tapes hr x s)

theorem codeVal_measurable (a : List ℕ) (D : S08.Filling) : Measurable (codeVal a D) := by
  intro T _
  change MeasurableSet {u | codeVal a D u ∈ T}
  unfold codeVal
  by_cases h : 0 < D.1
  · simp only [ite_eq_left h]
    unfold capVal
    cases hJ : joinedDisk D.2 with
    | none => exact MeasurableSet.const (((D.1, none) : Obs) ∈ T)
    | some J =>
      have h2 : {u : Seeds | ((D.1, (capFan J u a).map (valOf (seeded J u))) : Obs) ∈ T} =
          ⋃ o : Option (P912.JCl J), {u | fanFrom J u none a = o} ∩
            {u | ((D.1, o.map (valOf (seeded J u))) : Obs) ∈ T} := by
        ext u
        simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff]
        exact ⟨fun h => ⟨_, rfl, h⟩, fun ⟨o, h, h'⟩ => by rw [← h] at h'; exact h'⟩
      change MeasurableSet {u : Seeds | ((D.1, (capFan J u a).map (valOf (seeded J u))) : Obs) ∈ T}
      rw [h2]
      refine .iUnion fun o => (P912.fanFrom_measurable J none a (MeasurableSet.of_discrete (s := {o}))).inter ?_
      cases o with
      | none => exact MeasurableSet.const (((D.1, none) : Obs) ∈ T)
      | some c =>
        have h3 : {u : Seeds | ((D.1, (some c).map (valOf (seeded J u))) : Obs) ∈ T} =
            ⋃ r : P912.Rec J 0, {u | P912.record J 0 u c = r} ∩
              {_u | ((D.1, some (r.2.2.1, r.2.2.2.1, diskVolume c.disk.filling.2)) : Obs) ∈ T} := by
          ext u
          simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff]
          exact ⟨fun h => ⟨_, rfl, h⟩, fun ⟨o, h, h'⟩ => by rw [← h] at h'; exact h'⟩
        rw [h3]
        exact .iUnion fun r => (P912.measurableSet_record J 0 c r).inter (.const _)
  · simp only [ite_eq_right h]
    exact .const _

theorem pairVal_measurable (s : Bool) (a : List ℕ) :
    Measurable fun z : P191.CutCode × (Bool → Seeds) => codeVal a (codeDisk z.1 s) (z.2 s) :=
  measurable_from_prod_countable_right fun c =>
    (codeVal_measurable a (codeDisk c s)).comp (measurable_pi_apply (X := fun _ : Bool => Seeds) s)

theorem obs_measurable (hr : U3_ring) (s : Bool) (a : List ℕ) : Measurable (obs hr s a) :=
  (pairVal_measurable s a).comp (readCode_measurable.prodMk (tapes_measurable hr))

end CriticalFK.P1160
