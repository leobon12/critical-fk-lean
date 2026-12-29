import CriticalFK.P1596Steps
import CriticalFK.P659

/-! P1596: under the Palm law the two sides, explored by step numbers, are two capped disks with independent
tapes, independent of the cut. The coordinates are chosen as in P659Transport, for another property. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal
namespace CriticalFK.P1596
open I01 S03 S48 ST1 P659
open P1302 (stepCaller codeOf)

/-- Both sides of the cut and their capped disks give the same codes along step numbers. -/
def StepMatch (x : PalmSample) (c : P191.CutCode) (U : Bool → Seeds) : Prop :=
  ∃ D : Bool → EmbeddedDisk (representative x.2.1.1.1), embeddedCut (markedLoop x) = some (D false, D true) ∧
    ∀ side : Bool, 0 < (codeDisk c side).1 → ∃ J, joinedDisk (codeDisk c side).2 = some J ∧
      ∀ a e, stepCaller x.2.1 (freshCaller x.2.1 (D side) true) a = some e →
        ∃ e', stepCaller (seeded J (U side)) (startCaller J (U side) none) a = some e' ∧
          ∀ L E s t, codeOf (seeded J (U side)) e' L E s t = codeOf x.2.1 e L E s t

def GoodKeys (k : ℕ) (M : ST1.F (ST4.size k)) (t : Flag (ST4.size k)) (f : ThreeKeys → SeedKey) : Prop :=
  Function.Injective f ∧ f (none,(0,[],0))=(0,[],physicalLoopKey (representative M) t) ∧
  (t.2=false → ∀ (y : Sample (ST4.size k)), y.1=M → ∀ u : Seeds,
    StepMatch ⟨k,(y,u),t⟩ (readCode ⟨k,(y,u),t⟩) (fun s => groupSeeds f u (some s)))

theorem side_steps {x : PalmSample} {c : P191.CutCode}
    {e : TutteSide (ST1.representative x.2.1.1.1) ≃ RingDart c.2.2.1 c.2.2.2}
    (s : Bool) (A : SideData (ringDisk e x.2.2 s)) (u : Seeds)
    (hu : ∀ q v, localKeys A.loopsMap A.births q=some v → u q=x.2.1.2 v)
    (a : List ℕ) {b} (hb : stepCaller x.2.1 (freshCaller x.2.1 (ringDisk e x.2.2 s) true) a = some b) :
    ∃ b', stepCaller (seeded A.cap u) (startCaller A.cap u none) a = some b' ∧
      ∀ L E s t, codeOf (seeded A.cap u) b' L E s t = codeOf x.2.1 b L E s t := by
  let S := A.across u hu
  have hM := A.marked u hu
  have hr : DiskRel S.rel (ringDisk e x.2.2 s) A.cap.interior := ⟨rfl,fun b => ⟨b,rfl,rfl⟩⟩
  have hb' : A.cap.interior.blue=((!(ringDisk e x.2.2 s).blue) ^^ (ringDisk e x.2.2 s).blue) := by
    cases s <;> rfl
  obtain ⟨b', h1, h2, h3, h4, h5, h6⟩ := step_related hM a (fresh_related hM hr hb' true)
    (P656.fresh_valid _ A.injective true)
    (P656.fresh_valid _ (A.cap.darts.symm.injective.comp (Sum.inl_injective.comp Sum.inl_injective)) true)
    A.located (cap_located A.exact) hb
  exact ⟨b', h1, code_related h2 h3 h4 h5 h6⟩

theorem goodKeys_exists (hr : U3_ring) (k : ℕ) (M : ST1.F (ST4.size k))
    (t : Flag (ST4.size k)) : ∃ f, GoodKeys k M t f := by
  by_cases ht : t.2=false
  · let x : PalmSample := ⟨k,(⟨M,ST1.cornerMarks _⟩,fun _ => 0),t⟩
    obtain ⟨e,hcut,he⟩ := chosen_cut hr x ht
    obtain ⟨i,hi,h0⟩ := hcut.2.2.2.2.2.2.2
    have H := ringSides_of_cut e hcut.2.1 hcut.1 hcut.2.2.2.2.1
      hcut.2.2.2.2.2.1 hcut.2.2.2.2.2.2.1 h0
    refine ⟨H.keys,H.keys_injective,H.keys_central,?_⟩
    intro _ y hy u
    rcases y with ⟨N,marks⟩
    dsimp only at hy
    subst N
    refine ⟨ringDisk e t, he, ?_⟩
    intro s hp
    refine ⟨(H.data s hp).cap,H.data_cap s hp,?_⟩
    intro a b hb
    apply side_steps (x:=⟨k,(⟨M,marks⟩,u),t⟩) s (H.data s hp)
      (fun q => groupSeeds H.keys u (some s) q) ?_ a hb
    intro q v hv
    change u (H.keys (some s,q))=u v
    rw [H.keys_side s hp hv]
  · let L : Bool → ℕ → Option ℕ := fun _ _ => none
    let B : Bool → List ℕ → Option (List ℕ) := fun _ _ => none
    let g := partialKeys (physicalLoopKey (representative M) t) L B
    refine ⟨completeKeys g,?_,?_,fun h => (ht h).elim⟩
    · apply completeKeys_injective
      · apply partialKeys_injective <;> simp [L,B]
      · exact fun _ _ => partialKeys_channel _ _ _
    · apply completeKeys_some
      simp [g,partialKeys]

def keys (hr : U3_ring) (k : ℕ) (M : ST1.F (ST4.size k))
    (t : Flag (ST4.size k)) : ThreeKeys → SeedKey := (goodKeys_exists hr k M t).choose

theorem keys_good (hr : U3_ring) (k : ℕ) (M : ST1.F (ST4.size k))
    (t : Flag (ST4.size k)) : GoodKeys k M t (keys hr k M t) :=
  (goodKeys_exists hr k M t).choose_spec

def tapes (hr : U3_ring) (x : PalmSample) : Bool → Seeds :=
  fun s => groupSeeds (keys hr x.1 x.2.1.1.1 x.2.2) x.2.1.2 (some s)

theorem tapes_match (hr : U3_ring) (x : PalmSample) (ht : x.2.2.2=false) :
    StepMatch x (readCode x) (tapes hr x) :=
  (keys_good hr x.1 x.2.1.1.1 x.2.2).2.2 ht x.2.1.1 rfl x.2.1.2

theorem tapes_measurable (hr : U3_ring) : Measurable (tapes hr) := by
  refine measurable_pi_iff.mpr fun s => measurable_pi_iff.mpr fun q => ?_
  exact readSeed_measurable (fun k M t => keys hr k M t (some s,q))

theorem tapes_law (hr : U3_ring) (k : ℕ) (y : Sample (ST4.size k)) (t : Flag (ST4.size k)) :
    seedsLaw.map (fun u => tapes hr ⟨k,(y,u),t⟩) = Measure.pi fun _ : Bool => seedsLaw := by
  have : IsProbabilityMeasure seedsLaw := seeds_probability
  have : IsProbabilityMeasure fairBit := fairBit_probability
  have hk := (keys_good hr k y.1 t).1
  have h1 : Measurable fun u : Seeds => fun s : Bool => groupSeeds (keys hr k y.1 t) u (some s) :=
    measurable_pi_iff.2 fun s => (measurable_pi_apply (some s)).comp (groupSeeds_measurable _)
  have h := congrArg (fun μ : Measure (Bool × (Bool → Seeds)) => μ.map Prod.snd) (sign_groups_law hk)
  simp only [Measure.map_snd_prod, measure_univ, one_smul] at h
  have h2 : Measurable fun u : Seeds => (coin (u (keys hr k y.1 t (none,(0,[],0)))),
      fun s : Bool => groupSeeds (keys hr k y.1 t) u (some s)) :=
    (coin_measurable.comp (measurable_pi_apply _)).prodMk h1
  exact (Measure.map_map measurable_snd h2).symm.trans h

/-- Joint law of the cut and of the two tapes. -/
theorem joint_law (hr : U3_ring) {P : ℝ} (hP : 0 < P) :
    (pairLaw P).map (fun x => (readCode x, tapes hr x)) =
      (mixedCode P).prod (Measure.pi fun _ : Bool => seedsLaw) := by
  have : IsProbabilityMeasure seedsLaw := seeds_probability
  exact pairLaw_independent hr hP (tapes hr) (tapes_measurable hr) _ (tapes_law hr)

end CriticalFK.P1596
