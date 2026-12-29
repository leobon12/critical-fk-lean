import CriticalFK.P1920Defs

/-! P1920: what a side of the map shows, its capped disk shows, and the other way round; the two tapes of the sides, their
law, and a map with prescribed tapes. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P1920
open I01 S03 S08 S48 P656 P659
open P1302 (callers entered readsTarget stepCaller codeOf CallerCode setTape)
open P1596 (sideOf stepAddr sideRoot sideCallers theCode detached_mem step_related code_related)

section
variable {k l : ℕ} {x : FiniteSample k} {y : FiniteSample l} {S : Across x y}
  {twist : Bool} {c : FanCaller (ST1.representative x.1.1)}
  {d : FanCaller (ST1.representative y.1.1)}

/-- `P1596.step_related`, from the second map to the first one. -/
theorem step_back (hM : Marked S twist) (a : List ℕ) (h : CallerRel S twist c d) (hv : CallerValid c)
    (hv' : CallerValid d) (hc : Located c.disk) (hd : Located d.disk) {e'} (he : stepCaller y d a = some e') :
    ∃ e, stepCaller x c a = some e ∧ CallerRel S twist e e' ∧ CallerValid e ∧ CallerValid e' ∧
      Located e.disk ∧ Located e'.disk := by
  induction a generalizing c d with
  | nil => cases he; exact ⟨c, rfl, h, hv, hv', hc, hd⟩
  | cons i a ih =>
    obtain ⟨b', hb', he⟩ := Option.bind_eq_some_iff.1 he
    have hr := forall₂_get (h.trace hv hv' hc hd) i
    rw [hb'] at hr
    generalize hb : (callerTrace x c)[i]? = o at hr
    cases hr with
    | some hr =>
      rename_i b
      have hp : 0 < c.disk.filling.1 := by
        by_contra h0
        rw [caller_trace_zero hv (by omega)] at hb
        simp at hb
      have hm := detached_mem (List.mem_of_getElem? hb)
      have hm' := detached_mem (List.mem_of_getElem? hb')
      obtain ⟨e, h1, h2⟩ := ih (detached_related hM h hp hr) (child_valid hv hm) (child_valid hv' hm')
        (child_located hc hm) (child_located hd hm') he
      exact ⟨e, Option.bind_eq_some_iff.2 ⟨b, hb, h1⟩, h2⟩

theorem slots_related (h : CallerRel S twist c d) (hp : 0 < c.disk.filling.1) (n : ℕ) : slotsOf y d n = slotsOf x c n := by
  unfold slotsOf
  refine List.map_congr_left fun j _ => ?_
  rw [h.targetAt hp, h.rim, Option.map_map]
  congr 2
  funext t
  exact idxOf_map_perm S.names _ _

variable {f : FiniteChartCode} {P : ℝ} {m : MosaicMarks} {w : PalmSample}

/-- Corresponding root callers show the same. -/
theorem shown_iff (hM : Marked S twist) (h : CallerRel S twist c d) (hv : CallerValid c)
    (hv' : CallerValid d) (hc : Located c.disk) (hd : Located d.disk) {a : S12.Address} (hp : 0 < (theCode f w P m a).size) :
    Shown f P m w x c a ↔ Shown f P m w y d a := by
  constructor
  · rintro ⟨e, h1, h2, h3, h4⟩
    obtain ⟨e', g1, g2, g3, g4, g5, g6⟩ := step_related hM _ h hv hv' hc hd h1
    have hpe : 0 < e.disk.filling.1 := by rw [← h2] at hp; exact hp
    exact ⟨e', g1, (code_related g2 g3 g4 g5 g6 _ _ _ _).trans h2, g2.fresh.trans h3,
      fun hf => (slots_related g2 hpe _).trans (h4 hf)⟩
  · rintro ⟨e', h1, h2, h3, h4⟩
    obtain ⟨e, g1, g2, g3, g4, g5, g6⟩ := step_back hM _ h hv hv' hc hd h1
    have h2' := (code_related g2 g3 g4 g5 g6 _ _ _ _).symm.trans h2
    have hpe : 0 < e.disk.filling.1 := by rw [← h2'] at hp; exact hp
    exact ⟨e, g1, h2', g2.fresh.symm.trans h3, fun hf => (slots_related g2 hpe _).symm.trans (h4 hf)⟩
end

/-! The tapes. -/
def GoodKeys (k : ℕ) (M : ST1.F (ST4.size k)) (t : ST1.Flag (ST4.size k)) (f : ThreeKeys → SeedKey) : Prop :=
  Function.Injective f ∧ f (none,(0,[],0))=(0,[],physicalLoopKey (ST1.representative M) t) ∧
  (t.2=false → ∀ (y : ST1.Sample (ST4.size k)), y.1=M → ∀ u : Seeds,
    SideMatch ⟨k,(y,u),t⟩ (readCode ⟨k,(y,u),t⟩) (fun s => groupSeeds f u (some s)))

theorem side_match {x : PalmSample} {c : P191.CutCode}
    {e : TutteSide (ST1.representative x.2.1.1.1) ≃ RingDart c.2.2.1 c.2.2.2}
    (s : Bool) (A : SideData (ringDisk e x.2.2 s)) (u : Seeds)
    (hu : ∀ q v, localKeys A.loopsMap A.births q=some v → u q=x.2.1.2 v) :
    ∃ (S : Across x.2.1 (seeded A.cap u)) (twist : Bool), Marked S twist ∧ DiskRel S.rel (ringDisk e x.2.2 s) A.cap.interior ∧
      A.cap.interior.blue = (twist ^^ (ringDisk e x.2.2 s).blue) := by
  have hb : A.cap.interior.blue=((!(ringDisk e x.2.2 s).blue) ^^ (ringDisk e x.2.2 s).blue) := by
    cases s <;> rfl
  exact ⟨A.across u hu, _, A.marked u hu, ⟨rfl,fun b => ⟨b,rfl,rfl⟩⟩, hb⟩

theorem goodKeys_exists (hr : U3_ring) (k : ℕ) (M : ST1.F (ST4.size k))
    (t : ST1.Flag (ST4.size k)) : ∃ f, GoodKeys k M t f := by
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
    refine ⟨ringDisk e t, he, fun s => ⟨rfl, ?_, H.located s⟩, ?_⟩
    · exact e.symm.injective.comp (by
        intro a b hab
        cases s
        · exact Sum.inl_injective (Sum.inl_injective hab)
        · exact Sum.inr_injective (Sum.inl_injective hab))
    intro s hp
    refine ⟨(H.data s hp).cap,H.data_cap s hp,?_⟩
    refine side_match (x:=⟨k,(⟨M,marks⟩,u),t⟩) s (H.data s hp) _ ?_
    intro q v hv
    change u (H.keys (some s,q))=u v
    rw [H.keys_side s hp hv]
  · let L : Bool → ℕ → Option ℕ := fun _ _ => none
    let B : Bool → List ℕ → Option (List ℕ) := fun _ _ => none
    let g := partialKeys (physicalLoopKey (ST1.representative M) t) L B
    refine ⟨completeKeys g,?_,?_,fun h => (ht h).elim⟩
    · apply completeKeys_injective
      · apply partialKeys_injective <;> simp [L,B]
      · exact fun _ _ => partialKeys_channel _ _ _
    · apply completeKeys_some
      simp [g,partialKeys]

def keys (hr : U3_ring) (k : ℕ) (M : ST1.F (ST4.size k))
    (t : ST1.Flag (ST4.size k)) : ThreeKeys → SeedKey := (goodKeys_exists hr k M t).choose

theorem keys_good (hr : U3_ring) (k : ℕ) (M : ST1.F (ST4.size k))
    (t : ST1.Flag (ST4.size k)) : GoodKeys k M t (keys hr k M t) :=
  (goodKeys_exists hr k M t).choose_spec

def tapes (hr : U3_ring) (x : PalmSample) : Bool → Seeds :=
  fun s => groupSeeds (keys hr x.1 x.2.1.1.1 x.2.2) x.2.1.2 (some s)

theorem tapes_match (hr : U3_ring) (x : PalmSample) (ht : x.2.2.2=false) :
    SideMatch x (readCode x) (tapes hr x) :=
  (keys_good hr x.1 x.2.1.1.1 x.2.2).2.2 ht x.2.1.1 rfl x.2.1.2

theorem tapes_measurable (hr : U3_ring) : Measurable (tapes hr) := by
  refine measurable_pi_iff.mpr fun s => measurable_pi_iff.mpr fun q => ?_
  exact readSeed_measurable (fun k M t => keys hr k M t (some s,q))

theorem tapes_law (hr : U3_ring) (k : ℕ) (y : ST1.Sample (ST4.size k)) (t : ST1.Flag (ST4.size k)) :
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

/-- The same map with prescribed tapes on the two sides. -/
theorem tapes_onto (hr : U3_ring) (x : PalmSample) (U : Bool → Seeds) : ∃ w : Seeds, tapes hr (setTape x w) = U := by
  have hk := (keys_good hr x.1 x.2.1.1.1 x.2.2).1
  refine ⟨Function.extend (keys hr x.1 x.2.1.1.1 x.2.2) (fun q => U (q.1.getD false) q.2) fun _ => 0, ?_⟩
  funext s q
  exact hk.extend_apply (fun q => U (q.1.getD false) q.2) (fun _ => 0) (some s, q)

theorem code_tape (x : PalmSample) (w : Seeds) : readCode (setTape x w) = readCode x := rfl

end CriticalFK.P1920
