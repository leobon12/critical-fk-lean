import CriticalFK.P659

/-! P660: the coupling of `S48.MixedCut` with one more clause: the boundary slots and the target lists of two partners agree up to one
permutation of the slot numbers. The proof is the one of P659 (its lemmas are used; only the choice of the keys is made again). -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal
namespace CriticalFK.P660
open I01 S03 S48 ST1 P659

/-- Boundary and list of two partners agree up to names. -/
def SameRim {k k' : ℕ} (x : FiniteSample k) (x' : FiniteSample k') (c : FanCaller (ST1.representative x.1.1))
    (c' : FanCaller (ST1.representative x'.1.1)) : Prop :=
  ∃ φ : Equiv.Perm ℕ, c'.disk.boundary = c.disk.boundary.map φ ∧ ∀ j, c'.targetAt x' j = (c.targetAt x j).map φ

/-- The last clause of `MixedCut` for given darts, with the rims. -/
def Links (v : PalmSample × P191.CutCode × (Bool → Seeds))
    (e : TutteSide (ST1.representative v.1.2.1.1.1) ≃ RingDart v.2.1.2.2.1 v.2.1.2.2.2) : Prop :=
  ∀ side : Bool, 0 < (codeDisk v.2.1 side).1 → ∃ J, joinedDisk (codeDisk v.2.1 side).2 = some J ∧
    ∀ a c', capFan J (v.2.2 side) a = some c' → 0 < c'.disk.filling.1 →
      ∃ c, finiteCaller v.1 (sideAddress side a) = some c ∧
        (a ≠ [] → callerDirection v.1.2.1 c = callerDirection (seeded J (v.2.2 side)) c') ∧
        (SameCaller v.1.2.1 (seeded J (v.2.2 side)) c c' fun s s' => ∃ d, e s = sideDart v.2.1 side d ∧ J.darts s' = .inl (.inl d)) ∧
        SameRim v.1.2.1 (seeded J (v.2.2 side)) c c'

def Linked (v : PalmSample × P191.CutCode × (Bool → Seeds)) : Prop :=
  ∃ (b : Bool) (m : S09.SourceLoop ⟨ST4.size v.1.1, v.1.2.1.1⟩)
    (e : TutteSide (ST1.representative v.1.2.1.1.1) ≃ RingDart v.2.1.2.2.1 v.2.1.2.2.2),
    CutDarts ⟨⟨ST4.size v.1.1, v.1.2.1.1⟩, m, b⟩ v.1.2.2 v.2.1 e ∧ Links v e

theorem side_rims {x : PalmSample} {c : P191.CutCode} {e : TutteSide (ST1.representative x.2.1.1.1) ≃ RingDart c.2.2.1 c.2.2.2}
    (hcut : embeddedCut (markedLoop x) = some (ringDisk e x.2.2 false, ringDisk e x.2.2 true))
    (s : Bool) (A : SideData (ringDisk e x.2.2 s)) (u : Seeds) (hu : ∀ q v, localKeys A.loopsMap A.births q = some v → u q = x.2.1.2 v)
    (a : List ℕ) (c' : FanCaller (ST1.representative A.cap.sample.1)) (hc' : capFan A.cap u a = some c') (hp : 0 < c'.disk.filling.1) :
    ∃ c₀, finiteCaller x (sideAddress s a) = some c₀ ∧ SameRim x.2.1 (seeded A.cap u) c₀ c' := by
  let S := A.across u hu
  have hM := A.marked u hu
  have hr : DiskRel S.rel (ringDisk e x.2.2 s) A.cap.interior := ⟨rfl, fun b => ⟨b, rfl, rfl⟩⟩
  have hb : A.cap.interior.blue = ((!(ringDisk e x.2.2 s).blue) ^^ (ringDisk e x.2.2 s).blue) := by cases s <;> rfl
  obtain ⟨c₀, hc₀, hrel, -⟩ := descend_related hM a (fresh_related hM hr hb true)
    (P656.fresh_valid _ A.injective true)
    (P656.fresh_valid _ (A.cap.darts.symm.injective.comp (Sum.inl_injective.comp Sum.inl_injective)) true)
    A.located (cap_located A.exact) hc'
  have hpos : 0 < c₀.disk.filling.1 := by rw [← hrel.per]; exact hp
  exact ⟨c₀, (finiteCaller_cut hcut s a).trans hc₀, S.names, hrel.disks.boundary S.number, hrel.targetAt hpos⟩

def GoodKeys' (k : ℕ) (M : ST1.F (ST4.size k)) (t : Flag (ST4.size k)) (f : ThreeKeys → SeedKey) : Prop :=
  Function.Injective f ∧ f (none, (0, [], 0)) = (0, [], physicalLoopKey (representative M) t) ∧
  (t.2 = false → ∀ (y : Sample (ST4.size k)), y.1 = M → ∀ u : Seeds,
    Linked (⟨k, (y, u), t⟩, readCode ⟨k, (y, u), t⟩, fun s => groupSeeds f u (some s)))

theorem goodKeys_exists' (hr : U3_ring) (k : ℕ) (M : ST1.F (ST4.size k)) (t : Flag (ST4.size k)) : ∃ f, GoodKeys' k M t f := by
  by_cases ht : t.2 = false
  · let x : PalmSample := ⟨k, (⟨M, ST1.cornerMarks _⟩, fun _ => 0), t⟩
    obtain ⟨e, hcut, he⟩ := chosen_cut hr x ht
    obtain ⟨i, hi, h0⟩ := hcut.2.2.2.2.2.2.2
    have H := ringSides_of_cut e hcut.2.1 hcut.1 hcut.2.2.2.2.1 hcut.2.2.2.2.2.1 hcut.2.2.2.2.2.2.1 h0
    refine ⟨H.keys, H.keys_injective, H.keys_central, ?_⟩
    intro _ y hy u
    rcases y with ⟨N, marks⟩
    dsimp only at hy
    subst N
    refine ⟨false, (markedLoop x).loop, e, hcut, ?_⟩
    intro s hp
    refine ⟨(H.data s hp).cap, H.data_cap s hp, ?_⟩
    intro a c' hc' hpos
    have hu : ∀ q v, localKeys (H.data s hp).loopsMap (H.data s hp).births q = some v → groupSeeds H.keys u (some s) q = u v := by
      intro q v hv
      change u (H.keys (some s, q)) = u v
      rw [H.keys_side s hp hv]
    obtain ⟨c₀, h1, h2, h3⟩ := side_fans (x := ⟨k, (⟨M, marks⟩, u), t⟩) he s (H.data s hp) (fun q => groupSeeds H.keys u (some s) q) hu a c' hc' hpos
    obtain ⟨c₁, h4, h5⟩ := side_rims (x := ⟨k, (⟨M, marks⟩, u), t⟩) he s (H.data s hp) (fun q => groupSeeds H.keys u (some s) q) hu a c' hc' hpos
    obtain rfl : c₁ = c₀ := Option.some.inj (h4.symm.trans h1)
    exact ⟨c₁, h1, h2, h3, h5⟩
  · obtain ⟨f, h1, h2, -⟩ := goodKeys_exists hr k M t
    exact ⟨f, h1, h2, fun h => (ht h).elim⟩

def keys' (hr : U3_ring) (k : ℕ) (M : ST1.F (ST4.size k)) (t : Flag (ST4.size k)) : ThreeKeys → SeedKey := (goodKeys_exists' hr k M t).choose

theorem keys_good' (hr : U3_ring) (k : ℕ) (M : ST1.F (ST4.size k)) (t : Flag (ST4.size k)) : GoodKeys' k M t (keys' hr k M t) :=
  (goodKeys_exists' hr k M t).choose_spec

def readTapes' (hr : U3_ring) (x : PalmSample) : Bool → Seeds := fun s => groupSeeds (keys' hr x.1 x.2.1.1.1 x.2.2) x.2.1.2 (some s)

theorem readTapes_measurable' (hr : U3_ring) : Measurable (readTapes' hr) := by
  refine measurable_pi_iff.mpr fun s => measurable_pi_iff.mpr fun q => ?_
  exact readSeed_measurable (fun k M t => keys' hr k M t (some s, q))

theorem joint_law (hr : U3_ring) {P : ℝ} (hP : 0 < P) :
    (pairLaw P).map (fun x => (readBit x, readCode x, readTapes' hr x)) =
      fairBit.prod ((mixedCode P).prod (Measure.pi fun _ : Bool => seedsLaw)) := by
  have : IsProbabilityMeasure (mixedCode P) := mixedCode_probability hr hP
  have : IsProbabilityMeasure seedsLaw := seeds_probability
  have : IsProbabilityMeasure fairBit := fairBit_probability
  have hG := readBit_measurable.prodMk (readTapes_measurable' hr)
  have hJ := pairLaw_independent hr hP (fun x => (readBit x, readTapes' hr x)) hG (fairBit.prod (Measure.pi fun _ : Bool => seedsLaw))
    (fun k y t => by
      have h := sign_groups_law (keys_good' hr k y.1 t).1
      rw [(keys_good' hr k y.1 t).2.1] at h
      exact h)
  calc
    _ = ((pairLaw P).map (fun x => (readCode x, readBit x, readTapes' hr x))).map (fun v => (v.2.1, v.1, v.2.2)) := by
      rw [Measure.map_map (measurable_snd.fst.prodMk (measurable_fst.prodMk measurable_snd.snd)) (readCode_measurable.prodMk hG)]
      rfl
    _ = ((mixedCode P).prod (fairBit.prod (Measure.pi fun _ : Bool => seedsLaw))).map (fun v => (v.2.1, v.1, v.2.2)) := by rw [hJ]
    _ = _ := swap_first_two _ _ _

/-- **`MixedCut` with the rims.** -/
theorem mixedCut_rims (hr : U3_ring) {P : ℝ} (hP : 0 < P) :
    ∃ Q : Measure (PalmSample × P191.CutCode × (Bool → Seeds)), IsProbabilityMeasure Q ∧ Q.map Prod.fst = pairLaw P ∧
      Q.map (fun v : PalmSample × P191.CutCode × (Bool → Seeds) => (physicalDirection v.1.2.1 v.1.2.2, v.2)) = fairBit.prod ((mixedCode P).prod (Measure.pi fun _ : Bool => seedsLaw)) ∧
      ∀ᵐ v ∂Q, Linked v := by
  have : IsProbabilityMeasure (pairLaw P) := pairLaw_probability hr hP
  have hU := readTapes_measurable' hr
  have hF : Measurable fun x : PalmSample => (x, readCode x, readTapes' hr x) := measurable_id.prodMk (readCode_measurable.prodMk hU)
  refine ⟨(pairLaw P).map fun x => (x, readCode x, readTapes' hr x), (Measure.isProbabilityMeasure_map_iff hF.aemeasurable).2 inferInstance, ?_, ?_, ?_⟩
  · rw [Measure.map_map measurable_fst hF]; exact Measure.map_id
  · have hR : Measurable (fun v : PalmSample × P191.CutCode × (Bool → Seeds) => (readBit v.1, v.2)) :=
      (readBit_measurable.comp measurable_fst).prodMk measurable_snd
    change Measure.map (fun v : PalmSample × P191.CutCode × (Bool → Seeds) => (readBit v.1, v.2)) _ = _
    rw [Measure.map_map hR hF]
    exact joint_law hr hP
  · apply (graph_embedding (readCode_measurable.prodMk hU)).ae_map_iff.mpr
    apply Measure.ae_smul_measure
    apply (ae_withDensity_iff (palmWeight_measurable P)).mpr
    exact Filter.Eventually.of_forall fun x hx => (keys_good' hr x.1 x.2.1.1.1 x.2.2).2.2 (weight_support hx).1 x.2.1.1 rfl x.2.1.2

end CriticalFK.P660
#print axioms CriticalFK.P660.mixedCut_rims
