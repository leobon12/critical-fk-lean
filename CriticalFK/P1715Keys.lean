import CriticalFK.P1664Replay
import CriticalFK.P660Cut

/-! P1715: a disk which is named by rules in one side of the freely mixed pair is found, with the same
filling, in the capped disk of this side with its localized tape. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal
namespace CriticalFK.P1715
open I01 S03 S48 ST1 P659 P1664

/-- Replay of a spot from one side of the pair to its cap. -/
theorem side_spot {x : PalmSample} {c : P191.CutCode}
    {e : TutteSide (ST1.representative x.2.1.1.1) ≃ RingDart c.2.2.1 c.2.2.2}
    (s : Bool) (A : SideData (ringDisk e x.2.2 s)) (u : Seeds)
    (hu : ∀ q v, localKeys A.loopsMap A.births q = some v → u q = x.2.1.2 v)
    (hx : P657.DenseSeeds x.2.1.2) (hy : P657.DenseSeeds u) (fs : List Rule) (sp : Spot) {D}
    (hD : found x.2.1 (freshCaller x.2.1 (ringDisk e x.2.2 s) true) fs sp = some D) :
    ∃ D', found (seeded A.cap u) (startCaller A.cap u none) fs sp = some D' ∧ D'.filling = D.filling := by
  let S := A.across u hu
  have hM := A.marked u hu
  have hr : DiskRel S.rel (ringDisk e x.2.2 s) A.cap.interior := ⟨rfl, fun b => ⟨b, rfl, rfl⟩⟩
  have hb : A.cap.interior.blue = ((!(ringDisk e x.2.2 s).blue) ^^ (ringDisk e x.2.2 s).blue) := by
    cases s <;> rfl
  have h := P843.fresh_replay (S := S) hr hb A.injective
    (A.cap.darts.symm.injective.comp (Sum.inl_injective.comp Sum.inl_injective))
    A.located (cap_located A.exact) (fun hp => hM.seeds _ _ hr hb hp) true
  exact found_replay (D₀ := ringDisk e x.2.2 s) (fun E F h1 h2 h3 _ => hM.seeds E F h1 h2 h3)
    hx hy sp fs h (.inl rfl) hD

theorem palmFound_cut {x : PalmSample} {c : P191.CutCode}
    {e : TutteSide (ST1.representative x.2.1.1.1) ≃ RingDart c.2.2.1 c.2.2.2}
    (hcut : embeddedCut (markedLoop x) = some (ringDisk e x.2.2 false, ringDisk e x.2.2 true))
    (s : Bool) (fs : ℕ → List Rule) (sp : ℕ → Spot) :
    palmFound x s fs sp = found x.2.1 (freshCaller x.2.1 (ringDisk e x.2.2 s) true)
      (fs (palmBlue x)) (sp (palmBlue x)) := by
  unfold palmFound
  rw [hcut]
  cases s <;> rfl

/-- Keys which carry every spot of a side to its cap. -/
def GoodKeys (k : ℕ) (M : ST1.F (ST4.size k)) (t : Flag (ST4.size k)) (f : ThreeKeys → SeedKey) : Prop :=
  Function.Injective f ∧ f (none, (0, [], 0)) = (0, [], physicalLoopKey (representative M) t) ∧
  (t.2 = false → ∀ (y : Sample (ST4.size k)), y.1 = M → ∀ u : Seeds, ∀ s : Bool,
    0 < (codeDisk (readCode ⟨k, (y, u), t⟩) s).1 → P657.DenseSeeds u →
    P657.DenseSeeds (groupSeeds f u (some s)) → ∀ (fs : ℕ → List Rule) (sp : ℕ → Spot) (C : S08.Filling),
      (∃ D, palmFound ⟨k, (y, u), t⟩ s fs sp = some D ∧ D.filling = C) →
      ((codeDisk (readCode ⟨k, (y, u), t⟩) s, groupSeeds f u (some s)) : FanInput) ∈
        fanHit none (fs (palmBlue ⟨k, (y, u), t⟩)) (sp (palmBlue ⟨k, (y, u), t⟩)) C)

theorem goodKeys_exists (hr : U3_ring) (k : ℕ) (M : ST1.F (ST4.size k)) (t : Flag (ST4.size k)) :
    ∃ f, GoodKeys k M t f := by
  by_cases ht : t.2 = false
  · let x : PalmSample := ⟨k, (⟨M, ST1.cornerMarks _⟩, fun _ => 0), t⟩
    obtain ⟨e, hcut, he⟩ := chosen_cut hr x ht
    obtain ⟨i, hi, h0⟩ := hcut.2.2.2.2.2.2.2
    have H := ringSides_of_cut e hcut.2.1 hcut.1 hcut.2.2.2.2.1 hcut.2.2.2.2.2.1 hcut.2.2.2.2.2.2.1 h0
    refine ⟨H.keys, H.keys_injective, H.keys_central, ?_⟩
    intro _ y hy u s hp hx hd fs sp C hC
    rcases y with ⟨N, marks⟩
    dsimp only at hy
    subst N
    have hu : ∀ q v, localKeys (H.data s hp).loopsMap (H.data s hp).births q = some v →
        groupSeeds H.keys u (some s) q = u v := by
      intro q v hv
      change u (H.keys (some s, q)) = u v
      rw [H.keys_side s hp hv]
    obtain ⟨D, hD, rfl⟩ := hC
    rw [palmFound_cut (x := ⟨k, (⟨M, marks⟩, u), t⟩) he s] at hD
    obtain ⟨D', hD', hf⟩ := side_spot (x := ⟨k, (⟨M, marks⟩, u), t⟩) s (H.data s hp)
      (fun q => groupSeeds H.keys u (some s) q) hu hx hd _ _ hD
    exact ⟨(H.data s hp).cap, H.data_cap s hp, D', hD', hf⟩
  · obtain ⟨f, h1, h2, -⟩ := P659.goodKeys_exists hr k M t
    exact ⟨f, h1, h2, fun h => (ht h).elim⟩

def keys (hr : U3_ring) (k : ℕ) (M : ST1.F (ST4.size k)) (t : Flag (ST4.size k)) : ThreeKeys → SeedKey :=
  (goodKeys_exists hr k M t).choose

theorem keys_good (hr : U3_ring) (k : ℕ) (M : ST1.F (ST4.size k)) (t : Flag (ST4.size k)) :
    GoodKeys k M t (keys hr k M t) := (goodKeys_exists hr k M t).choose_spec

/-- The tapes of the two sides. -/
def tapes (hr : U3_ring) (x : PalmSample) : Bool → Seeds :=
  fun s => groupSeeds (keys hr x.1 x.2.1.1.1 x.2.2) x.2.1.2 (some s)

theorem tapes_measurable (hr : U3_ring) : Measurable (tapes hr) := by
  refine measurable_pi_iff.mpr fun s => measurable_pi_iff.mpr fun q => ?_
  exact readSeed_measurable (fun k M t => keys hr k M t (some s, q))

/-- Code and tapes are independent. -/
theorem code_tapes_law (hr : U3_ring) {P : ℝ} (hP : 0 < P) :
    (pairLaw P).map (fun x => (readCode x, tapes hr x)) =
      (mixedCode P).prod (Measure.pi fun _ : Bool => seedsLaw) := by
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

/-- The perimeter which the rules read is the first number of the code. -/
theorem blue_eq (hr : U3_ring) {x : PalmSample} (ht : x.2.2.2 = false) : palmBlue x = (readCode x).1.1 := by
  obtain ⟨e, hcut, -⟩ := chosen_cut hr x ht
  exact (congrArg Prod.fst hcut.2.2.1).symm

/-- In a fresh disk of perimeter zero nothing but this disk is found. -/
theorem found_zero {k : ℕ} (x : FiniteSample k) {E : EmbeddedDisk (ST1.representative x.1.1)}
    (hE : Function.Injective E.dart) (h0 : E.filling.1 = 0) (fs : List Rule) (sp : Spot) {D}
    (hD : found x (freshCaller x E true) fs sp = some D) : D.filling.1 = 0 := by
  have ht : callerTrace x (freshCaller x E true) = [] := by
    unfold callerTrace
    rw [target_zero (P656.fresh_valid E hE true) h0]
  cases fs with
  | cons f fs =>
    unfold found walk at hD
    rw [ht] at hD
    simp at hD
  | nil =>
    change spotAt x (freshCaller x E true) sp = some D at hD
    cases sp with
    | whole => obtain rfl := Option.some.inj hD; exact h0
    | kid f => simp [spotAt, ht] at hD
    | front f =>
      obtain ⟨l, -, hD⟩ := Option.bind_eq_some_iff.1 hD
      split_ifs at hD with hl
      have hl0 : l ≠ 0 := fun h => hl ⟨h, rfl⟩
      simp [P660.stateOf, hl0, ht] at hD

theorem zero_side (hr : U3_ring) {x : PalmSample} (ht : x.2.2.2 = false) (s : Bool)
    (h0 : (codeDisk (readCode x) s).1 = 0) (fs : ℕ → List Rule) (sp : ℕ → Spot) {D}
    (hD : palmFound x s fs sp = some D) : D.filling.1 = 0 := by
  obtain ⟨e, -, he⟩ := chosen_cut hr x ht
  rw [palmFound_cut he s] at hD
  refine found_zero x.2.1 (E := ringDisk e x.2.2 s) ?_ h0 _ _ hD
  refine e.symm.injective.comp ?_
  cases s
  · exact Sum.inl_injective.comp Sum.inl_injective
  · exact Sum.inl_injective.comp Sum.inr_injective

end CriticalFK.P1715
