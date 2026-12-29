import CriticalFK.P534Unit
import CriticalFK.P1698Final

/-! P534: **a sequence of near pairs of exact size is placed on one glued sphere**, with the finite spatial estimates. (After `P1698.placed_all` and
`P1698.Gap1_of`; the limit pair has total area one, so the estimates come from `P534Typical`.) -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology Metric
open scoped ENNReal NNReal Classical
namespace CriticalFK.P534
open S48 I01 P660 P1698

variable {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] {T : TreeSpace Ω}

/-- Finite maps of the sizes `n j` with a central loop, their cut codes and a limit pair on one space, near at almost every sample. -/
structure NearSequence (Φ : FanSpace T Z) (s : Z → List ℕ → ℕ → ℝ) (n : ℕ → ℕ) {Y : Type} [MeasurableSpace Y] (law : Measure Y)
    (v : ℕ → Y → Full) (q : Y → P1637.Core Z) : Prop where
  prob : IsProbabilityMeasure law
  finite : ∀ j, Measurable (v j) ∧ law.map (fun y => (v j y).1) = exactPalmLaw (n j) (unitScale (n j))
  limit : Measurable q
  core : UnitCore Φ (law.map q)
  near : ∀ᵐ y ∂law, ∀ ε > (0 : ℝ), ∀ᶠ j in atTop, physicalDirection (v j y).1.2.1 (v j y).1.2.2 = (q y).1 ∧
    LNear Φ (Large Φ fun z a m => s z a m / 2) ε (unitScale (n j)) (v j y).2 (q y).2 ∧ Linked (v j y) ∧
    P1311.SlicedUpTo ε (unitScale (n j)) (v j y).1

theorem unitScale_tendsto : Tendsto unitScale atTop atTop :=
  tendsto_atTop_mono (fun _ => le_max_right _ _) (P70.B_tendsto.comp (tendsto_add_atTop_nat 1))

/-- **The placement.** -/
theorem placed_unit [StandardBorelSpace Ω] [StandardBorelSpace Z] (hM : CriticalFK.S48.FanMesh) {Φ : FanSpace T Z} (hΦ : IsFan Φ) (h0 : Φ.start = none) {m' : Z → List ℕ → ℕ → ℝ}
    (hm0 : ∀ z a i, 0 < m' z a i) {n : ℕ → ℕ} (hn : Tendsto n atTop atTop) {Y : Type} [MeasurableSpace Y] {law : Measure Y} {v : ℕ → Y → Full}
    {p : Y → P1637.Core Z} (h : NearSequence Φ m' n law v p) :
    ∃ (e : Y → Bool → S08.SphereClosureMap) (H : ∀ (y : Y) (j : ℕ), ST1.FlagSphere (ST1.representative (v j y).1.2.1.1.1).1.val ≃ₜ ST1.Sphere),
      (∀ᵐ y ∂law, 0 < (p y).2.1 ∧ Welded Φ (p y).2 (e y) ∧ P1637.Upright (e y) ∧
        P661.Placed Φ ⟨law, fun j => unitScale (n j), fun j y => (v j y).1, p, e, H⟩ y) ∧
      PairSpatialEstimates Φ law (fun j => unitScale (n j)) (fun j y => (v j y).1) (fun y => (p y).2) e H := by
  let P : ℕ → ℝ := fun j => unitScale (n j)
  have hP0 : ∀ j, 0 < P j := fun j => unitScale_pos _
  have hP : Tendsto P atTop atTop := unitScale_tendsto.comp hn
  let X' : Extra Z := Large Φ fun z a i => m' z a i / 2
  let q : Y → ℝ × (Bool → Z) := fun y => (p y).2
  let β : Y → Bool := fun y => (p y).1
  let Good : Y → Prop := fun y => (∀ ε > (0 : ℝ), ∀ᶠ j in atTop, physicalDirection (v j y).1.2.1 (v j y).1.2.2 = (p y).1 ∧
    LNear Φ X' ε (P j) (v j y).2 (p y).2 ∧ Linked (v j y) ∧ P1311.SlicedUpTo ε (P j) (v j y).1) ∧ 0 < (p y).2.1 ∧ ∀ side, GoodFan Φ ((p y).2.2 side)
  have key : ∀ y : Y, ∃ E : Bool → ST3.Sphere ≃ₜ ST3.Sphere, ∃ H : ∀ j, ST1.FlagSphere (ST1.representative (v j y).1.2.1.1.1).1.val ≃ₜ ST3.Sphere,
      Good y → E false = Homeomorph.refl _ ∧ Welded Φ (q y) (fun side => shutOf (E side)) ∧
        PlacedAt Φ P (fun j => (v j y).1) (q y) (fun side => shutOf (E side)) H ∧ LTraced Φ X' P1311.SlicedUpTo P (fun j => (v j y).1) (q y) E H := by
    intro y
    by_cases hy : Good y
    · obtain ⟨h4, h2, h3⟩ := hy
      have hk : ∀ side, Tendsto (fun j => ((codeDisk (v j y).2.1 side).1 : ℝ) / P j) atTop (𝓝 (q y).1) :=
        fun side => Metric.tendsto_nhds.2 fun ε hε => (h4 ε hε).mono fun j h => h.2.1.1 side
      obtain ⟨E, hE, he, H, hT, hH⟩ := sequence_lite (X := X') h0 h3 h2 hP (v := fun j => v j y) ((h4 1 one_pos).mono fun j h => h.2.2.1) hk
        (fun δ hδ => (h4 δ hδ).mono fun j h i side => by
          cases side
          · exact (h.2.1.2.1 i).1
          · exact (h.2.1.2.1 i).2)
        (fun δ hδ => (h4 δ hδ).mono fun j h => h.2.1.2.2)
      exact ⟨E, H, fun _ => ⟨hE, he, hH, h3, fun ε hε => (h4 ε hε).mono fun j h => h.2.2.2, fun j => (v j y).2, hk, hT⟩⟩
    · exact ⟨fun _ => Homeomorph.refl _, fun j => (P266.flagSphere_sphere _).some, fun h => absurd h hy⟩
  choose E H hH using key
  let x : ℕ → Y → PalmSample := fun j y => (v j y).1
  have core : ∀ {r : P1637.Core Z → Prop}, (∀ᵐ c ∂law.map p, r c) → ∀ᵐ y ∂law, r (p y) := fun h1 => ae_of_ae_map h.limit.aemeasurable h1
  have side : ∀ {r : Z → Prop}, (∀ᵐ z ∂Φ.law, r z) → ∀ᵐ y ∂law, ∀ side, r ((q y).2 side) := fun h1 => core (h.core.fan hΦ h1)
  have htyp : ∀ᵐ y ∂law, TypicalPair Φ (q y) := core (h.core.typical hM hΦ)
  have a6' : ∀ᵐ y ∂law, 0 < (q y).1 ∧ E y false = Homeomorph.refl _ ∧ Welded Φ (q y) (fun side => shutOf (E y side)) ∧
      (∀ᶠ j in atTop, physicalDirection (x j y).2.1 (x j y).2.2 = β y) ∧ PlacedAt Φ P (fun j => x j y) (q y) (fun side => shutOf (E y side)) (H y) ∧
      LTraced Φ X' P1311.SlicedUpTo P (fun j => x j y) (q y) (E y) (H y) := by
    filter_upwards [h.near, core (h.core.pos hΦ), side (goodFan_ae hΦ)] with y c1 c2 c3
    obtain ⟨d1, d2, d3, d4⟩ := hH y ⟨c1, c2, c3⟩
    exact ⟨c2, d1, d2, (c1 1 one_pos).mono fun j h => h.1, d3, d4⟩
  obtain ⟨κ, k1, k2⟩ := P1175.Gap4_of
  obtain ⟨κ', k3, k4⟩ := P1176.Gap5_of
  let m : Z → List ℕ → ℕ → ℝ := fun z a n => m' z a n / 2
  have hm : ∀ᵐ z ∂Φ.law, ∀ a n, 0 < m z a n := Eventually.of_forall fun z a n => half_pos (hm0 z a n)
  have a6 : ∀ᵐ y ∂law, 0 < (q y).1 ∧ Welded Φ (q y) (fun side => shutOf (E y side)) ∧
      (∀ᶠ j in atTop, I01.physicalDirection (x j y).2.1 (x j y).2.2 = β y) ∧
      PlacedAt Φ P (fun j => x j y) (q y) (fun side => shutOf (E y side)) (H y) ∧
      LTraced Φ (FineAt AllFine Φ m) P1311.SlicedUpTo P (fun j => x j y) (q y) (E y) (H y) :=
    a6'.mono fun y h => ⟨h.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, ltraced_fine h.2.2.2.2.2⟩
  refine ⟨fun y side => shutOf (E y side), H, a6'.mono fun y h => ⟨h.1, h.2.2.1, ⟨Homeomorph.refl _, ContinuousMap.Homotopic.refl _, fun w => ?_⟩,
      ⟨h.2.2.2.1, fun ε hε => (h.2.2.2.2.1 ε hε).1, fun ε hε => (h.2.2.2.2.1 ε hε).2⟩⟩, ?_⟩
  · change shutOf (E y false) w = _
    rw [h.2.1]; rfl
  have hPs : Tendsto (fun j => P j) atTop atTop := hP
  intro L hL
  have one : ∀ {p : Unit → Prop}, p () → ∀ᵐ u ∂(Measure.dirac () : Measure Unit), p u := fun h => Eventually.of_forall fun _ => h
  have one' : ∀ {p : Unit → Prop}, (∀ᵐ u ∂(Measure.dirac () : Measure Unit), p u) → p () := fun h => by rwa [ae_dirac_eq, eventually_pure] at h
  have key : ∀ᵐ y ∂law, Seen Φ P (fun j => x j y) (q y) (fun side => shutOf (E y side)) (H y) (L y) ∧
      ExplorationMesh (oneData P (fun j => x j y) (H y) (L y)) ∧ PrimaryCellsFill (oneData P (fun j => x j y) (H y) (L y)) := by
    filter_upwards [a6, hL, side hm, side (P661.side_good P661.fanNodes hΦ), side (onto_ae hΦ), side (hM Ω Z T Φ hΦ)]
      with y ⟨b1, b2, b3, b4, b5⟩ ⟨b6, b7⟩ b8 b9 b10 b11
    let R : P661.Raw Z Unit := ⟨Measure.dirac (), P, fun j _ => x j y, fun _ => (β y, q y), fun _ side => shutOf (E y side), fun _ j => H y j⟩
    have hc : R.Conv Φ () := P661.conv_of h0 hPs ⟨b3, fun ε hε => (b4 ε hε).1, fun ε hε => (b4 ε hε).2⟩ b1 fun s => (b9 s).1
    have ht : ∀ A, (L y).tree A = .inr (P661.treeLim Φ (β y, q y) A) := fun A => tendsto_nhds_unique (b6 A) (hc A)
    have ho : ∀ side a, P661.sideOf (sideAddress side a) = (side, a) := fun side a => by cases side <;> cases a <;> rfl
    have hsz : ∀ side a, 0 < Φ.size ((q y).2 side) a := fun side => (b5.1 side).2.1
    have hsl : SliceBalance (oneData P (fun j => x j y) (H y) (L y)) () :=
      P1311.slice_balance_of (p := oneData P (fun j => x j y) (H y) (L y)) (ω := ()) hPs b5.2.1
    refine ⟨⟨hP0, hPs, b1, b2, b4, b6, b7⟩, one ⟨?_, ?_, fun ε hε => ⟨?_, fun A => ?_⟩, hsl.ring, hsl⟩, one ?_⟩
    · exact sweep_mesh k1 k2 hPs b1 b8 b5 b4
    · refine end_mesh k1 k2 hPs b1 b8 b5 b4 (fun side a => ?_) fun side a v hv => ?_
      · have h := (b9 side).1.regular a
        exact ENNReal.toReal_pos h.1.ne' h.2.1.ne
      · rw [ht] at hv
        obtain rfl := Sum.inr.inj hv
        unfold P661.treeLim
        rw [ho]; rfl
    · exact ring_central k2 k3 k4 h0 hPs b1 b5 hε
    · exact ring_faces k1 k2 hPs b1 b8 b5 b4 hε A
    · intro U hU ⟨u, hu⟩
      obtain ⟨side, h1⟩ : ∃ side, u ∈ range (shutOf (E y side)) := by
        have h1 : u ∈ range (shutOf (E y false)) ∪ range (shutOf (E y true)) := by rw [b2.2.2.1]; trivial
        exact h1.elim (fun h => ⟨_, h⟩) fun h => ⟨_, h⟩
      obtain ⟨a, h2⟩ := cell_inside (b9 side).2 (b10 side) (b11 side) (E y side) hU ⟨u, hu, h1⟩
      have hn : (L y).node (sideAddress side a) = some (P661.treeLim Φ (β y, q y) (sideAddress side a)) := by
        unfold PrimaryLimit.node; rw [ht]
      have hA : 0 < ((q y).1 * Φ.size ((q y).2 side) a) ^ 2 * (T.disk (Φ.node ((q y).2 side) a)).totalArea :=
        mul_pos (pow_pos (mul_pos b1 (hsz side a)) 2) ((b9 side).2 a).1.1.2.2.2.1
      have hA' : (L y).area (sideAddress side a) =
          ENNReal.ofReal (((q y).1 * Φ.size ((q y).2 side) a) ^ 2 * (T.disk (Φ.node ((q y).2 side) a)).totalArea) := by
        unfold PrimaryLimit.area; rw [hn]; unfold P661.treeLim; rw [ho]; rfl
      refine ⟨sideAddress side a, ⟨_, ht _⟩, ?_, ?_, ?_, ?_⟩
      · change closure ((L y).cell (sideAddress side a)) ⊆ U; rw [b7]; exact h2
      · have h3 : (L y).perimeter (sideAddress side a) = (q y).1 * Φ.size ((q y).2 side) a := by
          unfold PrimaryLimit.perimeter; rw [hn]; unfold P661.treeLim; rw [ho]
          change P661.limPath _ _ 0 0 + P661.limPath _ _ 0 1 = _
          rw [P661.limPath_start, (b9 side).1.one, mul_one]
        change 0 < (L y).perimeter (sideAddress side a); rw [h3]; exact mul_pos b1 (hsz side a)
      · change 0 < (L y).area (sideAddress side a); rw [hA']; exact ENNReal.ofReal_pos.2 hA
      · change (L y).area (sideAddress side a) < ⊤; rw [hA']; exact ENNReal.ofReal_lt_top
  have req : ∀ᵐ y ∂law, PrimaryRequests (oneData P (fun j => x j y) (H y) (L y)) := by
    filter_upwards [key, htyp] with y h1 h2 using requests_of hΦ h0 h2 h1.1 h1.2.1
  intro p
  refine ⟨key.mono fun y h => one' h.2.1, key.mono fun y h => one' h.2.2, req.mono fun y h => one' h, fun h => ?_⟩
  filter_upwards [key, req, htyp] with y h1 h2 h3 using one' (observations_of hΦ h0 h3 h1.1 h1.2.1 h2 h)


end CriticalFK.P534
#print axioms CriticalFK.P534.placed_unit
