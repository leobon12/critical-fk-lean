import CriticalFK.P1698Placed
import CriticalFK.P1698Moduli
import CriticalFK.P1637Plan
import CriticalFK.P660Final

/-! P1698: `P1637.Gap1`, the pair of finite fans of all sizes placed on one glued sphere, convergent along the WHOLE sequence, with the blue disk
embedded by the identity. (The estimates: after `P660.PairPlacement_plan`, with the identity as subsequence.) -/
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1698
open S48 I01 P660

theorem ltraced_fine {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] {T : TreeSpace Ω} {Φ : FanSpace T Z} {s : Z → List ℕ → ℕ → ℝ}
    {B : ℝ → ℝ → PalmSample → Prop} {P : ℕ → ℝ} {x : ℕ → PalmSample} {q : ℝ × (Bool → Z)} {E : Bool → ST3.Sphere ≃ₜ ST3.Sphere}
    {H : ∀ j, ST1.FlagSphere (ST1.representative (x j).2.1.1.1).1.val ≃ₜ ST3.Sphere} (h : LTraced Φ (Large Φ s) B P x q E H) :
    LTraced Φ (FineAt AllFine Φ s) B P x q E H := by
  obtain ⟨h1, h2, v, h3, h4⟩ := h
  refine ⟨h1, h2, v, h3, fun η hη => (h4 η hη).mono fun j h => ?_⟩
  obtain ⟨b, m, e, F, a1, a2, a3, a4⟩ := h
  refine ⟨b, m, e, F, a1, a2, fun side => ?_, a4⟩
  obtain ⟨c0, d, c1, ε, c2, c3, c4, c5, c6⟩ := a3 side
  exact ⟨c0, d, c1, ε, c2, c3, c4, c5, c6.1⟩

/-- **`P1637.Gap1`.** -/
theorem Gap1_of (hM : CriticalFK.S48.FanMesh) : CriticalFK.P1637.Gap1 := by
  intro Ω Z _ _ _ _ T Φ hΦ h0 P hP0 hP
  have g7 := P1178.Gap7_of
  have g8 := @P1179.Gap8_of hM
  obtain ⟨m', hm0, hmm, hX⟩ := fine_measurable hM hΦ h0
  obtain ⟨κ, k1, k2⟩ := P1175.Gap4_of
  obtain ⟨κ', k3, k4⟩ := P1176.Gap5_of
  obtain ⟨Y, i1, i2, law, x, q, β, E, H, a1, a2, a3, a4, a5, a6'⟩ := placed_all (B := P1311.SlicedUpTo) hΦ h0 hm0 hmm hX
    P1311.sliced_mono (fun ε hε => P1311.sliced_likely P1177.Gap6_of hε) hP0 hP
  let m : Z → List ℕ → ℕ → ℝ := fun z a n => m' z a n / 2
  have hm : ∀ᵐ z ∂Φ.law, ∀ a n, 0 < m z a n := Eventually.of_forall fun z a n => half_pos (hm0 z a n)
  have a6 : ∀ᵐ y ∂law, 0 < (q y).1 ∧ Welded Φ (q y) (fun side => shutOf (E y side)) ∧
      (∀ᶠ j in atTop, I01.physicalDirection (x j y).2.1 (x j y).2.2 = β y) ∧
      PlacedAt Φ P (fun j => x j y) (q y) (fun side => shutOf (E y side)) (H y) ∧
      LTraced Φ (FineAt AllFine Φ m) P1311.SlicedUpTo P (fun j => x j y) (q y) (E y) (H y) :=
    a6'.mono fun y h => ⟨h.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, ltraced_fine h.2.2.2.2.2⟩
  refine ⟨Y, i1, i2, ⟨law, P, x, fun y => (β y, q y), fun y side => shutOf (E y side), H⟩, a1, rfl, a2, a4.prodMk a3, a5,
    a6'.mono fun y h => ⟨h.1, h.2.2.1, ⟨Homeomorph.refl _, ContinuousMap.Homotopic.refl _, fun w => ?_⟩,
      ⟨h.2.2.2.1, fun ε hε => (h.2.2.2.2.1 ε hε).1, fun ε hε => (h.2.2.2.2.1 ε hε).2⟩⟩, ?_⟩
  · change shutOf (E y false) w = _
    rw [h.2.1]; rfl
  have hPs : Tendsto (fun j => P j) atTop atTop := hP
  -- what holds for almost every limit
  have hp := hΦ.2.2.2.1
  have hfb : IsProbabilityMeasure fairBit := P659.fairBit_probability
  have pair : ∀ {p : ℝ × (Bool → Z) → Prop}, (∀ᵐ q ∂pairFanLaw Φ, p q) → ∀ᵐ y ∂law, p (q y) := fun {p} h => by
    have h1 : ∀ᵐ v ∂law.map (fun y => (β y, q y)), p v.2 := by
      rw [a5]
      have s1 : SFinite mixedLength := by unfold mixedLength S09.normalizedFinite; infer_instance
      have s2 : SFinite (pairFanLaw Φ) := by unfold pairFanLaw; infer_instance
      exact Measure.quasiMeasurePreserving_snd.ae h
    exact ae_of_ae_map (a4.prodMk a3).aemeasurable h1
  have side : ∀ {p : Z → Prop}, (∀ᵐ z ∂Φ.law, p z) → ∀ᵐ y ∂law, ∀ side, p ((q y).2 side) := fun {p} h => by
    refine pair (p := fun q => ∀ side, p (q.2 side)) (ae_all_iff.2 fun side => ?_)
    exact Measure.quasiMeasurePreserving_snd.ae ((Measure.quasiMeasurePreserving_eval (μ := fun _ : Bool => Φ.law) side).ae h)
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
    filter_upwards [key, pair (g7 Ω Z T Φ hΦ h0)] with y h1 h2 using h2 _ _ _ _ _ h1.1 h1.2.1
  intro p
  refine ⟨key.mono fun y h => one' h.2.1, key.mono fun y h => one' h.2.2, req.mono fun y h => one' h, fun h => ?_⟩
  filter_upwards [key, req, pair (g8 Ω Z T Φ hΦ h0)] with y h1 h2 h3 using one' (h3 _ _ _ _ _ h1.1 h1.2.1 h2 h)

end CriticalFK.P1698
