import CriticalFK.P1092Repair
import CriticalFK.P203FieldCoupling

/-! Field coupling and canonical-tree assembly for the corrected round-disk
version of P1022.Gap1. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1092
open S10 P801 P1022 P203

def FieldPair (p e f : Bool) (R T : ℕ) (P : Measure (DiskPair R T)) : Prop :=
  IsProbabilityMeasure P ∧
  P.map Prod.fst = gffLaw (fieldBall R) (fun _ => diskBoundary p e) ∧
  P.map Prod.snd = gffLaw (fieldBall T) (fun _ => diskBoundary p f)

def FieldAgreement (n R T : ℕ) : Set (DiskPair R T) :=
  {x | reduceField commonPeriod (restrictField (fieldBall n) x.1) =
    reduceField commonPeriod (restrictField (fieldBall n) x.2)}

theorem canonical_admissible (hF : S43.U6_1a) {p e f : Bool} {n R T : ℕ}
    {P : Measure (DiskPair R T)} (hp : FieldPair p e f R T P)
    {flags : MeasurableSpace (DiskPair R T)} {G : Set (DiskPair R T)}
    (hflags : flags ≤ (Prod.instMeasurableSpace : MeasurableSpace (DiskPair R T)))
    (hG : MeasurableSet[flags] G)
    (halign : ∀ᵐ x ∂P, x ∈ G →
      Nonempty (AlignedRealLift (fieldBall R) (fieldBall T) (fieldBall n) x.1 x.2))
    (hm : @RoundInteriorMarkov _ flags Prod.instMeasurableSpace P
      (fieldBall R) (fieldBall T) (fieldBall n)
      Prod.fst Prod.snd G) : RoundAdmissibleDiskPair p e f n R T P flags G := by
  letI : MeasurableSpace (DiskPair R T) := Prod.instMeasurableSpace
  letI := hp.1
  have hf := measurable_diskHierarchy hF (fieldBall R) (diskBoundary p e)
  have hk := measurable_diskHierarchy hF (fieldBall T) (diskBoundary p f)
  refine ⟨hp.1, ⟨measurable_fst, hf.comp measurable_fst, ?_⟩,
    ⟨measurable_snd, hk.comp measurable_snd, ?_⟩,
    hf.comp (by exact Measurable.of_comap_le le_rfl),
    hk.comp (by exact Measurable.of_comap_le le_rfl),
    measurable_fst.comap_le, measurable_snd.comap_le, hflags, hG, halign, ?_, hm⟩
  · change P.map ((fun h => (h, diskHierarchy (fieldBall R) (diskBoundary p e) h)) ∘
      Prod.fst) = _
    have hh := Measure.map_map (μ := P) (measurable_id.prodMk hf)
      (measurable_fst : Measurable (Prod.fst : DiskPair R T → Fld (fieldBall R)))
    rw [hp.2.1] at hh
    exact hh.symm
  · change P.map ((fun h => (h, diskHierarchy (fieldBall T) (diskBoundary p f) h)) ∘
      Prod.snd) = _
    have hh := Measure.map_map (μ := P) (measurable_id.prodMk hk)
      (measurable_snd : Measurable (Prod.snd : DiskPair R T → Fld (fieldBall T)))
    rw [hp.2.2] at hh
    exact hh.symm
  · change LQGMetric.CondIndepEv (MeasurableSpace.comap id inferInstance) _ _ P
    rw [MeasurableSpace.comap_id]
    exact InteractingSLE.Sec6.condIndepEv_of_le_aeSigma
      le_rfl measurable_snd.comap_le
      (measurable_fst.comap_le.trans (InteractingSLE.LocalSets.le_aeSigma _ _))

/-- Preliminary field agreement, without a claim about the retained flag. -/
def RawCouplings : Prop :=
  ∀ (p : Bool) (n : ℕ) (ε : ℝ), 0 < ε → ∃ N : ℕ, n < N ∧
    ∀ R T : ℕ, N ≤ R → N ≤ T → ∀ e f : Bool,
    ∃ P : Measure (DiskPair R T), FieldPair p e f R T P ∧
      P (FieldAgreement n R T)ᶜ ≤ ENNReal.ofReal ε

/-- Interior resampling obligation for the initial outline. The final plan
splits the analytic specification from its probability-space construction. -/
def BufferedRoundRepair : Prop :=
  ∀ (p e f : Bool) (n R T : ℕ), n + 2 ≤ R → n + 2 ≤ T →
    ∀ P : Measure (DiskPair R T), FieldPair p e f R T P →
    ∃ Q : Measure (DiskPair R T), ∃ flags : MeasurableSpace (DiskPair R T),
    ∃ G : Set (DiskPair R T),
      FieldPair p e f R T Q ∧
      flags ≤ (Prod.instMeasurableSpace : MeasurableSpace (DiskPair R T)) ∧
      MeasurableSet[flags] G ∧
      (∀ᵐ x ∂Q, x ∈ G →
        Nonempty (AlignedRealLift (fieldBall R) (fieldBall T) (fieldBall n) x.1 x.2)) ∧
      @RoundInteriorMarkov _ flags Prod.instMeasurableSpace Q
        (fieldBall R) (fieldBall T) (fieldBall n)
        Prod.fst Prod.snd G ∧ Q Gᶜ ≤ P (FieldAgreement (n + 2) R T)ᶜ

theorem Gap1_outline (hraw : RawCouplings) (hrepair : BufferedRoundRepair) :
    RoundGap1 := by
  intro hF p n ε hε
  obtain ⟨N, hnN, hN⟩ := hraw p (n + 2) ε hε
  refine ⟨N, (by omega), ?_⟩
  intro R T hR hT e f
  obtain ⟨P, hp, herr⟩ := hN R T hR hT e f
  obtain ⟨Q, flags, G, hq, hflags, hG, ha, hm, hb⟩ :=
    hrepair p e f n R T (by omega) (by omega) P hp
  exact ⟨Q, flags, G, canonical_admissible hF hq hflags hG ha hm, hb.trans herr⟩

#print axioms canonical_admissible
#print axioms Gap1_outline
end CriticalFK.P1092
