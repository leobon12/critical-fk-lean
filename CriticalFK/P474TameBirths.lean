import CriticalFK.P474TameTargets

/-! Birth times and cut indices for arbitrary continuous half-plane traces.
These readouts do not require the exceptional input to generate a Loewner chain. -/
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P474.TameSamples
open S05
variable {X : Type} [MeasurableSpace X] (P : TameSamples X)

theorem target_mem_meas {T : X → ℝ≥0} (hT : Measurable T)
    {Q : X → ℂ} (hQ : Measurable Q) :
    MeasurableSet {x | Q x ∈ targetComponent (P.disk x) (P.geo x) (T x)} := by
  have hm := ((P.target_meas hT).prodMk hQ) MoT.S05M2.meas_mem
  convert hm using 1
  ext x
  change Q x ∈ targetComponent (P.disk x) (P.geo x) (T x) ↔
    Q x ∈ interior (targetComponent (P.disk x) (P.geo x) (T x))
  obtain ⟨a, ha, he⟩ := (P112.target_spec (P.marks x) (P.tame x) (T x)).1
  rw [he, ((P.complement_open x _).connectedComponentIn).interior_eq]

def birth (q : ℂ) (x : X) : ℝ≥0∞ :=
  ⨅ n : ℕ, if q ∈ targetComponent (P.disk x) (P.geo x) (rationalTime n)
    then ⊤ else (rationalTime n : ℝ≥0∞)

theorem birth_meas (q : ℂ) : Measurable (P.birth q) := by
  refine Measurable.iInf fun n => ?_
  exact Measurable.ite (P.target_mem_meas measurable_const measurable_const)
    measurable_const measurable_const

theorem birth_eq (q : ℂ) (x : X) :
    birthTime (P.disk x) (P.geo x) q = P.birth q x := by
  refine le_antisymm (le_iInf fun n => ?_) (le_iInf fun s => ?_)
  · split_ifs with hn
    · exact le_top
    · exact iInf_le_of_le ⟨rationalTime n, hn⟩ le_rfl
  · obtain ⟨s, hs⟩ := s
    refine le_of_forall_gt fun c hc => ?_
    obtain ⟨c', h1, h2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hc
    have h1' : s < c' := by exact_mod_cast h1
    obtain ⟨n, hn⟩ := P105.rational_dense.exists_mem_open isOpen_Ioo (nonempty_Ioo.2 h1')
    refine (iInf_le _ n).trans_lt ?_
    rw [ite_eq_right (fun k => hs (P103.target_antitone _ _ hn.1.le k))]
    exact lt_of_lt_of_le (by exact_mod_cast hn.2) h2.le

def rawTime (q : ℂ) (x : X) : ℝ≥0 := (P.birth q x).toNNReal
theorem rawTime_meas (q : ℂ) : Measurable (P.rawTime q) := (P.birth_meas q).ennreal_toNNReal

def off (q : ℂ) (x : X) : Window :=
  win (complementAt (P.disk x) (P.geo x) (P.rawTime q x))
theorem off_meas (q : ℂ) : Measurable (P.off q) := P.complement_meas (P.rawTime_meas q)

def region (q : ℂ) (x : X) : Window := MoT.S05M2.cpt (P.off q x) q
theorem region_meas (q : ℂ) : Measurable (P.region q) :=
  MoT.S05M2.measurable_cpt.comp ((P.off_meas q).prodMk measurable_const)

theorem region_eq (q : ℂ) (x : X) :
    points (P.region q x) = bornRegion (P.disk x) (P.geo x) q := by
  unfold region off rawTime bornRegion
  rw [← P.birth_eq q x]
  change connectedComponentIn (interior _) q = connectedComponentIn _ q
  rw [(P.complement_open x _).interior_eq]

def valid (n : ℕ) (x : X) : Prop :=
  rationalPoint n ∈ IGBlueprint.D ∧ P.birth (rationalPoint n) x < ⊤ ∧
    rationalPoint n ∈ points (P.region (rationalPoint n) x) ∧
    (∀ m < n, rationalPoint m ∉ points (P.region (rationalPoint n) x)) ∧
    rationalPoint n ∉ targetComponent (P.disk x) (P.geo x) (P.rawTime (rationalPoint n) x)

theorem valid_meas (n : ℕ) : MeasurableSet {x | P.valid n x} := by
  have h (m : ℕ) : MeasurableSet {x | rationalPoint m ∈ points (P.region (rationalPoint n) x)} :=
    ((P.region_meas _).prodMk measurable_const) MoT.S05M2.meas_mem
  have hf : MeasurableSet {x | ∀ m < n, rationalPoint m ∉ points (P.region (rationalPoint n) x)} := by
    simp only [ofPred_forall]
    exact MeasurableSet.iInter fun m => MeasurableSet.iInter fun _ => (h m).compl
  exact (MeasurableSet.const _).inter (((P.birth_meas _) measurableSet_Iio).inter
    ((h n).inter (hf.inter
      (P.target_mem_meas (P.rawTime_meas _) measurable_const).compl)))

theorem valid_iff (n : ℕ) (x : X) : P.valid n x ↔
    (P100.Cuts (P.disk x) (P.geo x) (rationalPoint n) ∧
      n = firstProbe (bornRegion (P.disk x) (P.geo x) (rationalPoint n))) := by
  unfold valid P100.Cuts
  simp only [P.region_eq, ← P.birth_eq, rawTime]
  constructor
  · rintro ⟨hq, ht, hr, hn, hd⟩
    refine ⟨⟨hq, ht, hr, ?_⟩, (P106.probe_iff hr).2 hn⟩
    intro he
    apply hd
    rw [← he]
    exact hr
  · rintro ⟨⟨hq, ht, hr, hne⟩, hn⟩
    refine ⟨hq, ht, hr, (P106.probe_iff hr).1 hn, ?_⟩
    intro hd
    apply hne
    apply P112.comp_eq ⟨_, connectedComponentIn_subset _ _ hr, rfl⟩
      (P112.target_spec (P.marks x) (P.tame x) _).1 hr
    simpa only [← P.birth_eq] using hd

end CriticalFK.P474.TameSamples
