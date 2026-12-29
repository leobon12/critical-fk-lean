import CriticalFK.P106Ae
import CriticalFK.P105Excursion
import CriticalFK.P112Parent

/-! P106: the birth time of a rational probe is a measurable function of the branch. -/
noncomputable section
open Set Filter Topology MeasureTheory MoT
open IGBlueprint hiding H
open scoped ENNReal NNReal Classical
namespace CriticalFK.P106
open CriticalFK.S05
open QuantumZipper (H fwdMap fwdMapInv fwdHull)

/-- The parent with zero field; the geometry of the branch is the same for every field. -/
def d0 : MarkedD := fieldParent 0

theorem target_field (h : S04.StripField) (g : Geometry) (s : ℝ≥0) :
    targetComponent (fieldParent h) g s = targetComponent d0 g s := rfl
theorem birth_field (h : S04.StripField) (g : Geometry) (q : ℂ) :
    birthTime (fieldParent h) g q = birthTime d0 g q := rfl
theorem region_field (h : S04.StripField) (g : Geometry) (q : ℂ) :
    bornRegion (fieldParent h) g q = bornRegion d0 g q := rfl
theorem side_field (h : S04.StripField) (g : Geometry) (q : ℂ) :
    birthSide (fieldParent h) g q = birthSide d0 g q := rfl
theorem trace_field (h : S04.StripField) (g : Geometry) (s : ℝ≥0) :
    parentTrace (fieldParent h) g s = parentTrace d0 g s := rfl
theorem prime_field (h : S04.StripField) (g : Geometry) (c : PinchDisk S05.D) :
    incomingPrime (fieldParent h) g c = incomingPrime d0 g c := rfl

theorem Gen.ok {g : Geometry} (h : Gen g) : Ok g := ⟨h.tame, h.full0, h.cont, h.zero⟩

theorem DW_eq {g : Geometry} (h : Gen g) (s : ℝ≥0) : DW g s = dom g s := by
  unfold DW dom; rw [Wr_eq h.ok]

theorem points_DW (g : Geometry) (s : ℝ≥0) : points (win (DW g s)) = DW g s := (DW_open g s).interior_eq

theorem uncayley_mem {q : ℂ} (hq : q ∈ IGBlueprint.D) : S04.uncayley q ∈ H := by
  obtain ⟨z, hz, rfl⟩ := cayley_bij.surjOn hq
  rw [P101.uncayley_cayley (le_of_lt hz)]; exact hz

theorem cayley_uncayley {q : ℂ} (hq : q ∈ IGBlueprint.D) : S04.cayley (S04.uncayley q) = q := by
  obtain ⟨z, hz, rfl⟩ := cayley_bij.surjOn hq
  rw [P101.uncayley_cayley (le_of_lt hz)]

theorem mem_target {g : Geometry} (hg : Gen g) {q : ℂ} (hq : q ∈ IGBlueprint.D) (s : ℝ≥0) :
    q ∈ targetComponent d0 g s ↔ S04.uncayley q ∈ DW g s := by
  unfold d0
  rw [target_eq 0 hg, DW_eq hg]
  constructor
  · rintro ⟨z, hz, rfl⟩
    rwa [P101.uncayley_cayley (le_of_lt hz.1)]
  · exact fun h => ⟨_, h, cayley_uncayley hq⟩

/-- The birth time, read at countably many times. -/
def BT (q : ℂ) (g : Geometry) : ℝ≥0∞ :=
  ⨅ n : ℕ, if S04.uncayley q ∈ DW g (rationalTime n) then ⊤ else (rationalTime n : ℝ≥0∞)

theorem measurableSet_DW {Ω : Type*} [MeasurableSpace Ω] {G : Ω → Geometry} {S : Ω → ℝ≥0} {Z : Ω → ℂ}
    (hG : Measurable G) (hS : Measurable S) (hZ : Measurable Z) :
    MeasurableSet {ω | Z ω ∈ DW (G ω) (S ω)} := by
  have h : Measurable fun ω => (win (DW (G ω) (S ω)), Z ω) := (DW_meas hG hS).prodMk hZ
  have := h MoT.S05M2.meas_mem
  convert this using 1
  ext ω
  show _ ↔ Z ω ∈ points (win (DW (G ω) (S ω)))
  rw [points_DW]; rfl

theorem BT_meas (q : ℂ) : Measurable (BT q) := by
  refine Measurable.iInf fun n => ?_
  exact Measurable.ite (measurableSet_DW measurable_id measurable_const measurable_const)
    measurable_const measurable_const

theorem BT_eq {g : Geometry} (hg : Gen g) {q : ℂ} (hq : q ∈ IGBlueprint.D) :
    birthTime d0 g q = BT q g := by
  refine le_antisymm (le_iInf fun n => ?_) (le_iInf fun s => ?_)
  · split_ifs with h
    · exact le_top
    · exact iInf_le_of_le ⟨rationalTime n, fun k => h ((mem_target hg hq _).1 k)⟩ le_rfl
  · obtain ⟨s, hs⟩ := s
    refine le_of_forall_gt fun c hc => ?_
    obtain ⟨c', h1, h2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hc
    have h1' : s < c' := by exact_mod_cast h1
    obtain ⟨n, hn⟩ := P105.rational_dense.exists_mem_open isOpen_Ioo (nonempty_Ioo.2 h1')
    refine (iInf_le _ n).trans_lt ?_
    rw [ite_eq_right (fun k => hs (P103.target_antitone d0 g hn.1.le ((mem_target hg hq _).2 k)))]
    exact lt_of_lt_of_le (by exact_mod_cast hn.2) h2.le

end CriticalFK.P106
