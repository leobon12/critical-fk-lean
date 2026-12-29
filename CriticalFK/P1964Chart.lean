import CriticalFK.P1964Loops
import CriticalFK.P1864Slots
import CriticalFK.P637DiskView
import CriticalFK.P495SidesTopology

/-! P1964: the charts of `P1942.SideCharts` are tame quantum charts of the sides (`tame_of`; the argument of `P1963Chart`), and what holds for almost
every field of the disk in such a chart (`fine_ae`). -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal Classical
namespace CriticalFK.P1964
open S08 S10 S11 P1942
open S44 (levelLaw)
open ST3 (Loop)

/-- The chart e as a quantum chart; its disk plays no part. -/
def qc (e : SphereClosureMap) : QuantumChart := ⟨(0,0,0),e⟩

theorem qc_embed (e : SphereClosureMap) {z : ℂ} (hz : ‖z‖ ≤ 1) : (qc e).embed z = closureExtension e z := by
  have h : z ∈ Metric.closedBall (0:ℂ) 1 := mem_closedBall_zero_iff.2 hz
  unfold closureExtension
  rw [dite_eq_left h]
  exact congrArg e (closedRetraction_of_mem ⟨z,h⟩)

theorem qc_inj {e : SphereClosureMap} (h : Function.Injective e) : InjOn (qc e).embed P223.cB := by
  intro z hz w hw he
  have hz' := P223.mem_cB.1 hz
  have hw' := P223.mem_cB.1 hw
  rw [qc_embed e hz', qc_embed e hw'] at he
  unfold closureExtension at he
  rw [dite_eq_left (mem_closedBall_zero_iff.2 hz'), dite_eq_left (mem_closedBall_zero_iff.2 hw')] at he
  exact congrArg Subtype.val (h he)

variable {S T R : Set Sph}

/-- The window of a set of the sphere. -/
def wn (S : Set Sph) : Window := win (pt ⁻¹' S)

theorem tame_of {L : Loop} {c : Bool} {e : Bool → SphereClosureMap} (h : SideCharts L c e) (hs : L.IsSimple) (hp : pole ∉ L.trace) (b : Bool) :
    (qc (e b)).embed '' IGBlueprint.D = sideDomain L (xor c b) ∧ P227.Tame (qc (e b)) (wn (sideDomain L (xor c b))) := by
  obtain ⟨hinj, M, φ, hM, hd, -, h1, h2⟩ := h b
  have hi := qc_inj hinj
  have hS : P209.TwoSides L.trace (sideDomain L (xor c b)) (sideDomain L (!(xor c b))) := by
    cases xor c b
    exacts [P495.sideDomains_twoSides hs hp, (P495.sideDomains_twoSides hs hp).symm]
  revert h1 hS
  generalize sideDomain L (xor c b) = S
  generalize sideDomain L (!(xor c b)) = R
  intro h1 hS
  have hb : ∀ {z : ℂ}, z ∈ IGBlueprint.D → (qc (e b)).embed z = M (pt (φ z)) := fun {z} hz => by
    rw [qc_embed (e b) (P223.mem_D.1 hz).le, h2 z hz]; rfl
  have him : (qc (e b)).embed '' IGBlueprint.D = S := by
    rw [← h1]; exact image_congr fun z hz => hb hz
  have hcl : (qc (e b)).embed '' P223.cB = closure S := by rw [← P223.closure_image, him]
  refine ⟨him, ⟨⟨S, (hS.openA.preimage P223.pt_emb.continuous).interior_eq.symm, IGBlueprint.Lib.SphereRiemann.isRegion_disc, ⟨hS.openA, hS.connA⟩, ?_, ?_, ?_⟩, hi⟩, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · rintro _ ⟨z, hz, rfl⟩; rw [← him]; exact mem_image_of_mem _ hz
    · rintro _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩ he
      exact congrArg pt (hi (subset_closure hz) (subset_closure hw) he)
    · rw [← him]; rintro _ ⟨z, hz, rfl⟩; exact ⟨pt z, mem_image_of_mem _ hz, rfl⟩
  · exact (P227.sphere_embed hi).1.mono subset_closure
  · rintro z hz hp
    have hz : z ∈ IGBlueprint.D := by
      obtain ⟨w, hw, he⟩ := hz; exact OnePoint.coe_injective he ▸ hw
    have hp : (qc (e b)).embed z ≠ pole := hp
    rw [hb hz] at hp
    have h0 : DifferentiableAt ℂ (fun w => value (M (pt w))) (φ z) := P637.mobius_holo hM hp
    have h3 := h0.comp z (hd.differentiableAt (Metric.isOpen_ball.mem_nhds hz))
    refine h3.congr_of_eventuallyEq ?_
    filter_upwards [Metric.isOpen_ball.mem_nhds hz] with w hw
    show value ((qc (e b)).embed w) = _
    rw [hb hw]; rfl
  · intro z hz he
    have h1 : pole ∈ closure S := by rw [← hcl, ← he]; exact mem_image_of_mem _ (P223.mem_cB.2 hz.le)
    have h2 : pole ∈ S ∪ R := hS.union.symm ▸ hp
    rcases h2 with h2 | h2
    · rw [← him] at h2
      obtain ⟨w, hw, e'⟩ := h2
      have := hi (P223.mem_cB.2 hz.le) (P223.D_cB hw) (he.trans e'.symm)
      rw [← this] at hw
      exact absurd hz (P223.mem_D.1 hw).ne
    · exact (hS.disj.symm.closure_right hS.openB).le_bot ⟨h2, h1⟩
  · intro _
    rw [hcl]
    obtain ⟨x, hx⟩ := hS.connB.nonempty
    obtain ⟨_, hz, ⟨z, rfl⟩⟩ := _root_.mem_closure_iff.1 ((OnePoint.denseRange_coe (X := ℂ)) x) _ hS.openB hx
    exact ⟨z, fun h1 => (hS.disj.symm.closure_right hS.openB).le_bot ⟨hz, h1⟩⟩

/-! ### Fields in one chart -/

/-- The value of `unitScalar` when there is no reading. -/
def dflt : Fld dWin := Classical.choice ⟨0⟩

/-- What is used of the field v of the disk, for the constant m. -/
structure Fine (q : QuantumChart) (D : Window) (m : ℝ) (v : Fld dWin) : Prop where
  corr : ∀ T : Fld D, q.Pulls 0 T (shift v m) → Corr q D m (shift v m) T
  inside : P38.ChildClosureInside dWin m (shift v m)
  moved : P475.Shift m v
  real : shift v m ≠ dflt

theorem fine_ae {q : QuantumChart} {D : Window} (h : P227.Tame q D) (m : ℝ) : ∀ᵐ v ∂levelLaw 0, Fine q D m v := by
  have h2 : S43.U6_1a := P201.U6_1a_new
  obtain ⟨A, mA, fA, nA⟩ := P231.exists_atom_cover dflt
  have a := ((corr_ae h m).and (P38.ae_childClosureInside h2.1 P609.bdd m)).and (measure_eq_zero_iff_ae_notMem.1 (nA m))
  have e := P38.gff_map_fieldHeightEquiv P214.adm_disk 0 m
  rw [zero_add] at e
  rw [← e] at a
  filter_upwards [ae_of_ae_map (P38.fieldHeightEquiv dWin m).measurable.aemeasurable a, P475.ae_shift h2 m] with v ⟨⟨a1, a2⟩, a3⟩ a4
  exact ⟨a1, a2, a4, fun k => a3 (by show shift v m ∈ A; rw [k]; exact fA)⟩

/-- All constants which a wall can have. -/
def AllFine (q : QuantumChart) (D : Window) (v : Fld dWin) : Prop := ∀ (l : ℤ) (s : Side), Fine q D (sideHeight (integerHeight l) s) v

theorem allFine_ae {q : QuantumChart} {D : Window} (h : P227.Tame q D) : ∀ᵐ v ∂levelLaw 0, AllFine q D v := by
  have a := ae_all_iff.2 fun l : ℤ => (fine_ae h (sideHeight (integerHeight l) .left)).and (fine_ae h (sideHeight (integerHeight l) .right))
  filter_upwards [a] with v hv l s
  cases s
  exacts [(hv l).1, (hv l).2]

end CriticalFK.P1964
