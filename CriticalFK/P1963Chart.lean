import CriticalFK.P1963Sob
import CriticalFK.P1864Slots
import CriticalFK.P637DiskView
import CriticalFK.P495SidesTopology
import CriticalFK.P1942Defs

/-! P1963, part 2: the charts of `P1942.SideCharts` are tame charts of the two sides of a wall (`side_tame`). -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Real Classical
namespace CriticalFK.P1963
open S08 S10 S11 P1942
open ST3 (Loop)

/-- The chart e as a quantum chart; the disk plays no part. -/
def qOf (e : SphereClosureMap) : QuantumChart := ⟨(0,0,0),e⟩

theorem embed_eq (e : SphereClosureMap) {z : ℂ} (hz : ‖z‖ ≤ 1) : (qOf e).embed z = closureExtension e z := by
  have h : z ∈ Metric.closedBall (0:ℂ) 1 := mem_closedBall_zero_iff.2 hz
  unfold closureExtension
  rw [dite_eq_left h]
  show e (closedRetraction z) = _
  exact congrArg e (closedRetraction_of_mem ⟨z,h⟩)

/-- One chart of the pair. -/
def OneChart (S : Set Sph) (e : SphereClosureMap) : Prop :=
  Function.Injective e ∧ ∃ (M : ST3.Sphere ≃ₜ ST3.Sphere) (φ : ℂ → ℂ), ST2.IsMobius M ∧ DifferentiableOn ℂ φ (Metric.ball 0 1) ∧
    InjOn φ (Metric.ball 0 1) ∧ (fun z => M (OnePoint.some (φ z))) '' Metric.ball 0 1 = S ∧
    ∀ z ∈ Metric.ball (0 : ℂ) 1, closureExtension e z = M (OnePoint.some (φ z))

variable {S : Set Sph} {e : SphereClosureMap}

theorem inj_embed (h : Function.Injective e) : InjOn (qOf e).embed P223.cB := by
  intro z hz w hw he
  have hz' := P223.mem_cB.1 hz
  have hw' := P223.mem_cB.1 hw
  rw [embed_eq e hz', embed_eq e hw'] at he
  unfold closureExtension at he
  rw [dite_eq_left (mem_closedBall_zero_iff.2 hz'), dite_eq_left (mem_closedBall_zero_iff.2 hw')] at he
  exact congrArg Subtype.val (h he)

theorem OneChart.image (h : OneChart S e) : (qOf e).embed '' IGBlueprint.D = S := by
  obtain ⟨-, M, φ, -, -, -, h1, h2⟩ := h
  rw [← h1]
  refine image_congr fun z hz => ?_
  rw [embed_eq e (P223.mem_D.1 hz).le, h2 z hz]

theorem OneChart.fits (h : OneChart S e) (ho : IsOpen S) (hc : IsConnected S) : P223.Fits (qOf e) (win (pt ⁻¹' S)) := by
  have hi := inj_embed h.1
  have him := h.image
  obtain ⟨-, M, φ, hM, hd, -, h1, h2⟩ := h
  have hb : ∀ {z : ℂ}, z ∈ IGBlueprint.D → (qOf e).embed z = M (pt (φ z)) := fun {z} hz => by
    rw [embed_eq e (P223.mem_D.1 hz).le, h2 z hz]; rfl
  refine ⟨⟨S, (ho.preimage P223.pt_emb.continuous).interior_eq.symm, IGBlueprint.Lib.SphereRiemann.isRegion_disc, ⟨ho, hc⟩, ?_, ?_, ?_⟩, hi⟩
  · refine ⟨?_, ?_, ?_⟩
    · rintro _ ⟨z, hz, rfl⟩; rw [← him]; exact mem_image_of_mem _ hz
    · rintro _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩ he
      exact congrArg pt (hi (subset_closure hz) (subset_closure hw) he)
    · rw [← him]; rintro _ ⟨z, hz, rfl⟩; exact ⟨pt z, mem_image_of_mem _ hz, rfl⟩
  · exact (P227.sphere_embed hi).1.mono subset_closure
  · rintro z hz hp
    have hz : z ∈ IGBlueprint.D := by
      obtain ⟨w, hw, he⟩ := hz; exact OnePoint.coe_injective he ▸ hw
    have hp : (qOf e).embed z ≠ pole := hp
    rw [hb hz] at hp
    have h3 := DifferentiableAt.comp z (show DifferentiableAt ℂ (value ∘ M ∘ pt) (φ z) from P637.mobius_holo hM (z := φ z) hp) (hd.differentiableAt (Metric.isOpen_ball.mem_nhds hz))
    refine h3.congr_of_eventuallyEq ?_
    filter_upwards [Metric.isOpen_ball.mem_nhds hz] with w hw
    show value ((qOf e).embed w) = _
    rw [hb hw]; rfl

variable {T R : Set Sph}

/-- **The chart of a side is tame.** -/
theorem OneChart.tame (h : OneChart S e) (hS : P209.TwoSides T S R) (hp : pole ∉ T) : P227.Tame (qOf e) (win (pt ⁻¹' S)) := by
  have hi := inj_embed h.1
  have him := h.image
  have hcl : (qOf e).embed '' P223.cB = closure S := by rw [← P223.closure_image, him]
  refine ⟨h.fits hS.openA hS.connA, fun z hz he => ?_, fun _ => ?_⟩
  · have h1 : pole ∈ closure S := by rw [← hcl, ← he]; exact mem_image_of_mem _ (P223.mem_cB.2 hz.le)
    have h2 : pole ∈ S ∪ R := hS.union.symm ▸ hp
    rcases h2 with h2 | h2
    · rw [← him] at h2
      obtain ⟨w, hw, e'⟩ := h2
      have := hi (P223.mem_cB.2 hz.le) (P223.D_cB hw) (he.trans e'.symm)
      rw [← this] at hw
      exact absurd hz (P223.mem_D.1 hw).ne
    · exact (hS.disj.symm.closure_right hS.openB).le_bot ⟨h2, h1⟩
  · rw [hcl]
    obtain ⟨x, hx⟩ := hS.connB.nonempty
    obtain ⟨_, hz, ⟨z, rfl⟩⟩ := _root_.mem_closure_iff.1 ((OnePoint.denseRange_coe (X := ℂ)) x) _ hS.openB hx
    exact ⟨z, fun h1 => (hS.disj.symm.closure_right hS.openB).le_bot ⟨hz, h1⟩⟩

theorem oneChart_of {L : Loop} {c : Bool} {e : Bool → SphereClosureMap} (h : SideCharts L c e) (b : Bool) :
    OneChart (sideDomain L (xor c b)) (e b) := h b

theorem sides_at {L : Loop} (hs : L.IsSimple) (hp : pole ∉ L.trace) (c : Bool) :
    P209.TwoSides L.trace (sideDomain L c) (sideDomain L (!c)) := by
  cases c
  exacts [P495.sideDomains_twoSides hs hp, (P495.sideDomains_twoSides hs hp).symm]

/-- The window of a side. -/
def sideWin (L : Loop) (c : Bool) : Window := win (pt ⁻¹' sideDomain L c)

theorem side_tame {L : Loop} {c : Bool} {e : Bool → SphereClosureMap} (h : SideCharts L c e) (hs : L.IsSimple) (hp : pole ∉ L.trace)
    (b : Bool) : P227.Tame (qOf (e b)) (sideWin L (xor c b)) :=
  (oneChart_of h b).tame (sides_at hs hp _) hp

end CriticalFK.P1963
