import CriticalFK.P888PlanDefs

/-! P888: four independent tasks for the joint root and cell laws.
The perimeter density, positivity, and null-set avoidance are proved in
P888Lengths. The target follows exactly from the four interfaces below. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint MoT
open scoped ENNReal Classical
namespace CriticalFK.P888
open S49 ST3 P719

/-- Construct one Borel view agreeing with the raw view on good inputs.
Use P609.pull_eq (P609Nst), P612.diskChart (P612RootChart), and
P589.mapCollection_joint_continuous (P589Charts); sanitize marks outside H.
Use S05M6.measurable_chg_family for the field. Reads.split/inside and
P607.ae_mark give root agreement. Transfer the dilation-invariant loop
geometry by P626.cells_inherit (P626Restart); P610.cell_borel gives cell
agreement. No disk-law calculation is required. -/
def Gap1 : Prop := S41.C1 → S41.C2 →
  ∀ R : Reader, Reads R → ∃ V : MDuo → Core, ViewVersion R V

/-- Prove the joint root law for a supplied Borel chart version.
First use Reads.law at one fixed mark and invert its sphere chart to
obtain independence of the raw loops and the entire half-plane field.
Then area-mark this joint law, using Reads.law at other marks to identify
the loop marginal. Use P607.E2_marks_of (P607Marks), P430.D2_int
(P430Int), and P607.halfTest_disk_split to retain the total perimeter.
Do not interchange field-dependent area marking with a fixed-mark law. -/
def Gap2 : Prop := ∀ (R : Reader), Reads R →
  ∀ V : MDuo → Core, ViewVersion R V →
    ∀ Φ : ℝ × Core → ℝ≥0∞, Measurable Φ →
      ∫⁻ p, Φ (total p.1.1, V p) ∂markedLaw =
        ∫⁻ l in Ioi (0 : ℝ), ENNReal.ofReal l⁻¹ *
          ∫⁻ y, Φ (l, y) ∂coreLaw l

/-- Identify the area-marked normalized disk kernel, including loops.
Use P610.mean_identify (P610Kernel), P467.ker_cell (P467Ker),
P607.normalized_prescribed (P607Integrals), and P607.root_integral_disc
(P607Marks). Reads.dil transports the loop readout through normalization;
Reads.law gives independence before normalization, not pointwise in h.
Use ViewVersion.good on the inherited simple half-plane loop event.
Prove equality of measures to get all tests on one full length set;
zeroLevel_law removes v. -/
def Gap3 : Prop := ∀ (R : Reader), Reads R →
  ∀ V : MDuo → Core, ViewVersion R V → KernelLaw V

/-- Pass a supplied marked-kernel law through one occupied tree cell.
Use P610.marked_cell_integral (P610Transport), P467.levs and wl_DD
(P467Base), and P467.DD_act/Lev.av' (P467Ind). Apply singleton CI with
parent-perimeter weights, then extend to joint measurable tests.
Localize the parent perimeter to finite intervals using P888.total_integral;
use cell_lengths_transfer to evaluate KernelLaw outside its null set.
No loop geometry or disk normalization remains. -/
def Gap4 : Prop := S41.C1 → S41.C2 →
  ∀ V : MDuo → Core, Measurable V → KernelLaw V →
    ∀ (s : Side) (σ : List ℕ), σ ≠ [] →
      ∀ Φ : ℝ × Core → ℝ≥0∞, Measurable Φ →
        ∫⁻ p in At s σ, Φ (total p.1.1, V (content s σ p)) ∂markedLaw =
          ∫⁻ x, (S44.cell s x σ).elim 0 (fun v =>
            ∫⁻ y, Φ (total x.1, y) ∂coreLaw (total v.duo.1)) ∂S44.duoLaw

theorem Gap1_plan (g1 : Gap1) (g2 : Gap2) (g3 : Gap3) (g4 : Gap4) :
    CriticalFK.P719.Gap1 := by
  intro c1 c2 R hR
  obtain ⟨V, hV⟩ := g1 c1 c2 R hR
  refine ⟨hV.mview, ?_, fun f mf => whole mf, lengths c1 c2,
    fun s σ hσ => hV.mcell c1 c2 s hσ, ?_, null_lengths c1 c2⟩
  · intro Φ mΦ
    refine (lintegral_congr_ae ?_).trans (g2 R hR V hV Φ mΦ)
    filter_upwards [hV.root] with p hp
    rw [hp]
  · intro s σ hσ Φ mΦ
    refine (lintegral_congr_ae ?_).trans
      (g4 c1 c2 V hV.measurable (g3 R hR V hV) s σ hσ Φ mΦ)
    filter_upwards [hV.cell s σ hσ] with p hp
    rw [hp]

end CriticalFK.P888
#print axioms CriticalFK.P888.Gap1_plan
