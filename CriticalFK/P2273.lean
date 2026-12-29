import CriticalFK.P2273Set
import CriticalFK.P1853Node
import CriticalFK.P1860Nice
import CriticalFK.P1901Disk
import CriticalFK.P1992
import CriticalFK.K13OneLaw
import CriticalFK.P513Sphere

/-! P2273, part 2: **the length of a piece is read near its boundary** (`P2028.Gap2`). The set is `Near`; `R_jumpNodes` gives the law of the cut disks of one branch, `P231.ae_child_test` the test for all of them,
`P1853.slot_good` carries it to every caller and target of almost every exploration. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2273
open K13 P1853
open P231 (TreeSp treeMix LengthLaw frac GoodNode)
open S07 (Node freshTreeUniforms freshMarked)

/-- The first branch of a tree cuts off disks in `Near` only. -/
def FirstNear (c : ℝ) (w : TreeSp) : Prop :=
  ∀ n ch, (S44.branchInField (freshMarked w.1.1 (w.2 [])) c w.1.2).exploration.offspring n = some ch → Near ch.disk.1

theorem first_near (hJ : S44.R_jumpNodes) (c : ℝ) (ρ : Measure ℝ) (hρ : LengthLaw ρ) : ∀ᵐ w ∂treeMix ρ c, FirstNear c w := by
  obtain ⟨m1, m2, m3, -⟩ := (hJ ρ hρ c).1 []
  have h := P231.ae_child_test m1 m3 (m2.mono fun _ h => h.1) test_measurable test_invariant test_le fun l hl => test_K hl
  have h2 := ae_imp_of_ae_restrict h
  exact h2.mono fun w hw n ch hc => test_zero.1 (hw rfl n ch hc)

variable {Λ : Measure Input} [IsProbabilityMeasure Λ] {q : Kernel Input Data}

/-- **All pieces of all callers.** -/
theorem pieces_ae (hC : S02.CLE4SphereLaw) (h6 : S10.P6_1) (hJ : S44.R_jumpNodes) (hΛ : OnSphere Λ) (hq : IsExploration q Λ) :
    ∀ᵐ r ∂(Λ ⊗ₘ q), ∀ n, Met r.2.1 n → ∀ j k ch, (branchOf r.2.1 n j).exploration.offspring k = some ch →
      Near (S05.pulledDisk 2 (quantum r.2.1 n).disk ch.chart) := by
  have hF := field_ae hC h6 (P231.ae_fair P201.U6_1a_new h6.1 h6.2.1) hΛ hq
  have h1 : ∀ᵐ r ∂(Λ ⊗ₘ q), ∀ n k, ∀ z : ℤ, Met r.2.1 n → (caller r.2.1 n).node.mean * S10.heightGap = z * S10.heightGap →
      ∀ᵐ u ∂freshTreeUniforms, FirstNear (z * S10.heightGap) ((((quantum r.2.1 n).disk, source r.2.1 n), S11.unitScalar depth (baseOf r.2) 0 n),
        Function.update u ([] : Node) (frac (((quantum r.2.1 n).disk, source r.2.1 n), target r.2.1 n k))) := by
    refine ae_all_iff.2 fun n => ae_all_iff.2 fun k => ae_all_iff.2 fun z => ?_
    by_cases hk : ∀ b, (S11.slotCaller depth b 0 n).kind ≠ 1
    · exact (slot_good P158.l44 _ (first_near hJ _) hq n (birth_of (birth_tour hq n) hk) k).mono fun r hr hn => hr hn.1
    · push Not at hk
      obtain ⟨b,hb⟩ := hk
      exact ae_of_all _ fun r hn => absurd ((kind_const n _ b).trans hb) hn.2
  filter_upwards [h1, nodes_good hJ hq hF, P1860.ends_ae hq, P1901.mean_int_ae hC h6 hΛ hq] with r a g e i n hn j k ch hc
  have ht : target r.2.1 n j ∈ S04.boundaryCircle := ((e n hn).2.2 j).1
  obtain ⟨z, hz⟩ := i n hn
  have G := g n j hn ht
  obtain ⟨s, hs, H⟩ := G.len
  obtain ⟨u, hu⟩ := (a n j z hn (by rw [hz])).exists
  have hu := hu k ch
  dsimp only at hu
  rw [Function.update_self, P231.fresh_frac (d := ((quantum r.2.1 n).disk, source r.2.1 n)) hs H G.marks.1 ht, ← hz] at hu
  have hch := hu hc
  obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 (show (S05.rawCut 2 _ _ k).map _ = some ch from hc)
  obtain ⟨-, -, rfl⟩ := P100.raw_iff.1 hx
  exact hch

/-- **`P2028.Gap2`**: the total length of the disks which a branch cuts off is read near their boundaries. -/
theorem Gap2_of (h1 : CriticalFK.S02.CLE4SphereLaw) (h2 : CriticalFK.S10.P6_1) (h3 : CriticalFK.S44.R_jumpNodes) : CriticalFK.P2028.Gap2 := by
  refine ⟨{D | Near D}, near_local, fun Ω₀ _ x₀ hx q hq => ?_⟩
  have := K13.surface_finite hx
  exact P1992.lower (P589.FieldInputMeasurable_of (P513.FieldCompanionExtension_of h1 h2.1)) hx hq (pieces_ae h1 h2 h3 (K13.surface_onSphere hx) hq)

end CriticalFK.P2273
#print axioms CriticalFK.P2273.Gap2_of
