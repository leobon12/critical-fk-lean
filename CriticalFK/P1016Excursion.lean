import CriticalFK.P801LocalDefs
import CriticalFK.P205Side
import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Topology.Order.LeftRight

/-! A component of the angular preimage handles arbitrary closed contact
sets, including a single contact with an excursion of one full turn. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology IGBlueprint
namespace CriticalFK.P1016
open S10 P801

/-- An excursion between two forbidden parameters has frontier endpoints. -/
theorem bounded_excursion {X : Type*} [TopologicalSpace X]
    {γ : ℝ → X} (hc : Continuous γ) {Q : Set X} (hQ : IsOpen Q)
    {a b x : ℝ} (hx : x ∈ Ioo a b) (hxin : γ x ∈ Q)
    (ha : γ a ∉ Q) (hb : γ b ∉ Q) :
    ∃ I : Set ℝ, IsOpen I ∧ IsConnected I ∧ I.Nonempty ∧
      Bornology.IsBounded I ∧ (∀ t ∈ I, γ t ∈ Q) ∧
      γ (sInf I) ∈ frontier Q ∧ γ (sSup I) ∈ frontier Q ∧
      sSup I - sInf I ≤ b - a := by
  let A := γ ⁻¹' Q ∩ Ioo a b
  let I := connectedComponentIn A x
  have hA : IsOpen A := (hQ.preimage hc).inter isOpen_Ioo
  have hI : IsOpen I := hA.connectedComponentIn
  have hsub : I ⊆ A := connectedComponentIn_subset _ _
  have hne : I.Nonempty := ⟨x, mem_connectedComponentIn ⟨hxin, hx⟩⟩
  have hbox : I ⊆ Icc a b := fun t ht => ⟨(hsub ht).2.1.le, (hsub ht).2.2.le⟩
  have hbd : Bornology.IsBounded I := (isCompact_Icc.isBounded).subset hbox
  have hcl : closure I ⊆ Icc a b := closure_minimal hbox isClosed_Icc
  have hrel : ∀ y ∈ closure I, y ∈ A → y ∈ I := by
    intro y hy hyA
    have ho : IsOpen (connectedComponentIn A y) := hA.connectedComponentIn
    obtain ⟨z, hz, hzI⟩ := mem_closure_iff.1 hy _ ho (mem_connectedComponentIn hyA)
    have he : connectedComponentIn A y = I :=
      (connectedComponentIn_eq hz).trans (connectedComponentIn_eq hzI).symm
    exact he ▸ mem_connectedComponentIn hyA
  have hlo : sInf I ∈ closure I := csInf_mem_closure hne hbd.bddBelow
  have hhi : sSup I ∈ closure I := csSup_mem_closure hne hbd.bddAbove
  have hnlo : sInf I ∉ I := by
    intro hm
    obtain ⟨y, hyl, hyI⟩ :=
      Filter.Eventually.exists_lt (p := fun y => y ∈ I) (hI.mem_nhds hm)
    exact (not_lt_of_ge (csInf_le hbd.bddBelow hyI)) hyl
  have hnhi : sSup I ∉ I := by
    intro hm
    obtain ⟨y, hyl, hyI⟩ :=
      Filter.Eventually.exists_gt (p := fun y => y ∈ I) (hI.mem_nhds hm)
    exact (not_lt_of_ge (le_csSup hbd.bddAbove hyI)) hyl
  have hend : ∀ y ∈ closure I, y ∉ I → γ y ∈ frontier Q := by
    intro y hy hyI
    rw [hQ.frontier_eq]
    refine ⟨?_, ?_⟩
    · exact closure_mono (image_subset_iff.2 fun t ht => (hsub ht).1)
        (image_closure_subset_closure_image hc (mem_image_of_mem _ hy))
    · intro hyQ
      have hbds := hcl hy
      have hya : a < y := lt_of_le_of_ne hbds.1 (fun e => ha (e ▸ hyQ))
      have hyb : y < b := lt_of_le_of_ne hbds.2 (fun e => hb (e ▸ hyQ))
      exact hyI (hrel y hy ⟨hyQ, hya, hyb⟩)
  refine ⟨I, hI, ⟨hne, isPreconnected_connectedComponentIn⟩, hne, hbd,
    fun t ht => (hsub ht).1, hend _ hlo hnlo, hend _ hhi hnhi, ?_⟩
  have hl := (hcl hlo).1
  have hu := (hcl hhi).2
  linarith

theorem cis_periodic : Function.Periodic cis (2 * Real.pi) := by
  intro t
  unfold cis
  rw [show ((t + 2 * Real.pi : ℝ) : ℂ) * Complex.I =
    (t : ℂ) * Complex.I + 2 * Real.pi * Complex.I by push_cast; ring]
  exact Complex.exp_periodic _

/-- A boundary meeting an open set and its frontier has a proper angular
component. No finiteness or separation assumption on the contacts is used. -/
theorem properBoundaryComponent_of_meets {Q E : Region}
    (hQ : IsOpen Q) {f : SphereMap} (hf : Extended f disc E)
    (hi : InjOn f (closure disc))
    (hin : (frontier E ∩ Q).Nonempty)
    (hcontact : (frontier E ∩ frontier Q).Nonempty) :
    ProperBoundaryComponent Q E := by
  let γ : ℝ → ST3.Sphere := fun t => f (cis t)
  have hγ : Continuous γ := hf.2.comp_continuous
    Lib.N77_4Narrow.continuous_cpt (fun t => by
      apply Lib.ArcNonconstancy.unitCircle_subset
      exact mem_image_of_mem pt
        (mem_sphere_zero_iff_norm.2 (Complex.norm_exp_ofReal_mul_I t)))
  have hper : Function.Periodic γ (2 * Real.pi) := fun t => by
    dsimp [γ]
    rw [cis_periodic t]
  have hrange : frontier E ⊆ range γ := by
    rw [Lib.N77_4Narrow.frontier_eq_image hf, Lib.N77_4Narrow.unitCircle_eq_image]
    rintro y ⟨z, ⟨t, ht, rfl⟩, rfl⟩
    exact ⟨t, rfl⟩
  obtain ⟨y, hyE, hyQ⟩ := hcontact
  obtain ⟨a, rfl⟩ := hrange hyE
  have ha : γ a ∉ Q := by
    rw [hQ.frontier_eq] at hyQ
    exact hyQ.2
  obtain ⟨z, hzE, hzQ⟩ := hin
  obtain ⟨t, rfl⟩ := hrange hzE
  have hp : 0 < 2 * Real.pi := by positivity
  obtain ⟨n, hn, _⟩ := existsUnique_sub_zsmul_mem_Ico hp t a
  let x := t - n • (2 * Real.pi)
  have hxin : γ x ∈ Q := by simpa only [x, hper.sub_zsmul_eq] using hzQ
  have hx : x ∈ Ioo a (a + 2 * Real.pi) :=
    ⟨lt_of_le_of_ne hn.1 (fun he => ha (he ▸ hxin)), hn.2⟩
  have hb : γ (a + 2 * Real.pi) ∉ Q := by simpa only [hper a] using ha
  obtain ⟨I, ho, hc, hne, hbd, hinside, hlo, hhi, hlen⟩ :=
    bounded_excursion hγ hQ hx hxin ha hb
  refine ⟨f, hf, hi, I, ho, hc, hne, hbd, hinside, hlo, hhi, ?_⟩
  linarith

end CriticalFK.P1016
