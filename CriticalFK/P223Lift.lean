import CriticalFK.P208Campbell
import CriticalFK.S10StatementsPalm
import CriticalFK.S10StatementsReconstruction
import CriticalFK.P223FiniteRange
import Mathlib.Probability.Kernel.Composition.MeasureCompProd

/-! The real lift at the n-th selected wall is a measurable function of the
field alone, up to a null set. Inputs: the measurability clause of U6.1f, the
wall kernel of U6.1b and the measurable selection of U6.1h. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open IGBlueprint hiding Wall
open scoped ENNReal Classical
namespace CriticalFK.P223
open S10

/-- A function of the first coordinate which is measurable on the product is
measurable on the base. -/
theorem descend_aemeasurable {X Y Z : Type} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] [StandardBorelSpace Z] (μ : Measure X) [IsProbabilityMeasure μ]
    (K : Kernel X Y) [IsMarkovKernel K] (f : X → Z) (g : X × Y → Z) (hg : Measurable g)
    (hfg : ∀ᵐ p ∂μ.compProd K, f p.1 = g p) : AEMeasurable f μ := by
  have h1 : ∀ᵐ x ∂μ, ∀ᵐ y ∂K x, f x = g (x, y) := Measure.ae_ae_of_ae_compProd hfg
  have hn : NullMeasurable f μ := by
    intro B hB
    let E : Set X := {x | K x {y | g (x, y) ∈ B} = 1}
    have hE : MeasurableSet E :=
      measurableSet_eq_fun (Kernel.measurable_kernel_prodMk_left (hg hB)) measurable_const
    refine NullMeasurableSet.congr hE.nullMeasurableSet ?_
    filter_upwards [h1] with x hx
    refine propext ?_
    change K x {y | g (x, y) ∈ B} = 1 ↔ f x ∈ B
    by_cases hf : f x ∈ B
    · refine iff_of_true ?_ hf
      refine (measure_congr (eventuallyEq_univ.2 ?_)).trans measure_univ
      filter_upwards [hx] with y hy
      exact hy ▸ hf
    · refine iff_of_false ?_ hf
      have h0 : K x {y | g (x, y) ∈ B} = 0 := by
        rw [measure_eq_zero_iff_ae_notMem]
        filter_upwards [hx] with y hy
        exact fun h => hf (hy ▸ h)
      rw [h0]; exact zero_ne_one
  exact hn.aemeasurable

def Matches (F : AuxiliaryField → WallSystem) (n m : ℕ) (x : WallSample) : Prop :=
  x.2 m ≠ none ∧ (selectedWall x.2 m).loop = (selectedWall (F x.1) n).loop

theorem measurable_matches {F : AuxiliaryField → WallSystem} (hF : Measurable F) (n m : ℕ) :
    MeasurableSet {x : WallSample | Matches F n m x} := by
  let _ := P12.loop_secondCountable
  have hl : Measurable (fun W : Wall => W.loop) := P206.measurable_wallCode.fst
  have h1 : Measurable fun x : WallSample => (selectedWall x.2 m).loop :=
    hl.comp ((P208.measurable_selectedWall m).comp measurable_snd)
  have h2 : Measurable fun x : WallSample => (selectedWall (F x.1) n).loop :=
    hl.comp ((P208.measurable_selectedWall n).comp (hF.comp measurable_fst))
  have h3 : MeasurableSet {x : WallSample | x.2 m ≠ none} :=
    (Lib.N34_2.measurableSet_option_ne_none Wall).preimage
      ((measurable_pi_apply m).comp measurable_snd)
  exact h3.inter (measurableSet_eq_fun h1 h2)

private theorem matchIx_exists (F : AuxiliaryField → WallSystem) (n : ℕ) (x : WallSample) :
    ∃ m, Matches F n m x ∨ ∀ k, ¬ Matches F n k x := by
  by_cases h : ∃ m, Matches F n m x
  · exact h.imp fun _ => Or.inl
  · exact ⟨0, Or.inr (not_exists.1 h)⟩

def matchIx (F : AuxiliaryField → WallSystem) (n : ℕ) (x : WallSample) : ℕ :=
  Nat.find (matchIx_exists F n x)

theorem measurable_matchIx {F : AuxiliaryField → WallSystem} (hF : Measurable F) (n : ℕ) :
    Measurable (matchIx F n) := by
  refine measurable_find _ fun m => (measurable_matches hF n m).union ?_
  have : {x | ∀ k, ¬ Matches F n k x} = ⋂ k, {x | Matches F n k x}ᶜ := by ext; simp
  change MeasurableSet {x | ∀ k, ¬ Matches F n k x}
  rw [this]
  exact MeasurableSet.iInter fun k => (measurable_matches hF n k).compl

/-- The lift at the n-th wall of the selected system of parity p. -/
theorem exists_measurable_lift (hb : U6_1b) (hh : U6_1h) (hf : U6_1f_measurability)
    (p : Bool) (n : ℕ) : ∃ L : AuxiliaryField → PlaneField, Measurable L ∧
      ∀ᵐ J ∂auxiliaryLaw, ∀ W, walls p J n = some W → liftAtWall J W = L J := by
  let _ : Fact (points (⊤ : Window)).Nonempty := ⟨⟨0, trivial⟩⟩
  let _ : StandardBorelSpace PlaneField := LQGMetric.standardBorelSpace_distOn _
  let _ : IsMarkovKernel (wallKernel p) := (hb p).2.1.1
  obtain ⟨φ, hφ, hae⟩ := hf.1 p
  let g : WallSample → PlaneField := fun x => φ (x, selectedWall x.2 (matchIx (walls p) n x))
  have hg : Measurable g := by
    refine IGBlueprint.Lib.N42_1Fin.measurable_cases
      (F := fun m x => φ (x, selectedWall x.2 m)) (measurable_matchIx (hh p).1.1 n) fun m => ?_
    exact hφ.comp (measurable_id.prodMk ((P208.measurable_selectedWall m).comp measurable_snd))
  let D : Set AuxiliaryField := {J | walls p J n ≠ none}
  have hD : MeasurableSet D := (Lib.N34_2.measurableSet_option_ne_none Wall).preimage
    ((measurable_pi_apply n).comp (hh p).1.1)
  let f : AuxiliaryField → PlaneField := fun J =>
    if J ∈ D then liftAtWall J (selectedWall (walls p J) n) else 0
  have hfg : ∀ᵐ x ∂auxiliaryLaw.compProd (wallKernel p),
      f x.1 = if x.1 ∈ D then g x else 0 := by
    rw [(hb p).2.1.2]
    filter_upwards [(P208.ae_wallCampbell_iff _ _).1 hae, (hh p).1.2.1, (hb p).1.2.2.1]
      with x h1 h2 h3
    by_cases hx : x.1 ∈ D
    swap
    · simp only [f, hx, if_false]
    simp only [f, hx, if_true]
    obtain ⟨W, hW⟩ := Option.ne_none_iff_exists'.1 hx
    have hsW : selectedWall (walls p x.1) n = W := by simp [selectedWall, hW]
    obtain ⟨V, hV, hVW⟩ := h2.2 W ⟨n, hW⟩
    obtain ⟨m, hm⟩ := hV
    have hex : Matches (walls p) n m x := ⟨by simp [hm], by
      rw [hsW]; simpa [selectedWall, hm] using hVW.1⟩
    have hmm : Matches (walls p) n (matchIx (walls p) n x) x :=
      (Nat.find_spec (matchIx_exists (walls p) n x)).resolve_right fun h => h m hex
    have hgx : g x = φ (x, selectedWall x.2 (matchIx (walls p) n x)) := rfl
    rw [hgx]
    generalize matchIx (walls p) n x = k at hmm ⊢
    obtain ⟨V', hV'⟩ := Option.ne_none_iff_exists'.1 hmm.1
    have hsV : selectedWall x.2 k = V' := by simp [selectedWall, hV']
    have hkm : k = m := h3.1.2.1 k m V' V hV' hm (by
      rw [← hsV, hmm.2, hsW, hVW.1])
    have hVV : V' = V := by
      rw [hkm, hm] at hV'; exact (Option.some.inj hV').symm
    rw [hsW, hsV, hVV, ← P208.sameWall_liftAtWall hVW x.1]
    exact h1 V ⟨m, hm⟩
  obtain ⟨L, hL, hfL⟩ := descend_aemeasurable auxiliaryLaw (wallKernel p) f
    (fun x => if x.1 ∈ D then g x else 0)
    (Measurable.ite (measurable_fst hD) hg measurable_const) hfg
  refine ⟨L, hL, ?_⟩
  filter_upwards [hfL] with J hJ W hW
  rw [← hJ]
  have : J ∈ D := by change walls p J n ≠ none; simp [hW]
  simp only [f, this, if_true, selectedWall, hW, Option.getD_some]

end CriticalFK.P223
