import CriticalFK.P1014Plan
import CriticalFK.P1013Base
import Mathlib.Probability.Kernel.Composition.Lemmas

/-! Counted pairs retain the original sample. In particular none of the
null-set transfers below assumes that boundary-component existence is Borel. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1081
open S10 P801

abbrev PairSample := AuxiliaryField × (WallSystem × WallSystem)
abbrev CountedPair := PairSample × (S10.Wall × S10.Wall)

def occupiedPair (i : ℕ × ℕ) : Set PairSample :=
  {x | (x.2.1 i.1).isSome ∧ (x.2.2 i.2).isSome}

def pairReadout (i : ℕ × ℕ) (x : PairSample) : CountedPair :=
  (x, selectedWall x.2.1 i.1, selectedWall x.2.2 i.2)

def pairCampbell (P : Measure PairSample) : Measure CountedPair :=
  Measure.sum fun i : ℕ × ℕ => (P.restrict (occupiedPair i)).map (pairReadout i)

theorem measurableSet_occupiedPair (i : ℕ × ℕ) : MeasurableSet (occupiedPair i) :=
  ((P203.measurableSet_wallSlot i.1).preimage measurable_snd.fst).inter
    ((P203.measurableSet_wallSlot i.2).preimage measurable_snd.snd)

theorem measurable_pairReadout (i : ℕ × ℕ) : Measurable (pairReadout i) :=
  measurable_id.prodMk
    (((P203.measurable_selectedWall i.1).comp measurable_snd.fst).prodMk
      ((P203.measurable_selectedWall i.2).comp measurable_snd.snd))

theorem ae_pairCampbell_iff {P : Measure PairSample} {A : CountedPair → Prop} :
    (∀ᵐ y ∂pairCampbell P, A y) ↔
      ∀ᵐ x ∂P, ∀ W V, Occurs x.2.1 W → Occurs x.2.2 V → A (x, W, V) := by
  let := P204.wall_measurableEq
  let : MeasurableEq (S10.Wall × S10.Wall) := ⟨by
    have ha := measurableSet_eq_fun
      (measurable_fst.fst : Measurable (fun x :
        (S10.Wall × S10.Wall) × (S10.Wall × S10.Wall) => x.1.1))
      measurable_snd.fst
    have hb := measurableSet_eq_fun
      (measurable_fst.snd : Measurable (fun x :
        (S10.Wall × S10.Wall) × (S10.Wall × S10.Wall) => x.1.2))
      measurable_snd.snd
    convert ha.inter hb using 1
    ext x
    exact Prod.ext_iff⟩
  rw [pairCampbell, Measure.ae_sum_iff]
  have he (i : ℕ × ℕ) :
      (∀ᵐ y ∂(P.restrict (occupiedPair i)).map (pairReadout i), A y) ↔
        ∀ᵐ x ∂P, x ∈ occupiedPair i → A (pairReadout i x) := by
    have hm : Measurable (fun x : PairSample =>
        (selectedWall x.2.1 i.1, selectedWall x.2.2 i.2)) :=
      ((P203.measurable_selectedWall i.1).comp measurable_snd.fst).prodMk
        ((P203.measurable_selectedWall i.2).comp measurable_snd.snd)
    change (∀ᵐ y ∂(P.restrict (occupiedPair i)).map
      (fun x => (x, selectedWall x.2.1 i.1, selectedWall x.2.2 i.2)), A y) ↔ _
    rw [(P204.measurableEmbedding_graph hm).ae_map_iff,
      ae_restrict_iff' (measurableSet_occupiedPair i)]
    rfl
  simp_rw [he]
  rw [← ae_all_iff]
  apply eventually_congr
  apply Eventually.of_forall
  intro x
  constructor
  · intro hx W V hW hV
    obtain ⟨n, hn⟩ := hW
    obtain ⟨m, hm⟩ := hV
    have hh := hx (n, m) (by simp [occupiedPair, hn, hm])
    simpa only [pairReadout, selectedWall, hn, hm, Option.getD_some] using hh
  · intro hx i hi
    exact hx _ _ ⟨i.1, P203.occupied_selectedWall hi.1⟩
      ⟨i.2, P203.occupied_selectedWall hi.2⟩

def pairSwap : PairSample ≃ᵐ PairSample :=
  (MeasurableEquiv.refl AuxiliaryField).prodCongr
    MeasurableEquiv.prodComm

theorem product_swap (K L : Kernel AuxiliaryField WallSystem)
    [IsMarkovKernel K] [IsMarkovKernel L] :
    (auxiliaryLaw.compProd (K.prod L)).map pairSwap =
      auxiliaryLaw.compProd (L.prod K) := by
  rw [← Kernel.map_prod_swap K L, Measure.compProd_map measurable_swap]
  rfl

theorem ae_product_swap {K L : Kernel AuxiliaryField WallSystem}
    [IsMarkovKernel K] [IsMarkovKernel L] {A : PairSample → Prop}
    (h : ∀ᵐ x ∂auxiliaryLaw.compProd (L.prod K), A x) :
    ∀ᵐ x ∂auxiliaryLaw.compProd (K.prod L), A (pairSwap x) := by
  rw [← product_swap K L] at h
  exact pairSwap.measurableEmbedding.ae_map_iff.mp h

def CountedCrosscut (y : CountedPair) : Prop :=
  ∀ s t, 2 * heightGap ≤
    |realSideMean y.1.1.rep y.2.1 s - realSideMean y.1.1.rep y.2.2 t| →
      ¬ ProperBoundaryComponent (y.2.1.side s) (y.2.2.side t)

theorem pairCrosscut_of_counted {P : Measure PairSample}
    (h : ∀ᵐ y ∂pairCampbell P, CountedCrosscut y) :
    ∀ᵐ x ∂P, P1014.PairCrosscut x.1.rep x.2.1 x.2.2 := by
  filter_upwards [ae_pairCampbell_iff.mp h] with x hx W V s t hW hV hg
  exact hx W V hW hV s t hg

/-- A failed counted assertion is already seen in one finite slot window.
The assertion itself need not be measurable. This does not assert finite
mass for a window selected only by the two wall shapes. -/
theorem exists_bad_slot {P : Measure PairSample} [IsFiniteMeasure P]
    {A : CountedPair → Prop} (h : ¬ ∀ᵐ y ∂pairCampbell P, A y) :
    ∃ i : ℕ × ℕ,
      0 < ((P.restrict (occupiedPair i)).map (pairReadout i)) {y | ¬ A y} ∧
      ((P.restrict (occupiedPair i)).map (pairReadout i)) Set.univ < ∞ := by
  have hn : ¬ ∀ i : ℕ × ℕ,
      ∀ᵐ y ∂(P.restrict (occupiedPair i)).map (pairReadout i), A y := by
    simpa only [pairCampbell, Measure.ae_sum_iff] using h
  obtain ⟨i, hi⟩ := not_forall.mp hn
  refine ⟨i, ?_, measure_lt_top _ _⟩
  exact bot_lt_iff_ne_bot.mpr (fun he => hi (ae_iff.mpr he))

end CriticalFK.P1081
