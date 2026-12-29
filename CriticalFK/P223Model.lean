import CriticalFK.P223Pattern
import CriticalFK.P223Depth
import CriticalFK.P223Lift

/-! Canonical callers as measurable functions of the auxiliary field. The real
lift is replaced by a measurable version which agrees with it almost surely. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open IGBlueprint hiding Wall
open scoped ENNReal Classical
namespace CriticalFK.P223
open S10 S11

abbrev LiftFamily := ℕ → AuxiliaryField → PlaneField

/-- The measurable version agrees with the selected lift at every wall of J. -/
def LiftGood (L : LiftFamily) (J : AuxiliaryField) : Prop :=
  ∀ n W, comparisonWalls J n = some W → liftAtWall J W = L n J

theorem exists_liftFamily (hb : U6_1b) (hh : U6_1h) (hf : U6_1f_measurability) :
    ∃ L : LiftFamily, (∀ n, Measurable (L n)) ∧ ∀ᵐ J ∂auxiliaryLaw, LiftGood L J := by
  choose L hL ha using fun n : ℕ => exists_measurable_lift hb hh hf (decide (n % 2 = 0)) (n / 2)
  refine ⟨L, hL, ?_⟩
  filter_upwards [ae_all_iff.2 ha] with J hJ n W hW
  refine hJ n W ?_
  by_cases h : n % 2 = 0 <;> simpa [comparisonWalls, h] using hW

theorem measurable_comparisonWalls (hh : U6_1h) : Measurable comparisonWalls := by
  refine measurable_pi_iff.2 fun n => ?_
  by_cases h : n % 2 = 0
  · have h' : Measurable fun J => walls true J (n / 2) :=
      (measurable_pi_apply (n / 2)).comp (hh true).1.1
    simpa [comparisonWalls, h] using h'
  · have h' : Measurable fun J => walls false J (n / 2) :=
      (measurable_pi_apply (n / 2)).comp (hh false).1.1
    simpa [comparisonWalls, h] using h'

theorem comparison_parity {J : AuxiliaryField} (hJ : ∀ p, ValidSystem p (walls p J)) {n : ℕ}
    {W : Wall} (hW : comparisonWalls J n = some W) (hp : WallParity false W) :
    walls false J (n / 2) = some W ∧ n % 2 = 1 := by
  by_cases h : n % 2 = 0
  · have h' : walls true J (n / 2) = some W := by simpa [comparisonWalls, h] using hW
    have h1 := ((hJ true).1 W ⟨_, h'⟩).2.1
    simp only [WallParity] at h1 hp
    simp at h1 hp
    omega
  · exact ⟨by simpa [comparisonWalls, h] using hW, by omega⟩

section
variable (d : DepthReader) (L : LiftFamily)

def cwall (J : AuxiliaryField) (n : ℕ) : Wall := selectedWall (comparisonWalls J) n

def modelCaller (J : AuxiliaryField) (r n : ℕ) (s : Side) (a : List ℕ) : UnroutedCaller :=
  ⟨rootNode (sideWindow (cwall J n) s) ((cwall J n).datum s / heightGap)
      (restrictField (sideWindow (cwall J n) s) (L n J)), a,
    if a = [] then 0 else if Even a.length then 2 else 1,
    decide (s = .left), (d (comparisonWalls J) r n).toNat + a.length⟩

theorem model_eq {L : LiftFamily} {J : AuxiliaryField} (hJ : LiftGood L J) {n : ℕ} {W : Wall}
    (hW : comparisonWalls J n = some W) (r : ℕ) (s : Side) (a : List ℕ) :
    modelCaller d L J r n s a = callerFrom d J r n s a := by
  have h : selectedWall (comparisonWalls J) n = W := by simp [selectedWall, hW]
  simp only [modelCaller, callerFrom, cwall, h, hJ n W hW]

def CanonAt (J : AuxiliaryField) (r n : ℕ) (s : Side) (a : List ℕ) : Prop :=
  comparisonWalls J n ≠ none ∧ WallParity false (cwall J n) ∧
  (n = r ∨ Disjoint (wallTrace (comparisonWalls J) r) ((cwall J n).side s)) ∧
  (modelCaller d L J r n s a).node.present = true

theorem canonical_iff {L : LiftFamily} {J : AuxiliaryField} (hJ : LiftGood L J) (r : ℕ)
    (C : UnroutedCaller) : CanonicalCaller d J r C ↔
      ∃ n s a, CanonAt d L J r n s a ∧ C = modelCaller d L J r n s a := by
  constructor
  · rintro ⟨n, s, a, W, hW, hp, hr, rfl, hC⟩
    have h : cwall J n = W := by simp [cwall, selectedWall, hW]
    refine ⟨n, s, a, ⟨by simp [hW], h ▸ hp, h ▸ hr, ?_⟩, (model_eq d hJ hW r s a).symm⟩
    rw [model_eq d hJ hW]; exact hC
  · rintro ⟨n, s, a, ⟨hn, hp, hr, hC⟩, rfl⟩
    obtain ⟨W, hW⟩ := Option.ne_none_iff_exists'.1 hn
    have h : cwall J n = W := by simp [cwall, selectedWall, hW]
    refine ⟨n, s, a, W, hW, h ▸ hp, h ▸ hr, model_eq d hJ hW r s a, hC⟩

variable {d L}

theorem measurable_cwall (hh : U6_1h) (n : ℕ) : Measurable fun J => cwall J n :=
  (P208.measurable_selectedWall n).comp (measurable_comparisonWalls hh)

theorem measurable_level : Measurable fun W : Wall => W.level := P206.measurable_wallCode.snd.snd

theorem measurable_datum (s : Side) : Measurable fun W : Wall => W.datum s := by
  have h : Measurable fun k : ℤ => sideHeight (integerHeight k) s := measurable_from_top
  exact h.comp measurable_level

theorem goodNode_model (hs : CallerFamilyMeasurable) (hh : U6_1h) (hL : ∀ n, Measurable (L n))
    (r n : ℕ) (s : Side) (a : List ℕ) :
    GoodNode (L n) (fun J => (modelCaller d L J r n s a).node) := by
  have h1 : Measurable fun J => sideWindow (cwall J n) s :=
    (measurable_sideWindow s).comp (measurable_cwall hh n)
  have h2 : Measurable fun J => (cwall J n).datum s / heightGap :=
    ((measurable_datum s).comp (measurable_cwall hh n)).div_const _
  exact (goodNode_root (h := L n) h1 h2).sweep hs (hL n) a

theorem measurable_model_depth (hd : IsGraphDepth d) (hh : U6_1h) (r n : ℕ) (s : Side)
    (a : List ℕ) : Measurable fun J => (modelCaller d L J r n s a).depth :=
  ((measurable_depth_toNat hd r n).comp (measurable_comparisonWalls hh)).add_const _

theorem measurable_canonAt (hs : CallerFamilyMeasurable) (hh : U6_1h)
    (hL : ∀ n, Measurable (L n)) (r n : ℕ) (s : Side) (a : List ℕ) :
    MeasurableSet {J | CanonAt d L J r n s a} := by
  have h0 (k : ℕ) : MeasurableSet {J | comparisonWalls J k ≠ none} :=
    (Lib.N34_2.measurableSet_option_ne_none Wall).preimage
      ((measurable_pi_apply k).comp (measurable_comparisonWalls hh))
  have h1 : MeasurableSet {J | WallParity false (cwall J n)} := by
    have h : MeasurableSet {k : ℤ | k % 2 = if false then 0 else 1} := MeasurableSet.of_discrete
    exact (measurable_level.comp (measurable_cwall hh n)) h
  have h2 : MeasurableSet {J | Disjoint (wallTrace (comparisonWalls J) r) ((cwall J n).side s)} := by
    have he : {J | Disjoint (wallTrace (comparisonWalls J) r) ((cwall J n).side s)} =
        {J | comparisonWalls J r ≠ none}ᶜ ∪
          {J | ((cwall J r).loop.trace ∩ (cwall J n).side s).Nonempty}ᶜ := by
      ext J
      simp only [mem_ofPred_eq, mem_union, mem_compl_iff, not_not, not_nonempty_iff_eq_empty,
        ← Set.disjoint_iff_inter_eq_empty]
      cases hr : comparisonWalls J r with
      | none => simp [wallTrace, hr]
      | some W => simp [wallTrace, hr, cwall, selectedWall]
    rw [he]
    have hp : Measurable fun J => ((cwall J r).loop, cwall J n) :=
      (measurable_wall_loop.comp (measurable_cwall hh r)).prodMk (measurable_cwall hh n)
    exact (h0 r).compl.union (hp (measurable_loop_meet_side s)).compl
  have h3 : MeasurableSet {J | (modelCaller d L J r n s a).node.present = true} :=
    measurableSet_eq_fun (goodNode_model hs hh hL r n s a).2.2.1 measurable_const
  exact (h0 n).inter (h1.inter (((MeasurableSet.const (n = r)).union h2).inter h3))

theorem measurable_ringSeparates (hh : U6_1h) (r : ℕ) (p q : Sph) :
    MeasurableSet {J | RingSeparates J r p q} := by
  have he : {J | RingSeparates J r p q} = {J | comparisonWalls J r ≠ none} ∩
      ({J | WallParity false (cwall J r)} ∩
        (({J | p ∈ (cwall J r).side .left} ∩ {J | q ∈ (cwall J r).side .right}) ∪
         ({J | q ∈ (cwall J r).side .left} ∩ {J | p ∈ (cwall J r).side .right}))) := by
    ext J
    simp only [RingSeparates, mem_ofPred_eq, mem_inter_iff, mem_union]
    constructor
    · rintro ⟨W, hW, hp, hs⟩
      have h : cwall J r = W := by simp [cwall, selectedWall, hW]
      rw [h]; exact ⟨by simp [hW], hp, hs⟩
    · rintro ⟨hn, hp, hs⟩
      obtain ⟨W, hW⟩ := Option.ne_none_iff_exists'.1 hn
      have h : cwall J r = W := by simp [cwall, selectedWall, hW]
      rw [h] at hp hs
      exact ⟨W, hW, hp, hs⟩
  rw [he]
  have hm (y : Sph) (s : Side) : MeasurableSet {J | y ∈ (cwall J r).side s} :=
    (measurable_cwall hh r) (measurable_mem_side y s)
  have h0 : MeasurableSet {J | comparisonWalls J r ≠ none} :=
    (Lib.N34_2.measurableSet_option_ne_none Wall).preimage
      ((measurable_pi_apply r).comp (measurable_comparisonWalls hh))
  have h1 : MeasurableSet {J | WallParity false (cwall J r)} := by
    have h : MeasurableSet {k : ℤ | k % 2 = if false then 0 else 1} := MeasurableSet.of_discrete
    exact (measurable_level.comp (measurable_cwall hh r)) h
  exact h0.inter (h1.inter (((hm _ _).inter (hm _ _)).union ((hm _ _).inter (hm _ _))))

end
end CriticalFK.P223
