import CriticalFK.P209Index
import CriticalFK.P209Keep
import CriticalFK.P209Loops
import CriticalFK.P170Span
import CriticalFK.P208Geometry

/-! P209: names of walls which are read in an open set: a wall is the only one inside the set whose loop
lies in a given basic set of loops. And one conull set of fields on which agreement of two fields
in one of countably many open sets gives the same walls there. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open IGBlueprint hiding Wall
open scoped ENNReal Classical

namespace CriticalFK.P209
open S10

theorem exists_basis : ∃ f : ℕ → Set ST3.Loop, (∀ a, IsOpen (f a)) ∧
    ∀ L : ST3.Loop, ∀ O : Set ST3.Loop, IsOpen O → L ∈ O → ∃ a, L ∈ f a ∧ f a ⊆ O := by
  let := P12.loop_secondCountable
  have hb := TopologicalSpace.isBasis_countableBasis ST3.Loop
  have hne : (TopologicalSpace.countableBasis ST3.Loop).Nonempty := by
    obtain ⟨o, ho, -⟩ := hb.exists_subset_of_mem_open (mem_univ (ST3.loopOf (ContinuousMap.const _ (pt 0)) : ST3.Loop)) isOpen_univ
    exact ⟨o, ho⟩
  obtain ⟨f, hf⟩ := (TopologicalSpace.countable_countableBasis ST3.Loop).exists_eq_range hne
  refine ⟨f, fun a => TopologicalSpace.isOpen_of_mem_countableBasis (hf ▸ mem_range_self a), fun L O hO hL => ?_⟩
  obtain ⟨o, ho, h1, h2⟩ := hb.exists_subset_of_mem_open hL hO
  rw [hf] at ho
  obtain ⟨a, rfl⟩ := ho
  exact ⟨a, h1, h2⟩

/-- Basic sets of loops. -/
def bl : ℕ → Set ST3.Loop := exists_basis.choose
theorem bl_open (a : ℕ) : IsOpen (bl a) := exists_basis.choose_spec.1 a
theorem bl_basis {L : ST3.Loop} {O : Set ST3.Loop} (hO : IsOpen O) (hL : L ∈ O) : ∃ a, L ∈ bl a ∧ bl a ⊆ O :=
  exists_basis.choose_spec.2 L O hO hL

/-- The loops of a valid system are isolated. -/
theorem exists_isolated {p : Bool} {S : WallSystem} (hS : ValidSystem p S) {n : ℕ} {W : Wall} (hn : S n = some W)
    {O : Set ST3.Loop} (hO : IsOpen O) (hWO : W.loop ∈ O) :
    ∃ a, W.loop ∈ bl a ∧ bl a ⊆ O ∧ ∀ n' V, S n' = some V → V.loop ∈ bl a → n' = n := by
  have hd : 0 < W.loop.diameter := by
    obtain ⟨a, ha, b, hb, hab⟩ := simple_trace_nontrivial (hS.1 W ⟨n, hn⟩).1.1
    exact (dist_pos.2 hab).trans_le
      (Metric.dist_le_diam_of_mem (isCompact_univ.isBounded.subset (subset_univ _)) ha hb)
  set d := W.loop.diameter
  have hF := hS.2.2.1 (d / 2) (half_pos hd)
  let C : Set ST3.Loop := (fun m => (selectedWall S m).loop) ''
    ({m | ∃ V, S m = some V ∧ d / 2 ≤ V.loop.diameter} \ {n})
  have hC : IsClosed C := ((hF.subset sdiff_subset).image _).isClosed
  have hWC : W.loop ∉ C := by
    rintro ⟨m, ⟨⟨V, hV, -⟩, hmn⟩, he⟩
    have : (selectedWall S m).loop = V.loop := by simp [selectedWall, hV]
    exact hmn (hS.2.1 m n V W hV hn (this ▸ he))
  obtain ⟨a, h1, h2⟩ := bl_basis (L := W.loop) (O := (O ∩ Cᶜ) ∩ Metric.ball W.loop (d / 4))
    ((hO.inter hC.isOpen_compl).inter Metric.isOpen_ball) ⟨⟨hWO, hWC⟩, Metric.mem_ball_self (by linarith)⟩
  refine ⟨a, h1, fun x hx => (h2 hx).1.1, fun m V hV hVa => ?_⟩
  by_contra hmn
  have h3 := h2 hVa
  refine h3.1.2 ⟨m, ⟨⟨V, hV, ?_⟩, hmn⟩, by simp [selectedWall, hV]⟩
  have h4 := ST3.diameter_lipschitz V.loop W.loop
  have h5 : ST3.dLoop V.loop W.loop < d / 4 := h3.2
  have h6 := abs_le.1 h4
  linarith [h6.1]

/-- The loops inside an open set. -/
theorem measurableSet_inside (U : Window) : MeasurableSet {W : Wall | W.loop.trace ⊆ onSphere U} := by
  have h := P170.measurableSet_meets (isOpen_onSphere U).isClosed_compl.isCompact
  have e : {W : Wall | W.loop.trace ⊆ onSphere U} =
      (fun W : Wall => W.loop) ⁻¹' {η : ST3.Loop | (η.trace ∩ (onSphere U)ᶜ).Nonempty}ᶜ := by
    ext W
    show _ ↔ ¬ (W.loop.trace ∩ (onSphere U)ᶜ).Nonempty
    rw [not_nonempty_iff_eq_empty, ← disjoint_iff_inter_eq_empty, disjoint_compl_right_iff_subset]
    exact Iff.rfl
  rw [e]
  exact measurable_loop h.compl

/-- The wall `n` is the only one inside `U` with loop in the basic set `a`. -/
def Nm (p : Bool) (U : Window) (a : ℕ) (x : AuxiliaryField × ℕ) : Prop :=
  x ∈ On p ∧ (wl p x).loop.trace ⊆ onSphere U ∧ (wl p x).loop ∈ bl a ∧
    ∀ m, (x.1, m) ∈ On p → (wl p (x.1, m)).loop.trace ⊆ onSphere U → (wl p (x.1, m)).loop ∈ bl a → m = x.2

/-- The first such basic set. -/
def Nf (p : Bool) (U : Window) (a : ℕ) (x : AuxiliaryField × ℕ) : Prop := Nm p U a x ∧ ∀ b < a, ¬ Nm p U b x

theorem measurableSet_nf (hh : U6_1h) (p : Bool) (U : Window) (a : ℕ) :
    MeasurableSet {x | Nf p U a x} := by
  have hon := measurableSet_on hh p
  have hw := measurable_wl hh p
  have h0 : ∀ a, MeasurableSet {x : AuxiliaryField × ℕ | x ∈ On p ∧ (wl p x).loop.trace ⊆ onSphere U ∧
      (wl p x).loop ∈ bl a} := fun a =>
    hon.inter ((hw (measurableSet_inside U)).inter (hw (measurable_loop (bl_open a).measurableSet)))
  have h1 : ∀ a, MeasurableSet {x | Nm p U a x} := by
    intro a
    have e : {x | Nm p U a x} = {x : AuxiliaryField × ℕ | x ∈ On p ∧ (wl p x).loop.trace ⊆ onSphere U ∧
        (wl p x).loop ∈ bl a} ∩ ⋂ m : ℕ, ({x : AuxiliaryField × ℕ | x.2 = m} ∪
          ((fun x : AuxiliaryField × ℕ => (x.1, m)) ⁻¹' {x : AuxiliaryField × ℕ | x ∈ On p ∧
            (wl p x).loop.trace ⊆ onSphere U ∧ (wl p x).loop ∈ bl a})ᶜ) := by
      ext x
      simp only [Nm, mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_union, mem_compl_iff, mem_preimage]
      constructor
      · rintro ⟨a1, a2, a3, a4⟩
        exact ⟨⟨a1, a2, a3⟩, fun m => or_iff_not_imp_right.2 fun h => (a4 m (not_not.1 h).1
          (not_not.1 h).2.1 (not_not.1 h).2.2).symm⟩
      · rintro ⟨⟨a1, a2, a3⟩, a4⟩
        exact ⟨a1, a2, a3, fun m b1 b2 b3 => ((a4 m).resolve_right fun h => h ⟨b1, b2, b3⟩).symm⟩
    rw [e]
    refine (h0 a).inter (MeasurableSet.iInter fun m => MeasurableSet.union
      (measurable_snd (measurableSet_singleton m)) (MeasurableSet.compl ?_))
    exact (measurable_fst.prodMk measurable_const) (h0 a)
  have e : {x | Nf p U a x} = {x | Nm p U a x} ∩ ⋂ b ∈ Finset.range a, {x | Nm p U b x}ᶜ := by
    ext x
    simp only [Nf, mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_compl_iff, Finset.mem_range]
  rw [e]
  exact (h1 a).inter (MeasurableSet.biInter (Finset.range a).countable_toSet fun b _ => (h1 b).compl)

theorem exists_nf {p : Bool} {J : AuxiliaryField} (hJ : ValidSystem p (walls p J)) {n : ℕ} (hn : (J, n) ∈ On p)
    {U : Window} (hU : (wl p (J, n)).loop.trace ⊆ onSphere U) : ∃ a, Nf p U a (J, n) := by
  have h : ∃ a, Nm p U a (J, n) := by
    obtain ⟨a, h1, -, h2⟩ := exists_isolated hJ (on_occurs hn) isOpen_univ (mem_univ _)
    exact ⟨a, hn, hU, h1, fun m hm _ hm' => h2 m _ (on_occurs hm) hm'⟩
  exact ⟨Nat.find h, Nat.find_spec h, fun b hb => Nat.find_min h hb⟩

/-- Names are read inside `U`. -/
theorem nm_keep {p : Bool} {U : Window} {J J' : AuxiliaryField} (hJ : ValidSystem p (walls p J))
    (h : SameIn (onSphere U) (walls p J) (walls p J')) {n n' : ℕ} (hn' : (J', n') ∈ On p)
    (hs : SameWall (wl p (J, n)) (wl p (J', n'))) {a : ℕ} (hN : Nm p U a (J', n')) (hn : (J, n) ∈ On p) :
    Nm p U a (J, n) := by
  obtain ⟨-, h1, h2, h3⟩ := hN
  refine ⟨hn, by rw [hs.1]; exact h1, by rw [hs.1]; exact h2, fun m hm a1 a2 => ?_⟩
  obtain ⟨V, hV, hWV⟩ := h.1 _ ⟨m, on_occurs hm⟩ a1
  obtain ⟨m', hm', rfl⟩ := occurs_iff.1 hV
  have h4 := h3 m' hm' (by rw [← hWV.1]; exact a1) (by rw [← hWV.1]; exact a2)
  have h4 : m' = n' := h4
  subst h4
  exact hJ.2.1 m n _ _ (on_occurs hm) (on_occurs hn) (hWV.1.trans hs.1.symm)

theorem nf_keep {p : Bool} {U : Window} {J J' : AuxiliaryField} (hJ : ValidSystem p (walls p J))
    (hJ' : ValidSystem p (walls p J'))
    (h : SameIn (onSphere U) (walls p J) (walls p J')) {n n' : ℕ} (hn' : (J', n') ∈ On p)
    (hs : SameWall (wl p (J, n)) (wl p (J', n'))) {a : ℕ} (hN : Nf p U a (J, n)) : Nf p U a (J', n') :=
  ⟨nm_keep hJ' h.symm' hN.1.1 (P208.sameWall_symm hs) hN.1 hn',
    fun b hb hb' => hN.2 b hb (nm_keep hJ h hn' hs hb' hN.1.1)⟩

end CriticalFK.P209
