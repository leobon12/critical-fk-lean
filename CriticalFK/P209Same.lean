import CriticalFK.P209Names

/-! P209: one conull set of fields for the locality of both wall systems in countably many windows. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open IGBlueprint hiding Wall
open scoped ENNReal Classical

namespace CriticalFK.P209
open S10 P202

/-- A wall inside `U` with loop in the basic set `a`, level `l` and the rational point `r` on its left. -/
def Seen (p : Bool) (U : Window) (a : ℕ) (l : ℤ) (r : ℕ) (J : AuxiliaryField) : Prop :=
  ∃ W, Occurs (walls p J) W ∧ W.loop.trace ⊆ onSphere U ∧ W.loop ∈ bl a ∧ W.level = l ∧ rp r ∈ W.left

theorem measurableSet_seen (hh : U6_1h) (p : Bool) (U : Window) (a : ℕ) (l : ℤ) (r : ℕ) :
    MeasurableSet {J | Seen p U a l r J} := by
  have hw : MeasurableSet {W : Wall | W.loop.trace ⊆ onSphere U ∧ W.loop ∈ bl a ∧ W.level = l ∧ rp r ∈ W.left} :=
    (measurableSet_inside U).inter ((measurable_loop (bl_open a).measurableSet).inter
      ((measurable_level (measurableSet_singleton l)).inter (measurableSet_left _)))
  have e : {J | Seen p U a l r J} = ⋃ n : ℕ, (fun J : AuxiliaryField => (J, n)) ⁻¹' (On p ∩ wl p ⁻¹'
      {W : Wall | W.loop.trace ⊆ onSphere U ∧ W.loop ∈ bl a ∧ W.level = l ∧ rp r ∈ W.left}) := by
    ext J
    simp only [Seen, mem_ofPred_eq, mem_iUnion, mem_preimage, mem_inter_iff]
    constructor
    · rintro ⟨W, hW, h⟩
      obtain ⟨n, hn, rfl⟩ := occurs_iff.1 hW
      exact ⟨n, hn, h⟩
    · rintro ⟨n, hn, h⟩
      exact ⟨_, ⟨n, on_occurs hn⟩, h⟩
  rw [e]
  exact MeasurableSet.iUnion fun n => (emb n).measurable
    ((measurableSet_on hh p).inter (measurable_wl hh p hw))

/-- Two valid systems in which the same things are seen have the same walls. -/
theorem same_of_seen {p : Bool} {U : Window} {J J' : AuxiliaryField} (hJ : ValidSystem p (walls p J))
    (hJ' : ValidSystem p (walls p J')) (h : ∀ a l r, Seen p U a l r J → Seen p U a l r J') {W : Wall}
    (hW : Occurs (walls p J) W) (hU : W.loop.trace ⊆ onSphere U) :
    ∃ V, Occurs (walls p J') V ∧ SameWall W V := by
  have hWv := valid_of hJ hW
  obtain ⟨r₀, hr₀⟩ := exists_rp (side_open hWv .left) (sides hWv .left).connA.nonempty
  have hr₀ : rp r₀ ∈ W.left := hr₀
  -- the loop of `W` is a loop of the second system
  obtain ⟨V, hV, hVW⟩ : ∃ V, Occurs (walls p J') V ∧ V.loop = W.loop := by
    by_contra hn
    push Not at hn
    have hd : 0 < W.loop.diameter := by
      obtain ⟨a, ha, b, hb, hab⟩ := simple_trace_nontrivial hWv.1
      exact (dist_pos.2 hab).trans_le
        (Metric.dist_le_diam_of_mem (isCompact_univ.isBounded.subset (subset_univ _)) ha hb)
    have hF := hJ'.2.2.1 (W.loop.diameter / 2) (half_pos hd)
    let C : Set ST3.Loop := (fun m => (wl p (J', m)).loop) ''
      {m | ∃ V, walls p J' m = some V ∧ W.loop.diameter / 2 ≤ V.loop.diameter}
    have hC : IsClosed C := (hF.image _).isClosed
    have hWC : W.loop ∉ C := by
      rintro ⟨m, ⟨V, hV, -⟩, he⟩
      have : wl p (J', m) = V := by simp [wl, selectedWall, hV]
      exact hn V ⟨m, hV⟩ (this ▸ he)
    obtain ⟨a, h1, h2⟩ := bl_basis (hC.isOpen_compl.inter (Metric.isOpen_ball (x := W.loop)
      (ε := W.loop.diameter / 4))) ⟨hWC, Metric.mem_ball_self (by linarith)⟩
    obtain ⟨V, hV, -, h3, -⟩ := h a W.level r₀ ⟨W, hW, hU, h1, rfl, hr₀⟩
    have h4 := h2 h3
    obtain ⟨m, hm, rfl⟩ := occurs_iff.1 hV
    refine h4.1 ⟨m, ⟨_, on_occurs hm, ?_⟩, rfl⟩
    have h5 := abs_le.1 (ST3.diameter_lipschitz (wl p (J', m)).loop W.loop)
    have h6 : ST3.dLoop (wl p (J', m)).loop W.loop < W.loop.diameter / 4 := h4.2
    linarith [h5.1]
  obtain ⟨n, hn⟩ := id hV
  obtain ⟨a, h1, -, h2⟩ := exists_isolated hJ' hn isOpen_univ (mem_univ _)
  have key : ∀ r, rp r ∈ W.left → V.level = W.level ∧ rp r ∈ V.left := fun r hr => by
    obtain ⟨X, ⟨m, hm⟩, -, h3, h4, h5⟩ := h a W.level r ⟨W, hW, hU, by rw [← hVW]; exact h1, rfl, hr⟩
    have h6 := h2 m X hm h3
    rw [h6, hn] at hm
    cases hm
    exact ⟨h4, h5⟩
  refine ⟨V, hV, hVW.symm, ?_, (key r₀ hr₀).1.symm⟩
  have a1 := (wall_sides hWv).compA hr₀
  have a2 := (wall_sides (valid_of hJ' hV)).compA (key r₀ hr₀).2
  rw [hVW] at a2
  exact a1.symm.trans a2

theorem exists_same_set (hd : D6_1a) (hh : U6_1h) (hl : P6_1_local) {ι : Type} [Countable ι] (U : ι → Window) :
    ∃ G : Set AuxiliaryField, (∀ᵐ J ∂auxiliaryLaw, J ∈ G) ∧ (∀ J ∈ G, ∀ p, ValidSystem p (walls p J)) ∧
      ∀ i, ∀ J ∈ G, ∀ J' ∈ G, localField (U i) J = localField (U i) J' →
        ∀ p, SameIn (onSphere (U i)) (walls p J) (walls p J') := by
  let G₀ : Set AuxiliaryField := {J | ∀ p, ValidSystem p (walls p J)}
  have hG₀ : ∀ᵐ J ∂auxiliaryLaw, J ∈ G₀ := ae_all_iff.2 fun p => (hh p).1.2.2
  have hsub : ∀ {p i J J' a l r}, SameIn (onSphere (U i)) (walls p J) (walls p J') →
      Seen p (U i) a l r J → Seen p (U i) a l r J' := by
    rintro p i J J' a l r h ⟨W, hW, h1, h2, h3, h4⟩
    obtain ⟨V, hV, hs⟩ := h.1 W hW h1
    exact ⟨V, hV, hs.1 ▸ h1, hs.1 ▸ h2, hs.2.2 ▸ h3, hs.2.1 ▸ h4⟩
  have hE : ∀ k : ι × Bool × ℕ × ℤ × ℕ, ∃ E' : Set (LocalAuxiliaryField (U k.1)), MeasurableSet E' ∧
      {J | Seen k.2.1 (U k.1) k.2.2.1 k.2.2.2.1 k.2.2.2.2 J} =ᵐ[auxiliaryLaw] localField (U k.1) ⁻¹' E' := by
    rintro ⟨i, p, a, l, r⟩
    exact observable_of_walls hd hl loopsFromPortions (U i) hG₀ (fun J hJ => hJ)
      (measurableSet_seen hh p (U i) a l r).nullMeasurableSet
      fun J _ J' _ h => ⟨hsub (h p), hsub (h p).symm'⟩
  choose E' _ hE' using hE
  refine ⟨G₀ ∩ {J | ∀ k : ι × Bool × ℕ × ℤ × ℕ, Seen k.2.1 (U k.1) k.2.2.1 k.2.2.2.1 k.2.2.2.2 J ↔
    J ∈ localField (U k.1) ⁻¹' E' k}, ?_, fun J hJ => hJ.1, ?_⟩
  · filter_upwards [hG₀, ae_all_iff.2 fun k => (hE' k).mem_iff] with J h1 h2 using ⟨h1, h2⟩
  · intro i J hJ J' hJ' he p
    have key : ∀ {J J'}, J ∈ G₀ ∩ {J | ∀ k : ι × Bool × ℕ × ℤ × ℕ,
        Seen k.2.1 (U k.1) k.2.2.1 k.2.2.2.1 k.2.2.2.2 J ↔ J ∈ localField (U k.1) ⁻¹' E' k} →
        J' ∈ G₀ ∩ {J | ∀ k : ι × Bool × ℕ × ℤ × ℕ,
        Seen k.2.1 (U k.1) k.2.2.1 k.2.2.2.1 k.2.2.2.2 J ↔ J ∈ localField (U k.1) ⁻¹' E' k} →
        localField (U i) J = localField (U i) J' → ∀ a l r, Seen p (U i) a l r J → Seen p (U i) a l r J' := by
      intro J J' hJ hJ' he a l r h
      refine (hJ'.2 (i, p, a, l, r)).2 ?_
      have h1 := (hJ.2 (i, p, a, l, r)).1 h
      show localField (U i) J' ∈ E' (i, p, a, l, r)
      rw [← he]; exact h1
    refine ⟨fun W hW hU => same_of_seen (hJ.1 p) (hJ'.1 p) (key hJ hJ' he) hW hU, fun W hW hU => ?_⟩
    obtain ⟨V, hV, hs⟩ := same_of_seen (hJ'.1 p) (hJ.1 p) (key hJ' hJ he.symm) hW hU
    exact ⟨V, hV, P208.sameWall_symm hs⟩

end CriticalFK.P209
