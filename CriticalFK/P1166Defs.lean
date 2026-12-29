import CriticalFK.P1166Measurable
import CriticalFK.P1166Transport
import CriticalFK.P206SideKernel

/-! Interfaces of the unsigned rerooting argument. `Disk` statements concern the
canonical disk phases, `Sphere` statements an arbitrary limit law `Q`. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1166
open S10 P203 P1084

/-- The complement of a loop without the component of `q`. -/
def offRegion (L : ST3.Loop) (q : ST3.Sphere) : Region :=
  L.traceᶜ \ connectedComponentIn L.traceᶜ q

/-- The wall with loop `L` whose right side is `offRegion L q`. -/
def offWall (q : ST3.Sphere) (L : ST3.Loop) : S10.Wall := ⟨L, q, 0⟩

theorem offWall_right (q : ST3.Sphere) (L : ST3.Loop) :
    (offWall q L).side .right = offRegion L q := rfl

theorem measurable_offWall (q : ST3.Sphere) : Measurable (offWall q) :=
  measurable_comap_iff.2 (measurable_id.prodMk
    (measurable_const : Measurable fun _ : ST3.Loop => (q, (0 : ℤ))))

theorem isOpen_offRegion (L : ST3.Loop) (q : ST3.Sphere) : IsOpen (offRegion L q) :=
  P206.isOpen_right (offWall q L)

/-- Character of the zero-boundary field on the side away from `q`. -/
def offChar (χ : PlaneTest) (q : ST3.Sphere) (L : ST3.Loop) : ℂ :=
  charGaussian 0 (greenCov (pt ⁻¹' offRegion L q) χ χ)

theorem measurable_offChar (χ : PlaneTest) (q : ST3.Sphere) : Measurable (offChar χ q) := by
  have h := (P206.measurable_side_character .right χ 0).comp (measurable_offWall q)
  convert h using 1
  funext L
  rw [Function.comp_apply, P206.points_side, offWall_right, mul_zero]
  rfl

/-- The unsigned observable minus its expected value. -/
def offDefect (χ : PlaneTest) (q : ST3.Sphere) (x : ST3.LoopCollection × ST3.Loop) : ℂ :=
  (loopChar χ x.1 x.2 : ℂ) - offChar χ q x.2

theorem measurable_offDefect (χ : PlaneTest) (q : ST3.Sphere) : Measurable (offDefect χ q) :=
  (Complex.measurable_ofReal.comp (measurable_loopChar χ)).sub
    ((measurable_offChar χ q).comp measurable_snd)

/-- The unsigned counting Palm measure. -/
def loopPalm (Q : Measure WallSample) : Measure (ST3.LoopCollection × ST3.Loop) :=
  (wallCampbell Q).map fun x => (unmarked x.1.2, x.2.loop)

theorem measurable_unsign {X : Type*} [MeasurableSpace X] :
    Measurable fun x : (X × WallSystem) × S10.Wall => (unmarked x.1.2, x.2.loop) :=
  (measurable_unmarked.comp measurable_fst.snd).prodMk
    (P206.measurable_wallCode.fst.comp measurable_snd)

/-- Counting Palm measure of the finite disk systems, both phases averaged. -/
def diskCampbell (p : Bool) (R : ℕ) : Measure ((Fld (fieldBall R) × WallSystem) × S10.Wall) :=
  Measure.sum fun n : ℕ => ((mixedDiskSamples p R).restrict {x | (x.2 n).isSome}).map
    fun x => (x, selectedWall x.2 n)

/-- One side of all walls of a window contains the support of the test. -/
def SideSupport (B : Set S10.Wall) (s : Side) (χ : PlaneTest) : Prop :=
  ∀ W ∈ B, tsupport χ ⊆ points (sideWindow W s)

/-- Every compact plane set is enclosed by a loop. -/
def Enclosed (Q : Measure WallSample) : Prop :=
  ∀ᵐ x ∂Q, ∀ n : ℕ, ∃ W s, Occurs x.2 W ∧ pole ∉ W.side s ∧ S43.disk ((n : ℝ) + 1) ⊆ W.side s

/-- `D` only reads the loops inside any disk which contains a loop around the
disk of index `n`, for walls inside the latter disk. -/
def LocalObservable (n : ℕ) (D : ST3.LoopCollection × S10.Wall → ℂ) : Prop :=
  ∀ (m : ℕ) (Γ Δ : ST3.LoopCollection), n ≤ m → Γ.IsSimpleDisjoint → Δ.IsSimpleDisjoint →
    (∀ V : ST3.NonconstantLoop, V.val.trace ⊆ S43.disk ((m : ℝ) + 1) →
      Γ.multiplicity V = Δ.multiplicity V) →
    (∃ V : ST3.NonconstantLoop, Γ.multiplicity V ≠ 0 ∧ V.val.trace ⊆ S43.disk ((m : ℝ) + 1) ∧
      S43.disk ((n : ℝ) + 1) ⊆ offRegion V.val pole) →
    ∀ W : S10.Wall, W.loop.trace ⊆ S43.disk ((n : ℝ) + 1) → D (Γ, W) = D (Δ, W)

/-- Convergence of bounded local observables on every disk window. -/
def DiskPassage (p : Bool) (Q : Measure WallSample) : Prop :=
  ∀ B : Set S10.Wall, DiskWindow p B → ∀ n : ℕ,
    (∀ W ∈ B, W.loop.trace ⊆ S43.disk ((n : ℝ) + 1)) →
    ∀ D : ST3.LoopCollection × S10.Wall → ℂ, Measurable D → (∀ x, ‖D x‖ ≤ 1) →
      LocalObservable n D →
      Tendsto (fun R => ∫ x in Prod.snd ⁻¹' B, D (unmarked x.1.2, x.2) ∂diskCampbell p R) atTop
        (𝓝 (∫ x in Prod.snd ⁻¹' B, D (unmarked x.1.2, x.2) ∂wallCampbell Q))

/-- First rational point on the bounded side: the point stored by the disk reader. -/
def insideIndex (L : ST3.Loop) : ℕ := sInf {i : ℕ | pt (rationalPoint i) ∈ offRegion L pole}

/-- The four signed walls of parity `p` on one loop. -/
def labelled (p e k : Bool) (L : ST3.Loop) : S10.Wall :=
  ⟨L, if e then pole else pt (rationalPoint (insideIndex L)),
    (if p then 0 else 1) + if k then 2 else 0⟩

/-- The sign and the level of a counted loop are uniform given the unsigned loops. -/
def UniformLabels (p : Bool) (Q : Measure WallSample) : Prop :=
  (∀ᵐ x ∂wallCampbell Q, ∃ e k : Bool, x.2 = labelled p e k x.2.loop) ∧
  ∀ e k : Bool, ((wallCampbell Q).restrict {x | x.2 = labelled p e k x.2.loop}).map
    (fun x => (unmarked x.1.2, x.2.loop)) = (1 / 4 : ℝ≥0∞) • loopPalm Q

theorem measurableSet_offRegion (q z : ST3.Sphere) :
    MeasurableSet {L : ST3.Loop | z ∈ offRegion L q} := by
  let := P12.loop_secondCountable
  have h1 : MeasurableSet {L : ST3.Loop | z ∈ L.trace} :=
    (measurable_id.prodMk measurable_const) P170.measurableSet_trace
  have h2 : MeasurableSet {L : ST3.Loop | z ∈ connectedComponentIn L.traceᶜ q} :=
    (measurable_id.prodMk (measurable_const.prodMk measurable_const))
      P205.isOpen_component.measurableSet
  exact h1.compl.inter h2.compl

theorem measurable_insideIndex : Measurable insideIndex := by
  have hS (i : ℕ) := measurableSet_offRegion pole (pt (rationalPoint i))
  refine measurable_to_countable' fun k => ?_
  have he : insideIndex ⁻¹' {k} =
      ({L | pt (rationalPoint k) ∈ offRegion L pole} ∩
        ⋂ j ∈ Finset.range k, {L | pt (rationalPoint j) ∈ offRegion L pole}ᶜ) ∪
      (if k = 0 then ⋂ j, {L | pt (rationalPoint j) ∈ offRegion L pole}ᶜ else ∅) := by
    ext L
    let S := {i : ℕ | pt (rationalPoint i) ∈ offRegion L pole}
    change sInf S = k ↔ _
    have hr : L ∈ (⋂ j ∈ Finset.range k, {L : ST3.Loop | pt (rationalPoint j) ∈ offRegion L pole}ᶜ) ↔
        ∀ j < k, j ∉ S := by simp [S]
    rw [mem_union, mem_inter_iff, hr]
    constructor
    · intro h
      by_cases hne : S.Nonempty
      · refine Or.inl ⟨?_, fun j hj hjS => ?_⟩
        · exact h ▸ Nat.sInf_mem hne
        · exact (h ▸ Nat.sInf_le hjS).not_gt hj
      · have h0 : S = ∅ := not_nonempty_iff_eq_empty.1 hne
        rw [h0, Nat.sInf_empty] at h
        refine Or.inr ?_
        rw [ite_eq_left h.symm]
        exact mem_iInter.2 fun j hj => (h0 ▸ (show j ∈ S from hj) : j ∈ (∅ : Set ℕ))
    · rintro (⟨h1, h2⟩ | h)
      · refine le_antisymm (Nat.sInf_le h1) (not_lt.1 fun hlt => ?_)
        exact h2 _ hlt (Nat.sInf_mem ⟨k, h1⟩)
      · split_ifs at h with hk
        · have h0 : S = ∅ := eq_empty_iff_forall_notMem.2 fun j hj => mem_iInter.1 h j hj
          rw [h0, Nat.sInf_empty, hk]
        · exact h.elim
  rw [he]
  refine ((hS k).inter (Finset.measurableSet_biInter _ fun j _ => (hS j).compl)).union ?_
  split_ifs
  · exact MeasurableSet.iInter fun j => (hS j).compl
  · exact MeasurableSet.empty

theorem measurable_labelled (p e k : Bool) : Measurable (labelled p e k) := by
  refine measurable_comap_iff.2 (measurable_id.prodMk (Measurable.prodMk ?_ measurable_const))
  cases e
  · exact (measurable_of_countable fun i : ℕ => (pt (rationalPoint i) : ST3.Sphere)).comp
      measurable_insideIndex
  · exact measurable_const

end CriticalFK.P1166
