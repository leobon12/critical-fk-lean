import IGBlueprint.Lib.SphereTopology
import CriticalFK.S10DefsWalls
import CriticalFK.P39Jordan
import CriticalFK.P38CollectionAction
import IGBlueprint.Lib.HydroBdry

/-! P209: the two sides of a simple loop on the sphere, and rigidity: a simple loop
whose trace lies in the trace of another one is equal to it. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open IGBlueprint hiding Wall
namespace CriticalFK.P209
open S10 InteractingSLE.WangWu

/-- The complement of `T` is two open connected sets, and each has all of `T` in its closure. -/
structure TwoSides (T A B : Set Sph) : Prop where
  openA : IsOpen A
  openB : IsOpen B
  connA : IsConnected A
  connB : IsConnected B
  disj : Disjoint A B
  union : A ∪ B = Tᶜ
  clA : T ⊆ closure A
  clB : T ⊆ closure B

namespace TwoSides
variable {T A B : Set Sph}

theorem symm (h : TwoSides T A B) : TwoSides T B A :=
  ⟨h.openB, h.openA, h.connB, h.connA, h.disj.symm, union_comm A B ▸ h.union, h.clB, h.clA⟩

theorem disjA (h : TwoSides T A B) : Disjoint A T :=
  disjoint_left.2 fun _ hx hT => (h.union ▸ Or.inl hx : _ ∈ Tᶜ) hT

theorem closureA (h : TwoSides T A B) : closure A = A ∪ T := by
  refine Subset.antisymm (fun x hx => ?_) (union_subset subset_closure h.clA)
  by_contra hn
  rw [mem_union, not_or] at hn
  have hB : x ∈ B := (h.union ▸ hn.2 : x ∈ A ∪ B).resolve_left hn.1
  exact (h.disj.symm.closure_right h.openB).le_bot ⟨hB, hx⟩

theorem frontierA (h : TwoSides T A B) : frontier A = T := by
  rw [h.openA.frontier_eq, h.closureA, union_diff_left]
  exact diff_subset.antisymm fun x hx => ⟨hx, fun hA => h.disjA.le_bot ⟨hA, hx⟩⟩

theorem compA (h : TwoSides T A B) {x : Sph} (hx : x ∈ A) : connectedComponentIn Tᶜ x = A := by
  have hxT : x ∈ Tᶜ := h.union ▸ Or.inl hx
  refine Subset.antisymm ?_ (h.connA.isPreconnected.subset_connectedComponentIn hx
    (h.union ▸ subset_union_left))
  have hc := isPreconnected_connectedComponentIn (F := Tᶜ) (x := x)
  have hsub : connectedComponentIn Tᶜ x ⊆ A ∪ B := h.union ▸ connectedComponentIn_subset _ _
  exact hc.subset_left_of_subset_union h.openA h.openB h.disj hsub
    ⟨x, mem_connectedComponentIn hxT, hx⟩

theorem image (h : TwoSides T A B) (f : Sph ≃ₜ Sph) : TwoSides (f '' T) (f '' A) (f '' B) where
  openA := f.isOpenMap _ h.openA
  openB := f.isOpenMap _ h.openB
  connA := h.connA.image _ f.continuous.continuousOn
  connB := h.connB.image _ f.continuous.continuousOn
  disj := (disjoint_image_iff f.injective).2 h.disj
  union := by rw [← image_union, h.union, image_compl_eq f.bijective]
  clA := by rw [← f.image_closure]; exact image_mono h.clA
  clB := by rw [← f.image_closure]; exact image_mono h.clB

/-- A preconnected set off `T` lies on one side. -/
theorem side_of (h : TwoSides T A B) {S : Set Sph} (hS : IsPreconnected S) (hd : Disjoint S T) :
    S ⊆ A ∨ S ⊆ B :=
  hS.subset_or_subset h.openA h.openB h.disj
    (h.union ▸ fun _ hx hT => hd.le_bot ⟨hx, hT⟩)

end TwoSides

theorem twoSides_plane {Γ : Set ℂ} (h : LQGMetric.JordanMap.IsJordanCurve Γ) :
    TwoSides (pt '' Γ) (pt '' jordanIn Γ) (insert pole (pt '' jordanOut Γ)) := by
  obtain ⟨o1, c1, b1, n1, o2, c2, b2, f1, f2⟩ := JordanSides h
  have hinj : Function.Injective pt := OnePoint.coe_injective
  have hcont : Continuous pt := OnePoint.continuous_coe
  have hcpt : IsCompact (closure (jordanIn Γ)) := b1.isCompact_closure
  have hB : insert pole (pt '' jordanOut Γ) = (pt '' closure (jordanIn Γ))ᶜ := by
    ext x
    cases x using OnePoint.rec with
    | infty => simp [pole, pt]
    | coe z =>
      have e : z ∈ jordanOut Γ ↔ z ∉ closure (jordanIn Γ) := by
        rw [closure_jordanIn h]
        have hc : z ∉ Γ ↔ z ∈ jordanIn Γ ∪ jordanOut Γ := by
          rw [← compl_eq_jordanIn_union_jordanOut]; rfl
        have hd : z ∈ jordanIn Γ → z ∉ jordanOut Γ := fun hz =>
          disjoint_left.1 (disjoint_jordanIn_jordanOut Γ) hz
        have ho : z ∈ jordanOut Γ → z ∉ Γ := fun hz => hz.1
        simp only [mem_union] at hc ⊢
        tauto
      have hp : (OnePoint.some z : Sph) ≠ pole := OnePoint.coe_ne_infty z
      simp only [mem_insert_iff, hp, false_or, mem_compl_iff]
      rw [show (OnePoint.some z : Sph) = pt z from rfl, hinj.mem_set_image, hinj.mem_set_image, e]
  have hcl : pt '' Γ ⊆ closure (pt '' jordanOut Γ) :=
    (image_mono fun p hp => mem_closure_jordanOut h hp).trans
      (image_closure_subset_closure_image hcont)
  have hpole : pole ∈ closure (pt '' jordanOut Γ) := by
    by_contra hn
    have ho : IsOpen (closure (pt '' jordanOut Γ))ᶜ := isClosed_closure.isOpen_compl
    obtain ⟨hcl', hcp⟩ := (OnePoint.isOpen_iff_of_mem (X := ℂ) hn).1 ho
    refine b2 (hcp.isBounded.subset fun z hz => ?_)
    show ¬ (OnePoint.some z : Sph) ∈ (closure (pt '' jordanOut Γ))ᶜ
    exact not_not.2 (subset_closure (mem_image_of_mem pt hz))
  refine ⟨OnePoint.isOpenEmbedding_coe.isOpenMap _ o1, ?_, ⟨n1.image _, c1.image _ hcont.continuousOn⟩,
    ⟨⟨pole, mem_insert _ _⟩, ?_⟩, ?_, ?_, ?_, ?_⟩
  · rw [hB]; exact (hcpt.image hcont).isClosed.isOpen_compl
  · exact (c2.image _ hcont.continuousOn).subset_closure (subset_insert _ _)
      (insert_subset hpole subset_closure)
  · rw [hB]
    exact disjoint_compl_right.mono_left (image_mono subset_closure)
  · rw [hB, closure_jordanIn h, image_union]
    ext x
    have hd : x ∈ pt '' jordanIn Γ → x ∉ pt '' Γ := by
      rintro ⟨z, hz, rfl⟩ h'
      exact hz.1 (hinj.mem_set_image.1 h')
    simp only [mem_union, mem_compl_iff]
    tauto
  · exact (image_mono fun p hp => mem_closure_jordanIn h hp).trans
      (image_closure_subset_closure_image hcont)
  · exact hcl.trans (closure_mono (subset_insert _ _))

theorem exists_twoSides {a : ST3.Loop} (ha : a.IsSimple) {x : Sph} (hx : x ∉ a.trace) :
    ∃ A B, TwoSides a.trace A B := by
  have hf : ∃ f : Sph ≃ₜ Sph, f x = pole := by
    cases x using OnePoint.rec with
    | infty => exact ⟨Homeomorph.refl _, rfl⟩
    | coe z => exact ⟨IGBlueprint.Lib.SphereTopology.toPole z, IGBlueprint.Lib.SphereTopology.toPole_self z⟩
  obtain ⟨f, hf⟩ := hf
  have hb : (a.map f).IsSimple := P38.loop_map_simple f ha
  have hbt : (a.map f).trace = f '' a.trace := P38.loop_map_trace f a
  have hp : OnePoint.infty ∉ (a.map f).trace := by
    rw [hbt]
    rintro ⟨y, hy, hyx⟩
    exact hx (f.injective (hyx.trans hf.symm) ▸ hy)
  have h1 := twoSides_plane (P39.planeTrace_jordan hb hp)
  have e : pt '' P39.planeTrace (a.map f) = (a.map f).trace := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩; exact hz
    · intro hy
      cases y using OnePoint.rec with
      | infty => exact (hp hy).elim
      | coe z => exact ⟨z, hy, rfl⟩
  have h2 := h1.image f.symm
  rw [e, hbt, ← image_comp] at h2
  exact ⟨_, _, by simpa using h2⟩

/-- Rigidity of simple loops. -/
theorem trace_eq_of_subset {a b : ST3.Loop} (ha : a.IsSimple) (hb : b.IsSimple) {x : Sph}
    (hx : x ∉ b.trace) (h : a.trace ⊆ b.trace) : a.trace = b.trace := by
  obtain ⟨A, B, hA⟩ := exists_twoSides ha (fun h' => hx (h h'))
  obtain ⟨A', B', hB⟩ := exists_twoSides hb hx
  have hd : ∀ {S : Set Sph}, S ⊆ b.traceᶜ → Disjoint S a.trace := fun hS =>
    disjoint_left.2 fun y hy hy' => hS hy (h hy')
  have hdA := hA.side_of hB.connA.isPreconnected (hd (hB.union ▸ subset_union_left))
  have hdB := hA.side_of hB.connB.isPreconnected (hd (hB.union ▸ subset_union_right))
  refine h.antisymm fun y hy => ?_
  by_contra hn
  -- the point `y` is adherent to both sides of `b`; it lies on one side of `a`
  have key : ∀ {P Q : Set Sph}, TwoSides a.trace P Q → y ∈ P → A' ⊆ P ∧ B' ⊆ P := by
    intro P Q hP hyP
    have hh : ∀ {S : Set Sph}, y ∈ closure S → S ⊆ P ∨ S ⊆ Q → S ⊆ P := fun hyS hor =>
      hor.resolve_right fun hq =>
        (hP.disj.closure_right hP.openA).le_bot ⟨hyP, closure_mono hq hyS⟩
    have h1 := hP.side_of hB.connA.isPreconnected (hd (hB.union ▸ subset_union_left))
    have h2 := hP.side_of hB.connB.isPreconnected (hd (hB.union ▸ subset_union_right))
    exact ⟨hh (hB.clA hy) h1, hh (hB.clB hy) h2⟩
  have fin : ∀ {P Q : Set Sph}, TwoSides a.trace P Q → y ∈ P → False := by
    intro P Q hP hyP
    obtain ⟨h1, h2⟩ := key hP hyP
    obtain ⟨q, hq⟩ := hP.connB.nonempty
    have hqb : q ∈ closure A' := by
      by_cases hqT : q ∈ b.trace
      · exact hB.clA hqT
      · rcases (hB.union ▸ hqT : q ∈ A' ∪ B') with h' | h'
        · exact subset_closure h'
        · exact (hP.disj.le_bot ⟨h2 h', hq⟩).elim
    exact (hP.disj.symm.closure_right hP.openB).le_bot ⟨hq, closure_mono h1 hqb⟩
  rcases (hA.union ▸ hn : y ∈ A ∪ B) with h' | h'
  · exact fin hA h'
  · exact fin hA.symm h'

theorem loop_eq_of_trace_eq {a b : ST3.Loop} (ha : a.IsSimple) (hb : b.IsSimple)
    (h : a.trace = b.trace) : a = b := by
  obtain ⟨η, rfl, hη⟩ := ha
  obtain ⟨ζ, rfl, hζ⟩ := hb
  rw [ST3.trace_loopOf, ST3.trace_loopOf] at h
  let eη := (η.continuous.isClosedEmbedding hη).isEmbedding.toHomeomorph
  let eζ := (ζ.continuous.isClosedEmbedding hζ).isEmbedding.toHomeomorph
  let k : ST3.LoopCircle ≃ₜ ST3.LoopCircle := eη.trans ((Homeomorph.setCongr h).trans eζ.symm)
  have hk : ∀ t, ζ (k t) = η t := fun t => by
    have h1 : eζ (k t) = (Homeomorph.setCongr h) (eη t) := by simp [k]
    exact congrArg Subtype.val h1
  refine Quot.sound ?_
  refine le_antisymm (csInf_le ⟨0, ?_⟩ ⟨k, ?_⟩) (Real.sInf_nonneg ?_)
  · rintro _ ⟨e, rfl⟩; exact dist_nonneg
  · have : ζ.comp ⟨k, k.continuous⟩ = η := ContinuousMap.ext hk
    show dist η (ζ.comp ⟨k, k.continuous⟩) = 0
    rw [this, dist_self]
  · rintro _ ⟨e, rfl⟩; exact dist_nonneg

end CriticalFK.P209
