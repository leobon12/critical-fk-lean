import CriticalFK.P1868Use
import CriticalFK.H24Split

/-! P1550: private pools for disjoint patches. `PatchPools` is the text of `P1868.PatchPools` with the exact law of sphere and central loop as hypothesis: the null sets of the law alone do not bound the chances of the small loops.

A patch can have several components and J' is known in one component at a time. So the ends are shown component by component, by ONE family of seeds
for all components of all patches (`EndsAt`). `P1868.Gap8` speaks of one spot at a time and does not say what a pool shows when the ends elsewhere are shown too; therefore
`EndsAt` does not say "finitely many classes" but says what is read: source, targets and root point in a level are functions of names, local length and seeds. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1550
open CriticalFK.I01 CriticalFK.S11
open CriticalFK.P1602 (RootView rootView)
open K13 (Data IsExploration)
open P1868 (Full IsTidy)

/-- **Repaired text of `P1868.PatchPools`.** -/
def PatchPools : Prop := P598.ForSurfaces fun _ _ x _ _ => P1816.MixedPair (I01.inputLaw x) → ∀ q, IsExploration q (I01.inputLaw x) → IsTidy q (I01.inputLaw x) →
  ∀ (n : ℕ) (K : Fin n → Set ℂ) (U : Fin n → Window), IsPatches K U →
    ∃ κ : Kernel Full (Fin n → Seeds),
      K13.IsJointPools x q (Measure.pi fun _ => seedsLaw) κ ∧ ∀ i, K13.Knows x q (U i) (κ.map fun p => p i)

/-- Pools for the central loop in finitely many disjoint patches, independent of each other and of both fields: in each patch the local fields and the pool leave a finite list. -/
def RootsAt {Ω : Type} [MeasurableSpace Ω] (x : RawSurfaceData Ω) {n : ℕ} (U : Fin n → Window) (ρ : Kernel RootView (Fin n → Seeds)) : Prop :=
  IsMarkovKernel ρ ∧
  (((fieldInputLaw .marks x).map rootView) ⊗ₘ ρ).map (fun r => (r.1.1,r.2)) =
    ((fieldInputLaw .marks x).map (inputFields .marks)).prod (Measure.pi fun _ => seedsLaw) ∧
  ∀ i, ∃ (N : S15.LocalPair (U i) × Seeds → ℕ) (f : S15.LocalPair (U i) × Seeds → ℕ → ST3.Loop),
    Measurable N ∧ (∀ j, Measurable fun l => f l j) ∧ ∀ᵐ r ∂((fieldInputLaw .marks x).map rootView) ⊗ₘ ρ,
      r.1.2.trace ⊆ onSphere (U i) →
        ∃ j < N (S16.localFields (U i) r.1.1,r.2 i), r.1.2 = f (S16.localFields (U i) r.1.1,r.2 i) j

/-- Names of caller n at the levels up to K of the window C. -/
def code (N : P1759.Spot → ℕ → P1759.Base → ℕ → ℕ) (C : Window) (K : ℕ) (b : P1759.Base) (n : ℕ) : ℕ → ℕ :=
  fun k => if k ≤ K then N (.patch C) k b n else 0

/-- What the seeds s show of the exploration w in level K of the window C: the source of a caller, if it lies there, the list of its targets there in their order,
and the root point, if it lies there, as functions of names, boundary length in the level, and seeds. -/
def Shown (N : P1759.Spot → ℕ → P1759.Base → ℕ → ℕ) (C : Window) (K : ℕ) (S : (ℕ → ℕ) → Measure Sph → Seeds → Sph)
    (T : (ℕ → ℕ) → Measure Sph → Seeds → ℕ → Option Sph) (R : Measure Sph → Seeds → Sph) (w : Full) (s : Seeds) : Prop :=
  let V := P1759.level (.patch C) K
  let b := w.2.1.1
  (∀ n, K13.Met w.2.1 n →
    (sourcePoint (P598.alone w.2.1) 0 n ∈ onSphere V →
      P1759.rimLength b n V ≠ 0 ∧ sourcePoint (P598.alone w.2.1) 0 n = S (code N C K b n) (P1759.rimLength b n V) s) ∧
    ∀ k, P598.localTarget w.2.1 n V k = T (code N C K b n) (P1759.rimLength b n V) s k) ∧
  (w.2.2 ∈ onSphere V → P1759.rimLength b (K13.rootCaller w.2.1 true) V ≠ 0 ∧
    w.2.2 = R (P1759.rimLength b (K13.rootCaller w.2.1 true) V) s)

/-- Seeds for all windows of a countable disjoint family at once, independent of each other and of the frame, which show the ends in each window. -/
def EndsAt (Λ : Measure Full) (N : P1759.Spot → ℕ → P1759.Base → ℕ → ℕ) {I : Type} (C : I → Window) (E : Kernel Full (I → Seeds)) : Prop :=
  IsMarkovKernel E ∧
  (Λ ⊗ₘ E).map (fun r => (K13.frameOf r.1,r.2)) = (Λ.map K13.frameOf).prod (Measure.infinitePi fun _ => seedsLaw) ∧
  ∀ i K, ∃ S T R, ∀ᵐ r ∂Λ ⊗ₘ E, Shown N (C i) K S T R r.1 (r.2 i)

/-! ### Components of a window -/

/-- Component number n of U: that of the n-th rational point, empty if there is none or if it had an earlier number. -/
def comp (U : Window) (n : ℕ) : Window :=
  if ∀ m < n, TopologicalSpace.denseSeq ℂ m ∉ connectedComponentIn (U : Set ℂ) (TopologicalSpace.denseSeq ℂ n) then
    ⟨connectedComponentIn (U : Set ℂ) (TopologicalSpace.denseSeq ℂ n),U.isOpen.connectedComponentIn⟩ else ⊥

theorem comp_cases (U : Window) (n : ℕ) : (comp U n : Set ℂ) = connectedComponentIn (U : Set ℂ) (TopologicalSpace.denseSeq ℂ n) ∧
    (∀ m < n, TopologicalSpace.denseSeq ℂ m ∉ (comp U n : Set ℂ)) ∨ (comp U n : Set ℂ) = ∅ := by
  unfold comp
  split_ifs with h
  · exact .inl ⟨rfl,h⟩
  · exact .inr rfl

theorem comp_le (U : Window) (n : ℕ) : comp U n ≤ U := by
  change (comp U n : Set ℂ) ⊆ (U : Set ℂ)
  rcases comp_cases U n with ⟨h,-⟩ | h
  · rw [h]; exact connectedComponentIn_subset _ _
  · rw [h]; exact empty_subset _

theorem comp_connected (U : Window) (n : ℕ) : IsPreconnected (comp U n : Set ℂ) := by
  rcases comp_cases U n with ⟨h,-⟩ | h
  · rw [h]; exact isPreconnected_connectedComponentIn
  · rw [h]; exact isPreconnected_empty

theorem comp_disjoint (U : Window) {n m : ℕ} (hnm : n ≠ m) : Disjoint (comp U n : Set ℂ) (comp U m : Set ℂ) := by
  wlog h : n < m generalizing n m
  · exact (this hnm.symm (by omega)).symm
  rcases comp_cases U n with ⟨h1,-⟩ | h1
  · rcases comp_cases U m with ⟨h2,h3⟩ | h2
    · refine disjoint_left.2 fun z hz hz' => h3 n h ?_
      rw [h1] at hz
      rw [h2] at hz' ⊢
      have e : connectedComponentIn (U : Set ℂ) (TopologicalSpace.denseSeq ℂ m) = connectedComponentIn (U : Set ℂ) (TopologicalSpace.denseSeq ℂ n) :=
        (connectedComponentIn_eq hz').trans (connectedComponentIn_eq hz).symm
      rw [e]
      refine mem_connectedComponentIn ?_
      by_contra hn
      rw [connectedComponentIn_eq_empty hn] at hz
      exact hz
    · rw [h2]; exact disjoint_empty _
  · rw [h1]; exact empty_disjoint _

theorem comp_room {U : Window} (h : LeavesRoom U) (n : ℕ) : LeavesRoom (comp U n) := by
  obtain ⟨V,h1,h2,h3⟩ := h
  exact ⟨V,h1,h2,h3.mono_right (comp_le U n)⟩

/-- A connected window inside U lies inside one component. -/
theorem inside_comp {U O : Window} (h : P598.Inside O U) (hO : IsPreconnected (O : Set ℂ)) : ∃ n, P598.Inside O (comp U n) := by
  rcases (O : Set ℂ).eq_empty_or_nonempty with e0 | hne
  · exact ⟨0,h.1,by change closure (O : Set ℂ) ⊆ _; rw [e0, closure_empty]; exact empty_subset _⟩
  obtain ⟨m,hm⟩ := (TopologicalSpace.denseRange_denseSeq ℂ).exists_mem_open O.isOpen hne
  have hOU : closure (O : Set ℂ) ⊆ (U : Set ℂ) := h.2
  have hc := hO.closure.subset_connectedComponentIn (subset_closure hm) hOU
  have hex : ∃ k, TopologicalSpace.denseSeq ℂ k ∈ connectedComponentIn (U : Set ℂ) (TopologicalSpace.denseSeq ℂ m) :=
    ⟨m,mem_connectedComponentIn (hOU (subset_closure hm))⟩
  have h1 := Nat.find_spec hex
  have e := connectedComponentIn_eq h1
  refine ⟨Nat.find hex,h.1,?_⟩
  change closure (O : Set ℂ) ⊆ (comp U (Nat.find hex) : Set ℂ)
  have h2 : comp U (Nat.find hex) = ⟨connectedComponentIn (U : Set ℂ) (TopologicalSpace.denseSeq ℂ (Nat.find hex)),U.isOpen.connectedComponentIn⟩ := by
    unfold comp
    rw [ite_eq_left]
    intro k hk hmem
    exact Nat.find_min hex hk (by rw [e]; exact hmem)
  rw [h2]
  change closure (O : Set ℂ) ⊆ connectedComponentIn (U : Set ℂ) (TopologicalSpace.denseSeq ℂ (Nat.find hex))
  rw [← e]; exact hc

end CriticalFK.P1550
#print axioms CriticalFK.P1550.inside_comp
