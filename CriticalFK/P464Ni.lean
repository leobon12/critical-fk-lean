import CriticalFK.P464EdgeCut

/-! P464, `Q13_grid`, 18: islands. A glued splitting has no island if its parts have none. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace IGBlueprint
open IGBlueprint.Lib CriticalFK.P25 CriticalFK.P201
open scoped ENNReal
namespace CriticalFK.P464

/-- A curve from `0` has no island. -/
theorem ni_curve {c : Curve} (h0 : c.run 0 = IGBlueprint.pt 0) : NI H (H \ c.finiteTrace) := by
  intro B hB hBH hd hW
  have hBc : B ⊆ c.finiteTrace := fun x hx => by
    by_contra h; exact disjoint_left.1 hd hx ⟨hBH hx, h⟩
  have hrun : ∀ t : unitInterval, c.run t = c.rep t := fun t => dite_eq_left t.2
  set S : Set unitInterval := c.rep ⁻¹' (IGBlueprint.pt '' B) with hS
  have h1 : IsClosed S := (hB.image OnePoint.continuous_coe).isClosed.preimage c.rep.continuous
  have h2 : S = c.rep ⁻¹' (IGBlueprint.pt '' ((H \ c.finiteTrace) ∪ B)) := by
    refine Subset.antisymm (preimage_mono (image_mono subset_union_right)) ?_
    rintro t ⟨x, hx | hx, e⟩
    · refine absurd ?_ hx.2
      show IGBlueprint.pt x ∈ c.trace
      rw [e, ← hrun]; exact ⟨t, t.2, rfl⟩
    · exact ⟨x, hx, e⟩
  have h3 : IsOpen S := by
    rw [h2]; exact (OnePoint.isOpenEmbedding_coe.isOpenMap _ hW).preimage c.rep.continuous
  rcases isClopen_iff.1 ⟨h1, h3⟩ with h4 | h4
  · refine eq_empty_of_forall_notMem fun x hx => ?_
    obtain ⟨t, ht, e⟩ : IGBlueprint.pt x ∈ c.trace := hBc hx
    have : (⟨t, ht⟩ : unitInterval) ∈ S := ⟨x, hx, by rw [← hrun]; exact e.symm⟩
    rw [h4] at this; exact this
  · obtain ⟨x, hx, e⟩ : (0 : unitInterval) ∈ S := by rw [h4]; exact mem_univ _
    have h6 : c.rep 0 = IGBlueprint.pt 0 := by rw [← h0]; exact (hrun 0).symm
    have h7 : x = 0 := OnePoint.coe_injective (e.trans h6)
    have h8 : (0 : ℝ) < x.im := hBH hx
    rw [h7] at h8; simp at h8

theorem Wk.ni {f : ℂ → ℂ} (hf : Wk f) {O : Set ℂ} (hO : O ⊆ H) (h : NI H O) : NI (Vw f) (f '' O) :=
  h.image QuantumZipper.isOpen_H hf.diff.continuousOn hf.cont_iv (fun _ hy => (ivw_mem hy).1)
    (fun _ hx => hf.iv_co hx) (fun _ hy => (ivw_mem hy).2) hO

section
variable {X ι : Type} {Y : ι → Type} {κ : ι → Type} [MeasurableSpace X] [∀ i, MeasurableSpace (Y i)]
  {A : ι → Set X} {F : ι → X → ℂ → ℂ} {u : ι → ℂ → ℝ} {B : ℝ}
  {A' : ∀ i, κ i → Set (Y i)} {F' : ∀ i, κ i → Y i → ℂ → ℂ} {u' : ∀ i, κ i → ℂ → ℝ}

/-- **No islands after gluing.** -/
theorem glue_ni (h : Cls A F u B) (h' : ∀ i, Cls (A' i) (F' i) (u' i) B) {x : X} {y : ∀ i, Y i} (h1 : NI H (rgn A F x))
    (h2 : ∀ i, x ∈ A i → NI H (rgn (A' i) (F' i) (y i))) : NI H (rgn (gA A A') (gF F F') (x, y)) := by
  intro K hK hKH hd hW
  rw [grgn_eq] at hd hW
  set R := ⋃ i, gE A F A' F' x i (y i) with hR
  have hE : ∀ i, gE A F A' F' x i (y i) ⊆ cel A F x i := fun i z hz => by
    obtain ⟨a, w, hw, rfl⟩ := hz
    exact ⟨a, w, (h' i).sub _ hw, rfl⟩
  have hRD : R ⊆ rgn A F x := iUnion_mono hE
  have h3 : K \ rgn A F x = ∅ := by
    refine h1 _ (hK.diff (h.op x)) (sdiff_subset.trans hKH) disjoint_sdiff_left ?_
    have e : rgn A F x ∪ K \ rgn A F x = rgn A F x ∪ (R ∪ K) := by
      rw [union_sdiff_self, ← union_assoc, union_eq_self_of_subset_right hRD]
    rw [e]; exact (h.op x).union hW
  have h4 : K ⊆ rgn A F x := sdiff_eq_empty.1 h3
  refine eq_empty_of_forall_notMem fun z hz => ?_
  obtain ⟨i, hi⟩ := mem_iUnion.1 (h4 hz)
  have hC : IsCompact (K ∩ cel A F x i) := by
    have e : K ∩ cel A F x i = K \ ⋃ j, ⋃ _ : j ≠ i, cel A F x j := by
      ext w
      constructor
      · rintro ⟨a, b⟩
        refine ⟨a, fun hw => ?_⟩
        simp only [mem_iUnion] at hw
        obtain ⟨j, hj, hw⟩ := hw
        exact disjoint_left.1 (h.cel_disj x hj) hw b
      · rintro ⟨a, b⟩
        obtain ⟨j, hj⟩ := mem_iUnion.1 (h4 a)
        by_cases hji : j = i
        · exact ⟨a, hji ▸ hj⟩
        · exact absurd (mem_iUnion.2 ⟨j, mem_iUnion.2 ⟨hji, hj⟩⟩) b
    rw [e]; exact hK.diff (isOpen_iUnion fun j => isOpen_iUnion fun _ => h.cel_open x j)
  have hA : x ∈ A i := hi.1
  have e1 : gE A F A' F' x i (y i) = F i x '' rgn (A' i) (F' i) (y i) := by
    ext w; exact ⟨fun h => h.2, fun h => ⟨hA, h⟩⟩
  have h5 := (h.wk i x).ni ((h' i).sub (y i)) (h2 i hA)
  rw [← e1, ← cel_of hA] at h5
  have h6 : K ∩ cel A F x i = ∅ := by
    refine h5 _ hC inter_subset_right (disjoint_left.2 fun w hw hw' => disjoint_left.1 hd hw.1 (mem_iUnion.2 ⟨i, hw'⟩)) ?_
    have e : gE A F A' F' x i (y i) ∪ K ∩ cel A F x i = (R ∪ K) ∩ cel A F x i := by
      ext w
      constructor
      · rintro (a | a)
        · exact ⟨Or.inl (mem_iUnion.2 ⟨i, a⟩), hE i a⟩
        · exact ⟨Or.inr a.1, a.2⟩
      · rintro ⟨a | a, b⟩
        · obtain ⟨j, hj⟩ := mem_iUnion.1 a
          by_cases hji : j = i
          · exact Or.inl (hji ▸ hj)
          · exact absurd b (disjoint_left.1 (h.cel_disj x hji) (hE j hj))
        · exact Or.inr ⟨a, b⟩
    rw [e]; exact hW.inter (h.cel_open x i)
  exact h6.subset ⟨hz, hi⟩

end

/-- The trivial splitting, with chosen spaces. -/
def cA {X κ : Type} (k0 : κ) (k : κ) : Set X := {_x | k = k0}

theorem const_cut {X κ : Type} [MeasurableSpace X] [StandardBorelSpace X] [Countable κ] {ν : Measure X} [IsProbabilityMeasure ν] (k0 : κ)
    {u : ℂ → ℝ} {B : ℝ} (hu : Measurable u) (hB : ∀ z ∈ H, |u z| ≤ B) :
    Cut ν (cA (X := X) k0) (fun _ _ z => z) (fun _ => u) u B := by
  have hc : Cls (cA (X := X) k0) (fun _ _ z => z) (fun _ => u) B :=
    ⟨fun _ => MeasurableSet.const _, fun _ _ => wk_id, fun _ _ _ => measurable_const, fun _ i j h (h1 : i = k0) (h2 : j = k0) =>
      absurd (h1.trans h2.symm) h, fun _ => hu, fun _ => hB, (abs_nonneg _).trans (hB Complex.I (show 0 < Complex.I.im by simp))⟩
  have hr : ∀ x, rgn (cA (X := X) k0) (fun _ _ z => z) x = H := fun x => by
    ext z
    refine ⟨fun hz => hc.sub x hz, fun hz => mem_iUnion.2 ⟨k0, rfl, z, hz, rfl⟩⟩
  refine { hc with prob := inferInstance, mu0 := hu, bu0 := hB, hit := fun z hz => ae_of_all _ fun x => by rw [hr]; exact hz, id := fun Φ => ?_ }
  have h1 : ∀ x, gc (rgn (cA (X := X) k0) (fun _ _ z => z) x) (val (cA k0) (fun _ _ z => z) (fun _ => u) x) Φ = gc H u Φ := fun x => by
    rw [hr]
    refine gc_congr QuantumZipper.isOpen_H (fun z hz => ?_) Φ
    have hz' : z ∈ cel (cA (X := X) k0) (fun _ _ z => z) x k0 := ⟨rfl, z, hz, rfl⟩
    rw [hc.val_eq hz']
    congr 1
    exact wk_id.iv_co hz
  simp only [h1, integral_const, probReal_univ, one_smul]

theorem const_rgn {X κ : Type} (k0 : κ) (x : X) : rgn (cA (X := X) k0) (fun _ _ z => z) x = H := by
  ext z
  constructor
  · intro hz
    obtain ⟨k, -, w, hw, rfl⟩ := mem_iUnion.1 hz
    exact hw
  · exact fun hz => mem_iUnion.2 ⟨k0, rfl, z, hz, rfl⟩

end CriticalFK.P464
