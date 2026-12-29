import CriticalFK.P940Topo
import CriticalFK.P940Count
import CriticalFK.P612EndLoops
import CriticalFK.P616Plan

/-! P940: `P616.Gap7`. Area of the outside and number of the larger loops with a given area outside are read from the outside. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P940
open S49 P616
open ST3 (LoopCollection Loop Occurrence occurrenceLoop loopInterior)

variable {W : Window} {L M : Loop}

theorem pole_off (h : M.trace ⊆ pt '' points W) : pole ∉ M.trace := by
  intro hp
  obtain ⟨z, -, hz⟩ := h hp
  exact OnePoint.coe_ne_infty z hz

/-- A loop of the domain around 0 surrounds `L` if and only if it lies outside `L`. -/
theorem surround_iff (hL : L.IsSimple) (hLs : L.trace ⊆ pt '' points W) (hL0 : S08.surroundsZero L)
    (hM : M.IsSimple) (hM0 : S08.surroundsZero M) :
    (M.trace ⊆ pt '' points W ∧ L.trace ⊆ loopInterior M) ↔ M.trace ⊆ pt '' outside W L := by
  have irr : ∀ {K : Loop}, ¬ K.trace ⊆ loopInterior K := by
    intro K h
    obtain ⟨z, hz⟩ := P170.trace_nonempty K
    exact h hz (Or.inl hz)
  constructor
  · rintro ⟨hMs, hi⟩
    have hd : Disjoint M.trace L.trace := disjoint_left.2 fun x hx hl => hi hl (Or.inl hx)
    have hc : M.trace ⊆ outer L ∪ loopInterior L := by
      intro z hz
      by_cases ho : z ∈ outer L
      · exact Or.inl ho
      · exact Or.inr fun h => h.elim (disjoint_left.1 hd hz) ho
    have ho : IsOpen (outer L) := (P170.trace_isClosed _).isOpen_compl.connectedComponentIn
    rcases (P170.trace_connected M).subset_or_subset ho (P170.isOpen_inner _) (P170.disjoint_inner_outer _).symm hc with h | h
    · intro z hz
      obtain ⟨w, hw, rfl⟩ := hMs hz
      exact ⟨w, ⟨hw, h hz⟩, rfl⟩
    · exact (irr (hi.trans (P613.inner_subset_of_trace_inside hM (pole_off hMs) h))).elim
  · intro h
    have hMs : M.trace ⊆ pt '' points W := h.trans (image_mono inter_subset_left)
    have ho : M.trace ⊆ outer L := fun z hz => by
      obtain ⟨w, hw, rfl⟩ := h hz
      exact hw.2
    have hd : Disjoint M.trace L.trace := disjoint_left.2 fun x hx hl => connectedComponentIn_subset _ _ (ho hx) hl
    refine ⟨hMs, ?_⟩
    rcases P170.nested_or_disjoint hd with h1 | h1 | h1
    · obtain ⟨z, hz⟩ := P170.trace_nonempty M
      exact (disjoint_left.1 (P170.disjoint_inner_outer L) (P613.trace_inside_of_inner_subset hM (pole_off hMs) hd h1 hz) (ho hz)).elim
    · exact P613.trace_inside_of_inner_subset hL (pole_off hLs) hd.symm h1
    · exact (disjoint_left.1 h1 hM0 hL0).elim

theorem isOpen_outside (W : Window) (M : Loop) : IsOpen (outside W M) :=
  W.isOpen.inter ((P170.trace_isClosed M).isOpen_compl.connectedComponentIn.preimage OnePoint.continuous_coe)

theorem read {ρ : Sph} (hW : W = pWin ∨ W = deletedPlane) {h : Fld W} {Γ : LoopCollection} {p : ℂ} {O : Rim} {I : Core}
    (H : LoopHole W ρ h Γ L p O I) (hΓ : Γ.IsSimpleDisjoint) (a : ℝ) :
    rimArea O = S41.area 2 h (outside W L) ∧ number a O = (bigger a W h Γ L : ℝ≥0∞) := by
  obtain ⟨c, hc, -, -, ⟨b, hb⟩, hA⟩ := H.outer
  have hcc : ContinuousOn c (ring ‖O.1‖) := hc.hol.continuousOn
  constructor
  · have := sup_area (norm_nonneg _) hcc hA (S := univ) (T := univ) MeasurableSet.univ (fun u _ => by simp)
    rw [univ_inter, hc.image] at this
    exact this
  -- one loop
  have one : ∀ i : Occurrence O.2.2, (O, occurrenceLoop i) ∈ big a ↔ S08.surroundsZero (occurrenceLoop (b i).1) ∧
      ENNReal.ofReal a ≤ S41.area 2 h (outside W (occurrenceLoop (b i).1)) := by
    intro i
    obtain ⟨h1, h2, h3⟩ := hb i
    have hs := (b i).2.trans (image_mono (inter_subset_left : outside W L ⊆ points W))
    have hf : flat (occurrenceLoop (b i).1).trace = c '' flat (occurrenceLoop i).trace := by
      rw [h3]; exact P612.flat_sphere_image rfl fun _ _ => rfl
    obtain ⟨hz, ho⟩ := image_loop hW H.simple H.sub H.around hc h1 h2 (hΓ.1 _) (pole_off hs) hf
    refine (and_congr_left' hz).trans (and_congr_right fun h0 => ?_)
    have e := ho h0
    have := sup_area (norm_nonneg _) hcc hA (S := outside W (occurrenceLoop (b i).1)) (T := flat (loopInterior (occurrenceLoop i)))
      (isOpen_outside _ _).measurableSet (fun u hu => by
        rw [e]
        constructor
        · rintro ⟨v, hv, hvu⟩
          exact hc.inj (Or.inl hv.1) (Or.inl hu) hvu ▸ hv.2
        · exact fun h => ⟨u, ⟨hu, h⟩, rfl⟩)
    rw [inter_eq_left.2 (e.subset.trans (image_mono inter_subset_left))] at this
    show ENNReal.ofReal a ≤ part O (occurrenceLoop i) ↔ _
    rw [part, this]
  rw [number_eq]
  congr 1
  have hinj : Function.Injective fun i => (b i).1 := Subtype.val_injective.comp b.injective
  rw [bigger, ← hinj.encard_image]
  congr 1
  ext j; constructor
  · rintro ⟨i, hi, rfl⟩
    obtain ⟨h0, h1⟩ := (one i).1 hi
    have := (surround_iff H.simple H.sub H.around (hΓ.1 _) h0).2 (b i).2
    exact ⟨h0, this.1, this.2, h1⟩
  · rintro ⟨h0, h1, h2, h3⟩
    have hj := (surround_iff H.simple H.sub H.around (hΓ.1 _) h0).1 ⟨h1, h2⟩
    refine ⟨b.symm ⟨j, hj⟩, (one _).2 ?_, by simp⟩
    rw [b.apply_symm_apply]; exact ⟨h0, h3⟩

/-- **Area and larger loops are read from the outside.** -/
theorem Gap7_of : P616.Gap7 :=
  ⟨measurable_rimArea, fun a _ => ⟨number a, measurable_number a, fun _ _ hW _ _ _ _ _ _ H hΓ =>
    read (hW.imp And.left And.left) H hΓ a⟩⟩

#print axioms Gap7_of
end CriticalFK.P940
