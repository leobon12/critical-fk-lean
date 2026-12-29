import CriticalFK.P112Basic
import IGBlueprint.Lib.N51_3FinCro

/-! P112: a component `U` cut off by a path at time `σ` from the component `T`.
The end point of the cut lies on the past, and near `σ` there is a last visit:
otherwise a logarithm of `(z - u) / (z - t)` would extend to the whole past. -/
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint
open QuantumZipper.CA.Topo (HasLogOn not_separates_of_hasLogOn hasLogOn_of_not_separates)
open scoped ENNReal NNReal
namespace CriticalFK.P112
open CriticalFK.S05

/-- Two logarithms of one function differ by a constant on a connected set. -/
theorem log_diff {X : Type*} [TopologicalSpace X] {C : Set X} (hC : IsPreconnected C) {l l' : X → ℂ}
    (h : ContinuousOn l C) (h' : ContinuousOn l' C)
    (e : ∀ w ∈ C, Complex.exp (l w) = Complex.exp (l' w)) {p q : X} (hp : p ∈ C) (hq : q ∈ C) :
    l p - l' p = l q - l' q :=
  Lib.N51_3Fin.log_const (M := (fun w => l w - l' w) '' C) (hC.image _ (h.sub h')) (F := id)
    continuousOn_id
    (by rintro _ ⟨w, hw, rfl⟩
        show Complex.exp (l w - l' w) = 1
        rw [Complex.exp_sub, e w hw, div_self (Complex.exp_ne_zero _)])
    (mem_image_of_mem _ hp) (mem_image_of_mem _ hq)

theorem log_glue {g : ℂ → ℂ} {A B : Set ℂ} (hA : IsClosed A) (hB : IsClosed B) {l l' : ℂ → ℂ}
    (h : ContinuousOn l A) (h' : ContinuousOn l' B) (e : ∀ z ∈ A, Complex.exp (l z) = g z)
    (e' : ∀ z ∈ B, Complex.exp (l' z) = g z) (hag : ∀ z ∈ A, z ∈ B → l z = l' z) :
    HasLogOn g (A ∪ B) := by
  classical
  refine ⟨fun z => if z ∈ A then l z else l' z, ?_, ?_⟩
  · refine ContinuousOn.union_of_isClosed ?_ ?_ hA hB
    · exact h.congr fun z hz => by simp [hz]
    · refine h'.congr fun z hz => ?_
      by_cases k : z ∈ A
      · simp [k, hag z k hz]
      · simp [k]
  · intro z hz
    by_cases k : z ∈ A
    · simp [k, e z k]
    · simp [k, e' z (hz.resolve_left k)]

/-- The circle and the path until `s`. -/
def pas (γ : ℝ≥0 → ℂ) (s : ℝ≥0) : Set ℂ := rim (γ '' Icc 0 s)

structure Cut (γ : ℝ≥0 → ℂ) (σ : ℝ≥0) (U T : Set ℂ) : Prop where
  cont : Continuous γ
  start : ‖γ 0‖ = 1
  pos : 0 < σ
  hU : IsComp (IGBlueprint.D \ γ '' Icc 0 σ) U
  hT : IsComp (IGBlueprint.D \ γ '' Icc 0 σ) T
  ne : U ≠ T
  early : ∀ s < σ, ∃ V, IsComp (IGBlueprint.D \ γ '' Icc 0 s) V ∧ U ⊆ V ∧ T ⊆ V

variable {γ : ℝ≥0 → ℂ} {σ : ℝ≥0} {U T : Set ℂ}

theorem trk_compact (hγ : Continuous γ) (s : ℝ≥0) : IsCompact (γ '' Icc 0 s) := isCompact_Icc.image hγ

theorem pas_compact (hγ : Continuous γ) (s : ℝ≥0) : IsCompact (pas γ s) := rim_compact (trk_compact hγ s)

theorem pas_mono {s t : ℝ≥0} (h : s ≤ t) : pas γ s ⊆ pas γ t :=
  union_subset_union_right _ (image_mono (Icc_subset_Icc_right h))

theorem pas_mem {s t : ℝ≥0} (h : s ≤ t) : γ s ∈ pas γ t := Or.inr ⟨s, ⟨zero_le, h⟩, rfl⟩

theorem pas_conn (hγ : Continuous γ) (h0 : ‖γ 0‖ = 1) (s : ℝ≥0) : IsPreconnected (pas γ s) :=
  IsPreconnected.union (γ 0) (mem_sphere_zero_iff_norm.2 h0) ⟨0, ⟨le_rfl, zero_le⟩, rfl⟩
    (isPreconnected_sphere (by simp) _ _) (isPreconnected_Icc.image _ hγ.continuousOn)

theorem pas_split {s t : ℝ≥0} (h : s ≤ t) : pas γ t = pas γ s ∪ γ '' Icc s t := by
  unfold pas rim
  rw [union_assoc, ← image_union, Icc_union_Icc_eq_Icc zero_le h]

theorem off_pas {s : ℝ≥0} {V : Set ℂ} (hV : IsComp (IGBlueprint.D \ γ '' Icc 0 s) V) : V ⊆ (pas γ s)ᶜ :=
  (comp_sub hV).trans off_rim

namespace Cut
variable (c : Cut γ σ U T)
include c

theorem openU : IsOpen U := comp_open (trk_compact c.cont σ).isClosed c.hU
theorem openT : IsOpen T := comp_open (trk_compact c.cont σ).isClosed c.hT

theorem disj : Disjoint U T := disjoint_left.2 fun _ h1 h2 => c.ne (comp_eq c.hU c.hT h1 h2)

theorem disjT : Disjoint T (closure U) := (c.disj.symm.closure_right c.openT)
theorem disjU : Disjoint U (closure T) := (c.disj.closure_right c.openU)

/-- Before `σ` the component of the past goes out of `T`, through the late path. -/
theorem touch {s : ℝ≥0} (hs : s < σ) {V : Set ℂ} (hV : IsComp (IGBlueprint.D \ γ '' Icc 0 s) V)
    (hUV : U ⊆ V) (hTV : T ⊆ V) : ∃ τ ∈ Ioc s σ, γ τ ∈ V ∧ γ τ ∈ closure T := by
  by_contra hno
  push Not at hno
  obtain ⟨t, ht⟩ := comp_ne c.hT
  obtain ⟨u, hu⟩ := comp_ne c.hU
  have h : V ⊆ T := by
    refine (comp_conn hV).subset_of_closure_inter_subset c.openT ⟨t, hTV ht, ht⟩ ?_
    rintro x ⟨hx, hxV⟩
    by_contra hxT
    have h1 : x ∈ pas γ σ := frontier_rim (trk_compact c.cont σ) c.hT
      (by rw [c.openT.frontier_eq]; exact ⟨hx, hxT⟩)
    have h2 := off_pas hV hxV
    rw [pas_split hs.le] at h1
    obtain ⟨τ, hτ, rfl⟩ := h1.resolve_left h2
    refine hno τ ⟨lt_of_le_of_ne hτ.1 fun k => h2 (k ▸ pas_mem le_rfl), hτ.2⟩ hxV hx
  exact disjoint_left.1 c.disj hu (h (hUV hu))

/-- The end point of the cut is on the boundary of `T`. -/
theorem end_mem : γ σ ∈ closure T := by
  by_contra h
  have h1 := c.cont.continuousAt.eventually (isClosed_closure.isOpen_compl.mem_nhds h : _ ∈ 𝓝 (γ σ))
  obtain ⟨l, hl, hl'⟩ := exists_Ioc_subset_of_mem_nhds h1 ⟨0, c.pos⟩
  obtain ⟨V, hV, h2, h3⟩ := c.early l hl
  obtain ⟨τ, hτ, -, k⟩ := c.touch hl hV h2 h3
  exact hl' hτ k

/-- **The last visit.** -/
theorem last {m : ℝ≥0} (hm : m < σ) :
    ∃ s, m ≤ s ∧ s < σ ∧ γ σ ∈ pas γ s ∧ ∀ τ ∈ Ioo s σ, γ τ ≠ γ σ := by
  by_contra hno
  push Not at hno
  obtain ⟨t, ht⟩ := comp_ne c.hT
  obtain ⟨u, hu⟩ := comp_ne c.hU
  have hut : ∀ s ≤ σ, u ∉ pas γ s ∧ t ∉ pas γ s := fun s hs =>
    ⟨fun k => off_pas c.hU hu (pas_mono hs k), fun k => off_pas c.hT ht (pas_mono hs k)⟩
  set φ : ℂ → ℂ := fun z => (z - u) / (z - t) with hφ
  have hφ0 : ∀ z ∈ pas γ σ, φ z ≠ 0 := fun z hz => div_ne_zero
    (sub_ne_zero.2 fun k => (hut σ le_rfl).1 (k ▸ hz)) (sub_ne_zero.2 fun k => (hut σ le_rfl).2 (k ▸ hz))
  have hφc : ContinuousOn φ (pas γ σ) := by
    refine ContinuousOn.div (by fun_prop) (by fun_prop) fun z hz => ?_
    exact sub_ne_zero.2 fun k => (hut σ le_rfl).2 (k ▸ hz)
  have hr := pas_mem (γ := γ) (le_refl σ)
  -- the principal logarithm near the end point
  set ψ : ℝ≥0 → ℂ := fun s => φ (γ (min s σ)) / φ (γ σ) with hψ
  have hψc : Continuous ψ := by
    refine Continuous.div_const ?_ _
    exact hφc.comp_continuous (c.cont.comp (by fun_prop)) fun s => pas_mem (min_le_right _ _)
  have hψσ : ψ σ ∈ Complex.slitPlane := by
    simp only [hψ, min_self]
    rw [div_self (hφ0 _ hr)]
    exact Complex.one_mem_slitPlane
  obtain ⟨l, hl, hl'⟩ := exists_Ioc_subset_of_mem_nhds
    (hψc.continuousAt.eventually (Complex.isOpen_slitPlane.mem_nhds hψσ)) ⟨0, c.pos⟩
  obtain ⟨s, hs1, hs⟩ := exists_between (max_lt hm hl)
  have hms : m ≤ s := (le_max_left _ _).trans hs1.le
  have hsl : ∀ τ ∈ Icc s σ, φ (γ τ) / φ (γ σ) ∈ Complex.slitPlane := fun τ hτ => by
    have := hl' ⟨((le_max_right _ _).trans_lt hs1).trans_le hτ.1, hτ.2⟩
    simp only [hψ, mem_ofPred_eq, min_eq_left hτ.2] at this
    exact this
  -- logarithms on the earlier pasts
  have hlog : ∀ s < σ, HasLogOn φ (pas γ s) := fun s hs => by
    obtain ⟨V, hV, h2, h3⟩ := c.early s hs
    exact hasLogOn_of_not_separates (pas_compact c.cont s)
      ((comp_conn hV).subset_connectedComponentIn (h2 hu) (off_pas hV) (h3 ht))
  obtain ⟨L, hLc, hL⟩ := hlog s hs
  set a : ℂ := L (γ s) - Complex.log (φ (γ s) / φ (γ σ)) with ha
  set M : ℂ → ℂ := fun z => Complex.log (φ z / φ (γ σ)) + a with hM
  have hsub : ∀ τ ≤ σ, γ '' Icc s τ ⊆ pas γ σ := fun τ hτ => by
    rintro _ ⟨x, hx, rfl⟩; exact pas_mem (hx.2.trans hτ)
  have hMc : ContinuousOn M (γ '' Icc s σ) := by
    refine ContinuousOn.add (ContinuousOn.clog ((hφc.mono (hsub σ le_rfl)).div_const _) ?_) continuousOn_const
    rintro _ ⟨τ, hτ, rfl⟩
    exact hsl τ hτ
  have hMe : ∀ z ∈ γ '' Icc s σ, Complex.exp (M z) = φ z := by
    have h1 : Complex.exp a = φ (γ σ) := by
      rw [ha, Complex.exp_sub, hL _ (pas_mem le_rfl), Complex.exp_log
        (Complex.slitPlane_ne_zero (hsl s ⟨le_rfl, hs.le⟩))]
      exact div_div_cancel₀ (hφ0 _ (pas_mem hs.le))
    rintro _ ⟨τ, hτ, rfl⟩
    rw [hM, Complex.exp_add, h1, Complex.exp_log (Complex.slitPlane_ne_zero (hsl τ hτ))]
    exact div_mul_cancel₀ _ (hφ0 _ hr)
  have hMs : M (γ s) = L (γ s) := by simp [hM, ha]
  -- they agree at the times before `σ`
  have hag : ∀ τ, s ≤ τ → τ < σ → γ τ ∈ pas γ s → L (γ τ) = M (γ τ) := by
    intro τ h1 h2 h3
    obtain ⟨L', hLc', hL'⟩ := hlog τ h2
    have hsu : γ '' Icc s τ ⊆ pas γ τ := by rintro _ ⟨x, hx, rfl⟩; exact pas_mem hx.2
    have k1 := log_diff (pas_conn c.cont c.start s) hLc (hLc'.mono (pas_mono h1))
      (fun w hw => (hL w hw).trans (hL' w (pas_mono h1 hw)).symm) h3 (pas_mem le_rfl)
    have k2 := log_diff (isPreconnected_Icc.image _ c.cont.continuousOn)
      (hMc.mono (image_mono (Icc_subset_Icc_right h2.le))) (hLc'.mono hsu)
      (fun w hw => (hMe w (image_mono (Icc_subset_Icc_right h2.le) hw)).trans (hL' w (hsu hw)).symm)
      (mem_image_of_mem γ (right_mem_Icc.2 h1)) (mem_image_of_mem γ (left_mem_Icc.2 h1))
    rw [hMs] at k2
    linear_combination k1 - k2
  have hall : HasLogOn φ (pas γ σ) := by
    rw [pas_split hs.le]
    refine log_glue (pas_compact c.cont s).isClosed (isCompact_Icc.image c.cont).isClosed hLc hMc hL hMe ?_
    rintro _ h1 ⟨τ, hτ, rfl⟩
    rcases hτ.2.lt_or_eq with h2 | h2
    · exact hag τ hτ.1 h2 h1
    · rw [h2] at h1 ⊢
      obtain ⟨τ', h3, h4⟩ := hno s hms hs h1
      rw [← h4] at h1 ⊢
      exact hag τ' h3.1.le h3.2 h1
  have := not_separates_of_hasLogOn (pas_compact c.cont σ) (hut σ le_rfl).1 (hut σ le_rfl).2 hall
  rw [pas, ← comp_rim c.hU hu] at this
  exact disjoint_left.1 c.disj this ht

end Cut
end CriticalFK.P112
