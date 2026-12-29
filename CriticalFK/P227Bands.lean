import CriticalFK.P227Shrink
import CriticalFK.P227CallerMarkers

/-! P227: one finite list of markers for the passages between two buffers, for all callers of one local pattern and for all
their targets. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped Classical
namespace CriticalFK.P227
open S11

/-- Between a time in A and a time outside N the path runs through a marker of the list. -/
def Cross (L : List DirectedPortion) (A N : Set Sph) (P : Curve) : Prop :=
  ∀ s ∈ unitInterval, ∀ t ∈ unitInterval, P.run s ∈ A → P.run t ∉ N → ∃ a ∈ L, Traverses P a s t ∨ Traverses P a t s

theorem Cross.mono {L L' : List DirectedPortion} {A N : Set Sph} {P : Curve} (h : Cross L A N P) (hL : L ⊆ L') : Cross L' A N P := fun s hs t ht h1 h2 => by
  obtain ⟨a, ha, hh⟩ := h s hs t ht h1 h2; exact ⟨a, hL ha, hh⟩

theorem Cross.sub {L : List DirectedPortion} {A A' N N' : Set Sph} {P : Curve} (h : Cross L A N P) (hA : A' ⊆ A) (hN : N ⊆ N') : Cross L A' N' P :=
  fun s hs t ht h1 h2 => h s hs t ht (hA h1) fun hh => h2 (hN hh)

/-- The markers may be shortened. -/
theorem Cross.shorten {L : List DirectedPortion} {A N : Set Sph} {P : Curve} (hP : P.Simple) (h : Cross L A N P) {L' : List DirectedPortion}
    (hL : ∀ a ∈ L, ∃ x y, 0 ≤ x ∧ x < y ∧ y ≤ 1 ∧ a.part x y ∈ L') : Cross L' A N P := fun s hs t ht h1 h2 => by
  obtain ⟨a, ha, hh⟩ := h s hs t ht h1 h2
  obtain ⟨x, y, k1, k2, k3, k4⟩ := hL a ha
  exact ⟨_, k4, hh.imp (fun h => traverses_part hP hs.1 ht.2 h k1 k2 k3) fun h => traverses_part hP ht.1 hs.2 h k1 k2 k3⟩

theorem Cross.band {L : List DirectedPortion} {A N : Set Sph} {P : Curve} (hP : P.Simple) (h : Cross L A N P) : Band L A N P := by
  have key : ∀ {a : Curve} {s t : ℝ}, 0 ≤ s → t ≤ 1 → Traverses P a s t → ∃ r ∈ Ioo s t, P.run r = markerPoint a := by
    rintro a s t hs ht ⟨u, v, h1, h2, h3, rfl⟩
    have hm : markerPoint (P.part u v) ∈ (P.part u v).trace := image_mono Ioo_subset_Icc_self (marker_open _)
    rw [N15_1.trace_part P (hs.trans h1.le) h2.le (h3.le.trans ht)] at hm
    obtain ⟨r, hr, e⟩ := hm
    exact ⟨r, ⟨h1.trans_le hr.1, hr.2.trans_lt h3⟩, e⟩
  intro s hs t ht h1 h2
  obtain ⟨a, ha, hh | hh⟩ := h s hs t ht h1 h2
  · obtain ⟨r, hr, e⟩ := key hs.1 ht.2 hh; exact ⟨a, ha, r, Or.inl hr, e⟩
  · obtain ⟨r, hr, e⟩ := key ht.1 hs.2 hh; exact ⟨a, ha, r, Or.inr hr, e⟩

/-! ### From the tests to all targets -/

theorem traverses_common {P Q : Curve} (hP : P.Simple) (hQ : Q.Simple) {r r' : ℝ} (h0 : 0 < r) (h1 : r ≤ 1) (h0' : 0 < r') (h1' : r' ≤ 1)
    (e : P.part 0 r = Q.part 0 r') : ∃ φ : ℝ → ℝ, (∀ s ∈ Icc 0 r, φ s ∈ unitInterval ∧ Q.run (φ s) = P.run s) ∧
      ∀ s ∈ Icc 0 r, ∀ t ∈ Icc 0 r, ∀ a, Traverses Q a (φ s) (φ t) → Traverses P a s t := by
  obtain ⟨φ, k1, k2, k3, k4, k5, k6⟩ := common_param hP hQ e le_rfl h0 h1 le_rfl h0' h1'
  have m0 : (0 : ℝ) ∈ Icc 0 r := ⟨le_rfl, h0.le⟩
  have m1 : r ∈ Icc 0 r := ⟨h0.le, le_rfl⟩
  refine ⟨φ, fun s hs => ⟨⟨?_, ?_⟩, k5 s hs⟩, ?_⟩
  · rw [← k3]; exact k1.monotoneOn m0 hs hs.1
  · exact (k1.monotoneOn hs m1 hs.2).trans (k4.trans_le h1')
  rintro s hs t ht a ⟨u, v, j1, j2, j3, rfl⟩
  have hst : s < t := (k1.lt_iff_lt hs ht).1 (j1.trans (j2.trans j3))
  have hsub : Icc s t ⊆ Icc 0 r := Icc_subset_Icc hs.1 ht.2
  obtain ⟨u', hu', eu⟩ := intermediate_value_Icc hst.le (k2.mono hsub) (show u ∈ Icc (φ s) (φ t) from ⟨j1.le, (j2.trans j3).le⟩)
  obtain ⟨v', hv', ev⟩ := intermediate_value_Icc hst.le (k2.mono hsub) (show v ∈ Icc (φ s) (φ t) from ⟨(j1.trans j2).le, j3.le⟩)
  subst eu; subst ev
  have l1 := (k1.lt_iff_lt hs (hsub hu')).1 j1
  have l2 := (k1.lt_iff_lt (hsub hu') (hsub hv')).1 j2
  have l3 := (k1.lt_iff_lt (hsub hv') ht).1 j3
  exact ⟨u', v', l1, l2, l3, k6 u' v' (hsub hu').1 l2 (hsub hv').2⟩

theorem cross_all {S : SFan} (h : S.Ok) {Q : Set Sph} (hQ : Q ⊆ S.Y) (hf : ∀ y ∈ S.Y, ∀ r ∈ Ico (0 : ℝ) 1, ∃ q ∈ Q, (S.P y).run r ∈ (S.P q).trace)
    {L : List DirectedPortion} {A N A₁ N₁ : Set Sph} (hA : A ⊆ interior A₁) (hN : closure N₁ ⊆ N) (hAN : A₁ ⊆ N₁) (hc : ∀ q ∈ Q, Cross L A₁ N₁ (S.P q)) :
    ∀ y ∈ S.Y, Cross L A N (S.P y) := by
  intro y hy
  have hP := h.simple y hy
  have hcr := P222.continuous_run (S.P y)
  -- both times before one
  have low : ∀ s ∈ Ico (0 : ℝ) 1, ∀ t ∈ Ico (0 : ℝ) 1, (S.P y).run s ∈ A₁ → (S.P y).run t ∉ N₁ →
      ∃ a ∈ L, Traverses (S.P y) a s t ∨ Traverses (S.P y) a t s := by
    intro s hs t ht h1 h2
    have hne : s ≠ t := by rintro rfl; exact h2 (hAN h1)
    have hr0 : 0 < max s t := by
      rcases lt_or_gt_of_ne hne with hh | hh
      · exact (hs.1.trans_lt hh).trans_le (le_max_right _ _)
      · exact (ht.1.trans_lt hh).trans_le (le_max_left _ _)
    have hr1 : max s t < 1 := max_lt hs.2 ht.2
    obtain ⟨q, hq, r', hr', e⟩ := hf y hy (max s t) ⟨hr0.le, hr1⟩
    have e2 := h.meet y hy q (hQ hq) (max s t) ⟨hr0.le, hr1.le⟩ r' hr' e.symm
    have hr0' : 0 < r' := prefix_pos hr' e2.symm (nontrivial_part hP le_rfl hr0 hr1.le)
    obtain ⟨φ, k1, k2⟩ := traverses_common hP (h.simple q (hQ hq)) hr0 hr1.le hr0' hr'.2 e2
    have ms : s ∈ Icc 0 (max s t) := ⟨hs.1, le_max_left _ _⟩
    have mt : t ∈ Icc 0 (max s t) := ⟨ht.1, le_max_right _ _⟩
    obtain ⟨a, ha, hh⟩ := hc q hq (φ s) (k1 s ms).1 (φ t) (k1 t mt).1 (by rwa [(k1 s ms).2]) (by rwa [(k1 t mt).2])
    exact ⟨a, ha, hh.imp (k2 s ms t mt a) (k2 t mt s ms a)⟩
  intro s hs t ht h1 h2
  have hA1 : (S.P y).run s ∈ A₁ := interior_subset (hA h1)
  have hN1 : (S.P y).run t ∉ N₁ := fun hh => h2 (hN (subset_closure hh))
  have hne : s ≠ t := by rintro rfl; exact hN1 (hAN hA1)
  rcases lt_or_gt_of_ne hne with hst | hst
  · rcases ht.2.lt_or_eq with ht1 | rfl
    · exact low s ⟨hs.1, hst.trans ht1⟩ t ⟨ht.1, ht1⟩ hA1 hN1
    · have hev : ∀ᶠ r in 𝓝[<] (1 : ℝ), (S.P y).run r ∉ N₁ ∧ s < r :=
        ((hcr.continuousAt.eventually (isClosed_closure.isOpen_compl.mem_nhds fun hh => h2 (hN hh))).filter_mono nhdsWithin_le_nhds |>.mono
          fun r hr hh => hr (subset_closure hh)).and ((lt_mem_nhds hst).filter_mono nhdsWithin_le_nhds)
      obtain ⟨r, ⟨hr, hsr⟩, hr1⟩ := (hev.and self_mem_nhdsWithin).exists
      obtain ⟨a, ha, hh | hh⟩ := low s ⟨hs.1, hst⟩ r ⟨hs.1.trans hsr.le, hr1⟩ hA1 hr
      · exact ⟨a, ha, Or.inl (traverses_mono le_rfl (le_of_lt hr1) hh)⟩
      · obtain ⟨u, v, l1, l2, l3, -⟩ := hh; linarith
  · rcases hs.2.lt_or_eq with hs1 | rfl
    · exact low s ⟨hs.1, hs1⟩ t ⟨ht.1, hst.trans hs1⟩ hA1 hN1
    · have hev : ∀ᶠ r in 𝓝[<] (1 : ℝ), (S.P y).run r ∈ A₁ ∧ t < r :=
        ((hcr.continuousAt.eventually (isOpen_interior.mem_nhds (hA h1))).filter_mono nhdsWithin_le_nhds |>.mono
          fun r hr => interior_subset hr).and ((lt_mem_nhds hst).filter_mono nhdsWithin_le_nhds)
      obtain ⟨r, ⟨hr, hsr⟩, hr1⟩ := (hev.and self_mem_nhdsWithin).exists
      obtain ⟨a, ha, hh | hh⟩ := low r ⟨ht.1.trans hsr.le, hr1⟩ t ⟨ht.1, hst⟩ hr hN1
      · obtain ⟨u, v, l1, l2, l3, -⟩ := hh; linarith
      · exact ⟨a, ha, Or.inr (traverses_mono le_rfl (le_of_lt hr1) hh)⟩

/-! ### The tests -/

theorem cross_tests {F₀ : SphereMap} {p₀ : ℕ → Curve} {x₀ : Sph} (hF₀ : CallerMap F₀) (h₀ : GeometricFan dWin x₀ p₀) {V A N : Set Sph} (hV : IsOpen V)
    (hA : IsClosed A) (hN : IsOpen N) (hAN : A ⊆ N) (hNV : closure N ⊆ V) :
    ∃ L : List DirectedPortion, (∀ a ∈ L, a.Simple ∧ a.trace ⊆ closure N) ∧
      ∀ (F : SphereMap) (x : Sph) (p : ℕ → Curve), CallerMap F → GeometricFan dWin x p → Agree F₀ F p₀ p V → ∀ i, Cross L A N ((p i).map F) := by
  have hB : IsClosed (closure N \ N) := isClosed_closure.sdiff hN
  have hd : Disjoint A (closure N \ N) := Set.disjoint_left.2 fun z h1 h2 => h2.2 (hAN h1)
  obtain ⟨L₁, a1, a2⟩ := caller_markers hF₀ h₀ hV isClosed_closure hNV hA hB hd
  obtain ⟨L₂, b1, b2⟩ := caller_markers hF₀ h₀ hV isClosed_closure hNV hB hA hd.symm
  refine ⟨(L₁ ++ L₂).filter fun a => a.trace ⊆ closure N, fun a ha => ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := List.mem_filter.1 ha
    exact ⟨(List.mem_append.1 h1).elim (fun h => (a1 a h).1) fun h => (b1 a h).1, of_decide_eq_true h2⟩
  intro F x p hF h ag i s hs t ht h1 h2
  set P := (p i).map F
  have hcr := P222.continuous_run P
  have hne : s ≠ t := by rintro rfl; exact h2 (hAN h1)
  have keep : ∀ {a : Curve} {s t : ℝ}, a ∈ L₁ ++ L₂ → 0 ≤ s → t ≤ 1 → P.run '' Icc s t ⊆ closure N → Traverses P a s t →
      a ∈ (L₁ ++ L₂).filter fun a => a.trace ⊆ closure N := by
    rintro a s t ha hs ht hin ⟨u, v, l1, l2, l3, rfl⟩
    refine List.mem_filter.2 ⟨ha, decide_eq_true ?_⟩
    rw [N15_1.trace_part P (hs.trans l1.le) l2.le (l3.le.trans ht)]
    exact (image_mono (Icc_subset_Icc l1.le l3.le)).trans hin
  rcases lt_or_gt_of_ne hne with hst | hst
  · -- the first time after s outside N
    let Z := Icc s t ∩ P.run ⁻¹' Nᶜ
    have hZ : IsCompact Z := isCompact_Icc.inter_right (hN.isClosed_compl.preimage hcr)
    obtain ⟨τ, hτ⟩ := hZ.exists_isLeast ⟨t, ⟨hst.le, le_rfl⟩, h2⟩
    have hsτ : s < τ := lt_of_le_of_ne hτ.1.1.1 fun e => hτ.1.2 (e ▸ hAN h1)
    have hin : P.run '' Icc s τ ⊆ closure N := by
      rw [← closure_Ico hsτ.ne]
      refine (image_closure_subset_closure_image hcr).trans (closure_mono ?_)
      rintro _ ⟨r, hr, rfl⟩
      by_contra hh
      exact absurd (hτ.2 ⟨⟨hr.1, hr.2.le.trans hτ.1.1.2⟩, hh⟩) (not_le.2 hr.2)
    have hτ1 : τ ≤ 1 := hτ.1.1.2.trans ht.2
    obtain ⟨a, ha, hh⟩ := a2 F x p hF h ag i s τ hs.1 hsτ hτ1 hin h1 ⟨hin (mem_image_of_mem _ ⟨hsτ.le, le_rfl⟩), hτ.1.2⟩
    exact ⟨a, keep (List.mem_append.2 (Or.inl ha)) hs.1 hτ1 hin hh, Or.inl (traverses_mono le_rfl hτ.1.1.2 hh)⟩
  · let Z := Icc t s ∩ P.run ⁻¹' Nᶜ
    have hZ : IsCompact Z := isCompact_Icc.inter_right (hN.isClosed_compl.preimage hcr)
    obtain ⟨τ, hτ⟩ := hZ.exists_isGreatest ⟨t, ⟨le_rfl, hst.le⟩, h2⟩
    have hsτ : τ < s := lt_of_le_of_ne hτ.1.1.2 fun e => hτ.1.2 (e ▸ hAN h1)
    have hin : P.run '' Icc τ s ⊆ closure N := by
      rw [← closure_Ioc hsτ.ne]
      refine (image_closure_subset_closure_image hcr).trans (closure_mono ?_)
      rintro _ ⟨r, hr, rfl⟩
      by_contra hh
      exact absurd (hτ.2 ⟨⟨hτ.1.1.1.trans hr.1.le, hr.2⟩, hh⟩) (not_le.2 hr.1)
    have hτ1 : 0 ≤ τ := ht.1.trans hτ.1.1.1
    obtain ⟨a, ha, hh⟩ := b2 F x p hF h ag i τ s hτ1 hsτ hs.2 hin ⟨hin (mem_image_of_mem _ ⟨le_rfl, hsτ.le⟩), hτ.1.2⟩ h1
    exact ⟨a, keep (List.mem_append.2 (Or.inr ha)) hτ1 hs.2 hin hh, Or.inr (traverses_mono hτ.1.1.1 le_rfl hh)⟩

end CriticalFK.P227
#print axioms CriticalFK.P227.cross_all
#print axioms CriticalFK.P227.cross_tests
