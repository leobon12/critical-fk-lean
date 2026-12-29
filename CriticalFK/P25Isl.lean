import CriticalFK.P25Cover

/-! P25, existence: the closed set has no compact island: this is its connectedness, in a form which
is invariant under homeomorphisms of the domain. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace IGBlueprint
open IGBlueprint.Lib
open scoped ENNReal Classical
namespace CriticalFK.P25

/-- The set `D \ O` has no compact relatively open part. -/
def NI (D O : Set ℂ) : Prop := ∀ B, IsCompact B → B ⊆ D → Disjoint B O → IsOpen (O ∪ B) → B = ∅

theorem ni_self (D : Set ℂ) : NI D D := fun B _ h1 h2 _ =>
  eq_empty_of_forall_notMem fun _ hx => disjoint_left.1 h2 hx (h1 hx)

/-- A chord has no island. -/
theorem ni_chord {c : Curve} (hG : N4_5I.Good c) : NI H (H \ c.finiteTrace) := by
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
    have h5 : c.run 0 = IGBlueprint.pt 0 := hG.2.1
    have h6 : c.rep 0 = IGBlueprint.pt 0 := by rw [← h5]; exact (hrun 0).symm
    have h7 : x = 0 := OnePoint.coe_injective (e.trans h6)
    have h8 : (0 : ℝ) < x.im := hBH hx
    rw [h7] at h8; simp at h8

/-- Invariance. -/
theorem NI.image {D D' O : Set ℂ} {φ g : ℂ → ℂ} (hD : IsOpen D) (hφ : ContinuousOn φ D)
    (hg : ContinuousOn g D') (hgm : MapsTo g D' D) (h1 : ∀ x ∈ D, g (φ x) = x)
    (h2 : ∀ y ∈ D', φ (g y) = y) (hOD : O ⊆ D) (h : NI D O) : NI D' (φ '' O) := by
  intro B hB hBD hd hW
  have h3 := h (g '' B) (hB.image_of_continuousOn (hg.mono hBD))
    (by rintro _ ⟨y, hy, rfl⟩; exact hgm (hBD hy)) ?_ ?_
  · exact image_eq_empty.1 h3
  · refine disjoint_left.2 ?_
    rintro _ ⟨y, hy, rfl⟩ hO
    exact disjoint_left.1 hd hy ⟨_, hO, h2 y (hBD hy)⟩
  · have e : O ∪ g '' B = D ∩ φ ⁻¹' (φ '' O ∪ B) := by
      ext x
      constructor
      · rintro (hx | ⟨y, hy, rfl⟩)
        · exact ⟨hOD hx, Or.inl ⟨x, hx, rfl⟩⟩
        · exact ⟨hgm (hBD hy), Or.inr (by rw [mem_preimage.symm]; show φ (g y) ∈ B; rw [h2 y (hBD hy)]; exact hy)⟩
      · rintro ⟨hx, ⟨x', hx', e⟩ | hx'⟩
        · left; rw [← h1 x hx, ← e, h1 x' (hOD hx')]; exact hx'
        · right; exact ⟨φ x, hx', h1 x hx⟩
    rw [e]; exact hφ.isOpen_inter_preimage hD hW

theorem Gd.ni {f : SphereMap} (hf : Gd f) {O : Set ℂ} (hO : O ⊆ H) (h : NI H O) :
    NI (V f) (localCoord f '' O) :=
  h.image QuantumZipper.isOpen_H hf.diff.continuousOn hf.cont_iv (fun _ hy => (iv_mem hy).1)
    (fun _ hx => hf.iv_coord hx) (fun _ hy => (iv_mem hy).2) hO

theorem Spl.Ok.reg_H {S : Spl} {x : ℝ × ℝ} {B : ℝ} (h : S.Ok x B) (c : Curve) : S.reg c ⊆ H :=
  iUnion_subset fun i => iUnion_subset fun _ => (h.gd i c).V_sub

namespace Tr
variable {T : Tr} {B : ℝ}

/-- The final cells inside a node which is not final are inside its children. -/
theorem Ok.rg_kid (h : T.Ok B) {N : Set Nd} {ω : Om} {ν : Nd} (h1 : tl N ν) (h2 : ν ∈ N)
    (h3 : ω ∈ T.ex ν) {z : ℂ} (hz : z ∈ T.rg N ω) (hzν : z ∈ V (T.ch ν ω)) :
    ∃ i, ω ν ∈ (T.S ν).ok i ∧ z ∈ V (T.ch (i :: ν) ω) := by
  simp only [rg, mem_iUnion] at hz
  obtain ⟨κ, hκ, hzκ⟩ := hz
  have key : ∀ κ' : Nd, κ'.length = ν.length + 1 → ω ∈ T.ex κ' → z ∈ V (T.ch κ' ω) →
      ∃ i, ω ν ∈ (T.S ν).ok i ∧ z ∈ V (T.ch (i :: ν) ω) := by
    rintro (_ | ⟨i, κ'⟩) hl hx hz'
    · simp at hl
    · obtain rfl := h.same_gen (by simpa using hl) hx.1 h3 (h.V_mono _ _ _ hz') hzν
      exact ⟨i, hx.2, hz'⟩
  rcases lt_trichotomy κ.length ν.length with hl | hl | hl
  · obtain ⟨κ', e, hA, hx, hz'⟩ := h.anc h1 h3 hzν hl
    exact absurd (h.same_gen e hx hκ.2 hz' hzκ ▸ hA) hκ.1.2
  · exact absurd ((h.same_gen hl hκ.2 h3 hzκ hzν).symm ▸ h2) hκ.1.2
  · rcases (Nat.succ_le_of_lt hl).lt_or_eq with h4 | h4
    · obtain ⟨κ', e, -, hx, hz'⟩ := h.anc hκ.1.1 hκ.2 hzκ h4
      exact key κ' e hx hz'
    · exact key κ h4.symm hκ.2 hzκ

/-- **The set of the tree has no island.** -/
theorem Ok.ni (h : T.Ok B) {N : Set Nd} {ω : Om} (hfull : volume (H \ T.rg N ω) = 0)
    (hs : ∀ ν, NI H ((T.S ν).reg (ω ν))) : NI H (T.rg N ω) := by
  intro K hK hKH hd hW
  by_contra hne
  obtain ⟨b, hb⟩ := nonempty_iff_ne_empty.2 hne
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hW b (Or.inr hb)
  have hbr : b ∉ T.rg N ω := disjoint_left.1 hd hb
  have hballH : ball b ε ⊆ H := hball.trans (union_subset (h.rg_sub N ω) hKH)
  obtain ⟨z, hz, hzr⟩ : ∃ z ∈ ball b ε, z ∈ T.rg N ω := by
    by_contra! hno
    have h1 : volume (ball b ε) = 0 := measure_mono_null
      (show ball b ε ⊆ H \ T.rg N ω from fun z hz => ⟨hballH hz, hno z hz⟩) hfull
    exact (isOpen_ball.measure_pos volume ⟨b, mem_ball_self hε⟩).ne' h1
  have key : ∀ n : ℕ, ∃ ν : Nd, ν.length = n ∧ ω ∈ T.ex ν ∧ tl N ν ∧ ν ∈ N ∧
      IsCompact (K ∩ V (T.ch ν ω)) ∧ ball b ε ⊆ V (T.ch ν ω) := by
    have hN : ∀ ν, tl N ν → ω ∈ T.ex ν → b ∈ V (T.ch ν ω) → ν ∈ N := fun ν h1 h2 h3 => by
      by_contra hν
      exact hbr (mem_iUnion.2 ⟨ν, mem_iUnion.2 ⟨⟨⟨h1, hν⟩, h2⟩, h3⟩⟩)
    intro n
    induction n with
    | zero =>
      have e : V (T.ch [] ω) = H := V_id
      refine ⟨[], rfl, mem_univ _, trivial, hN [] trivial (mem_univ _) (by rw [e]; exact hKH hb), ?_, ?_⟩
      · rw [e, inter_eq_left.2 hKH]; exact hK
      · rw [e]; exact hballH
    | succ n ih =>
      obtain ⟨ν, hl, hx, ht, hν, hc, hbν⟩ := ih
      set R := localCoord (T.ch ν ω) '' (T.S ν).reg (ω ν) with hR
      have hRk : ∀ {y}, y ∈ R ↔ ∃ i, ω ν ∈ (T.S ν).ok i ∧ y ∈ V (T.ch (i :: ν) ω) := fun {y} => by
        rw [hR]
        constructor
        · rintro ⟨w, hw, rfl⟩
          simp only [Spl.reg, mem_iUnion] at hw
          obtain ⟨i, hi, hw⟩ := hw
          exact ⟨i, hi, by rw [h.V_cons]; exact ⟨w, hw, rfl⟩⟩
        · rintro ⟨i, hi, hy⟩
          rw [h.V_cons] at hy
          obtain ⟨w, hw, rfl⟩ := hy
          exact ⟨w, mem_iUnion.2 ⟨i, mem_iUnion.2 ⟨hi, hw⟩⟩, rfl⟩
      have hrgR : T.rg N ω ∩ V (T.ch ν ω) ⊆ R := fun y hy => hRk.2 (h.rg_kid ht hν hx hy.1 hy.2)
      have hRV : R ⊆ V (T.ch ν ω) := image_mono ((h ν).reg_H _)
      have hRo : IsOpen R := (h.gd ν ω).open_image
        (isOpen_iUnion fun i => isOpen_iUnion fun _ => ((h ν).gd i _).V_open) ((h ν).reg_H _)
      have h1 : (K ∩ V (T.ch ν ω)) \ R = ∅ := by
        refine (h.gd ν ω).ni ((h ν).reg_H _) (hs ν) _ (hc.diff hRo)
          (sdiff_subset.trans inter_subset_right) disjoint_sdiff_left ?_
        have e : R ∪ (K ∩ V (T.ch ν ω)) \ R = R ∪ (T.rg N ω ∪ K) ∩ V (T.ch ν ω) := by
          rw [union_sdiff_self, union_inter_distrib_right, ← union_assoc, union_eq_self_of_subset_right hrgR]
        rw [e]; exact hRo.union (hW.inter (h.gd ν ω).V_open)
      have hKR : K ∩ V (T.ch ν ω) ⊆ R := sdiff_eq_empty.1 h1
      have hbR : ball b ε ⊆ R := fun y hy => (hball hy).elim (fun h2 => hrgR ⟨h2, hbν hy⟩)
        fun h2 => hKR ⟨h2, hbν hy⟩
      obtain ⟨i, hi, hbi⟩ := hRk.1 (hbR (mem_ball_self hε))
      set R' := ⋃ j, ⋃ _ : j ≠ i ∧ ω ν ∈ (T.S ν).ok j, V (T.ch (j :: ν) ω) with hR'
      have hR'o : IsOpen R' := isOpen_iUnion fun j => isOpen_iUnion fun _ => (h.gd _ ω).V_open
      have hsplit : R ⊆ V (T.ch (i :: ν) ω) ∪ R' := fun y hy => by
        obtain ⟨j, hj, hyj⟩ := hRk.1 hy
        by_cases e : j = i
        · left; rwa [← e]
        · right; exact mem_iUnion.2 ⟨j, mem_iUnion.2 ⟨⟨e, hj⟩, hyj⟩⟩
      have hdis : Disjoint (V (T.ch (i :: ν) ω)) R' := by
        refine disjoint_left.2 fun y hy hy' => ?_
        simp only [hR', mem_iUnion] at hy'
        obtain ⟨j, ⟨hne', hj⟩, hyj⟩ := hy'
        have := h.same_gen (ν := i :: ν) (ν' := j :: ν) rfl ⟨hx, hi⟩ ⟨hx, hj⟩ hy hyj
        exact hne' (List.cons.inj this).1.symm
      have hx' : ω ∈ T.ex (i :: ν) := ⟨hx, hi⟩
      refine ⟨i :: ν, by simp [hl], hx', ⟨ht, hν⟩, hN _ ⟨ht, hν⟩ hx' hbi, ?_, ?_⟩
      · have e : K ∩ V (T.ch (i :: ν) ω) = (K ∩ V (T.ch ν ω)) \ R' := by
          ext y
          constructor
          · exact fun hy => ⟨⟨hy.1, h.V_mono _ _ _ hy.2⟩, disjoint_left.1 hdis hy.2⟩
          · exact fun hy => ⟨hy.1.1, (hsplit (hKR hy.1)).resolve_right hy.2⟩
        rw [e]; exact hc.diff hR'o
      · refine (convex_ball b ε).isPreconnected.subset_left_of_subset_union (h.gd _ ω).V_open hR'o hdis
          (hbR.trans hsplit) ⟨b, mem_ball_self hε, hbi⟩
  simp only [rg, mem_iUnion] at hzr
  obtain ⟨κ, hκ, hzκ⟩ := hzr
  obtain ⟨ν, hl, hx, -, hν, -, hbν⟩ := key κ.length
  exact hκ.1.2 (h.same_gen hl hx hκ.2 (hbν hz) hzκ ▸ hν)

end Tr
end CriticalFK.P25
