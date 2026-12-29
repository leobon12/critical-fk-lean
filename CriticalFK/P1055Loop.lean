import CriticalFK.P1055Match
import CriticalFK.P1008Matching

/-! P1055, part 9: the loops outside correspond; the full match `DMatch`. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Metric IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1055
open S49 ST3 P612 P613
open S41 (closedH len bank)

variable {K K' : Set ℂ} {w w' z z' q : ℂ} {L L' : Loop} {a b : ℂ → ℂ} {s : ℝ} {x y : Decor} {Γ Γ' Δ : LoopCollection}

/-- The loops outside, in the disk chart and in the half-plane. -/
theorem half_match (A : Holed K w L z a q) (hs : Γ.IsSimpleDisjoint) (hh : ∀ i : Occurrence Γ, (occurrenceLoop i).trace ⊆ half) :
    LoopMatching (pull w Γ) Γ (pt '' outside pWin L) (half \ pt '' K) (rootChart w A.mem) := by
  have h := matching_restrict_chart (pull_spec A.mem hs hh) (rootChart w A.mem).injective.injOn (mapsTo_univ _ _) (V := pt '' outside pWin L)
    (by rw [outside_sphere A.simple A.sub A.around]; exact inter_subset_left)
  rwa [rootChart_open_image A.compact A.up A.mark A.simple A.sub A.around A.edge] at h

theorem loops_match (A : Holed K w L z a q) (B : Holed K' w' L' z' b q) (hs : Γ.IsSimpleDisjoint) (hh : ∀ i : Occurrence Γ, (occurrenceLoop i).trace ⊆ half)
    (hs' : Γ'.IsSimpleDisjoint) (hh' : ∀ i : Occurrence Γ', (occurrenceLoop i).trace ⊆ half)
    (h1 : LoopsThrough a (ring ‖q‖) (pt '' outside pWin L) (pull w Γ) Δ) (h2 : LoopsThrough b (ring ‖q‖) (pt '' outside pWin L') (pull w' Γ') Δ) :
    LoopMatching Γ Γ' (half \ pt '' K) (half \ pt '' K') (S w w' A.mem B.mem (annularChange ‖q‖ a b)) := by
  have m1 := matching_inverse (G := diskChart w A.mem) (half_match A hs hh) fun u _ => (diskChart w A.mem).apply_symm_apply u
  have m2 := matching_annularChange A.full A.inj h1 h2
  have m3 := matching_comp (F := atInfinity (annularChange ‖q‖ a b)) (G := rootChart w' B.mem) m2 (half_match B hs' hh')
  exact matching_comp (F := diskChart w A.mem) (G := rootChart w' B.mem ∘ atInfinity (annularChange ‖q‖ a b)) m1 m3

theorem in_half (hh : ∀ i : Occurrence Γ, (occurrenceLoop i).trace ⊆ half) (i : Occurrence Γ) :
    flat (occurrenceLoop i).trace ⊆ closedH \ K ↔ (occurrenceLoop i).trace ⊆ half \ pt '' K := by
  rw [flat_outside_iff]
  exact ⟨fun h z hz => ⟨hh i hz, (h hz).2⟩, fun h z hz => ⟨subset_closure (h hz).1, (h hz).2⟩⟩

/-- No loop crosses the edge of the hole. -/
theorem clear_of (A : Holed K w L z a q) (hs : Γ.IsSimpleDisjoint) (hh : ∀ i : Occurrence Γ, (occurrenceLoop i).trace ⊆ half)
    (hL : ∃ i : Occurrence (pull w Γ), occurrenceLoop i = L) : Clear Γ K := by
  intro i
  obtain ⟨i₀, rfl⟩ := hL
  obtain ⟨e, he, -⟩ := P1008.pull_equiv A.mem hs hh
  have ht : (occurrenceLoop i).trace = rootChart w A.mem '' (occurrenceLoop (e.symm i)).trace := by rw [← he, e.apply_symm_apply]
  have hole := rootChart_hole A.compact A.up A.mark A.simple A.sub A.around A.edge
  have key : ∀ u, rootChart w A.mem u ∈ pt '' K ↔ u ∉ outer (occurrenceLoop i₀) := fun u => by
    have := congrArg (u ∈ ·) hole
    exact Iff.of_eq this
  have hin : (occurrenceLoop (e.symm i)).trace ⊆ (outer (occurrenceLoop i₀))ᶜ → flat (occurrenceLoop i).trace ⊆ K := fun h u hu => by
    have hu' : pt u ∈ (occurrenceLoop i).trace := hu
    rw [ht] at hu'
    obtain ⟨v, hv, hvu⟩ := hu'
    have := (key v).2 (h hv)
    rw [hvu, pt_mem_image] at this
    exact this
  rcases loop_side (P1008.pull_geometry A.mem hs hh).1 i₀ (e.symm i) with h | h | h
  · refine Or.inl ((in_half hh i).2 fun u hu => ⟨hh i hu, ?_⟩)
    rw [ht] at hu
    obtain ⟨v, hv, rfl⟩ := hu
    exact fun hk => (key v).1 hk (h hv)
  · refine Or.inr (hin ?_)
    rw [h]
    exact fun u hu ho => connectedComponentIn_subset _ _ ho hu
  · exact Or.inr (hin fun u hu ho => h hu (Or.inr ho))

theorem root_up (A : Holed K w L z a q) : ‖z‖ < 1 ∧ z ∈ flat L.trace := by
  have hz : z ∈ flat L.trace := by
    rw [← A.full.edge, ← A.full.toRingChart.root]
    exact mem_image_of_mem a (by show ‖(1 : ℂ)‖ = 1; simp)
  obtain ⟨u, hu, he⟩ := A.sub hz
  rw [OnePoint.coe_injective he, P615.points_ringWin] at hu
  exact ⟨hu.2, hz⟩

/-- The roots correspond. -/
theorem root_match (A : Holed K w L z a q) (B : Holed K' w' L' z' b q) :
    Tendsto (localCoord (S w w' A.mem B.mem (annularChange ‖q‖ a b))) (𝓝[closedH \ K] (rootH w z)) (𝓝 (rootH w' z')) := by
  obtain ⟨hz, hzL⟩ := root_up A
  obtain ⟨hz', -⟩ := root_up B
  have hH : IsOpen H := QuantumZipper.isOpen_H
  have hξ := rootH_mem A.mem hz
  have hn : 𝓝[closedH \ K] (rootH w z) ≤ 𝓝[H \ K] (rootH w z) := by
    refine le_inf inf_le_left (le_principal_iff.2 ?_)
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (hH.mem_nhds hξ)] with u h1 h2
    exact ⟨h2, h1.2⟩
  refine Tendsto.mono_left ?_ hn
  have hT1 : annularChange ‖q‖ a b z = z' := by
    rw [← A.full.toRingChart.root, annularChange_apply A.inj ⟨by simpa using A.full.radius.2.le, by simp⟩, B.full.toRingChart.root]
  have hD : Tendsto (P1007.diskCoord w) (𝓝[H \ K] (rootH w z)) (𝓝[diskOutside L ∪ flat L.trace] z) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have hc := ((P1007.conf_diskCoord A.mem).diff.differentiableAt (by
        have hpH : points hWin = H := Lib.N4_1.points_hWin
        rw [hpH]; exact hH.mem_nhds hξ)).continuousAt.tendsto
      rw [P1007.diskCoord_rootH A.mem (P1007.mem_disk.2 hz)] at hc
      exact hc.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with u hu
      exact Or.inl (outside_sub_diskOutside L (S_open A B hu).1)
  have hTc := (T_cont A B z (Or.inr hzL)).tendsto
  rw [hT1] at hTc
  have hR : Tendsto (rootH w') (𝓝 z') (𝓝 (rootH w' z')) :=
    (P603.rootH_deriv (P603.den_ne B.mem hz')).differentiableAt.continuousAt
  refine (hR.comp (hTc.comp hD)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u hu using (S_open A B hu).2.2.symm

theorem dmatch (A : Holed K w L z a q) (B : Holed K' w' L' z' b q) (Q : Rooted x.1 w s) (Q' : Rooted y.1 w' s)
    (hl : ∀ t, len 2 t x.1 = len 2 t y.1) (he : rimFields a q (discView w x).1 = rimFields b q (discView w' y).1)
    (hs : x.2.IsSimpleDisjoint) (hh : ∀ i : Occurrence x.2, (occurrenceLoop i).trace ⊆ half)
    (hs' : y.2.IsSimpleDisjoint) (hh' : ∀ i : Occurrence y.2, (occurrenceLoop i).trace ⊆ half)
    (h1 : LoopsThrough a (ring ‖q‖) (pt '' outside pWin L) (discView w x).2 Δ) (h2 : LoopsThrough b (ring ‖q‖) (pt '' outside pWin L') (discView w' y).2 Δ)
    (hL : ∃ i : Occurrence (discView w x).2, occurrenceLoop i = L) (hL' : ∃ i : Occurrence (discView w' y).2, occurrenceLoop i = L') :
    DMatch x y K K' (rootH w z) (rootH w' z') (localCoord (S w w' A.mem B.mem (annularChange ‖q‖ a b))) := by
  refine ⟨outside_match A B Q Q' hl he, ?_, ⟨clear_of A hs hh hL, clear_of B hs' hh' hL'⟩, root_match A B,
    Or.inl ⟨rootH_mem A.mem (root_up A).1, rootH_mem B.mem (root_up B).1⟩⟩
  have hpole := S_pole A.mem B.mem (end_map Q Q' (T_labels A B Q Q' he) hl)
  obtain ⟨e, hE⟩ := loops_match A B hs hh hs' hh' h1 h2
  refine ⟨(Equiv.subtypeEquivRight (in_half hh)).trans (e.trans (Equiv.subtypeEquivRight (in_half hh')).symm), fun i => ?_⟩
  have h3 := hE ⟨i.1, (in_half hh i.1).1 i.2⟩
  change flat (occurrenceLoop (e ⟨i.1, (in_half hh i.1).1 i.2⟩).1).trace = _
  rw [h3]
  have hp : ∀ u ∈ flat (occurrenceLoop i.1).trace, pt (localCoord (S w w' A.mem B.mem (annularChange ‖q‖ a b)) u) = S w w' A.mem B.mem (annularChange ‖q‖ a b) (pt u) :=
    fun u hu => pt_local_of_bij (S_bij A B) hpole (i.2 hu)
  ext v
  constructor
  · rintro ⟨t, ht, htv⟩
    obtain ⟨u, -, rfl⟩ := hh i.1 ht
    exact ⟨u, ht, OnePoint.coe_injective ((hp u ht).trans htv)⟩
  · rintro ⟨u, hu, rfl⟩
    exact ⟨pt u, hu, (hp u hu).symm⟩

end CriticalFK.P1055
#print axioms CriticalFK.P1055.dmatch
