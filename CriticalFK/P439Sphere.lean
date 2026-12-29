import CriticalFK.P439Match
import MoT.S12E2

/-! P439, part 7: the map `φ` of an `S41.OutsideMatch` on the closed half-plane of the sphere, off the closure of the hole. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint MoT Bornology
open CriticalFK.S41
open scoped ENNReal Classical

namespace CriticalFK.P439

variable {h h' : HField} {K K' : Set ℂ} {φ : ℂ → ℂ} {s : Side}

theorem closed_closedH : IsClosed closedH := isClosed_le continuous_const Complex.continuous_im

theorem pt_closed {z : ℂ} : pt z ∈ closure half ↔ z ∈ closedH := by
  constructor
  · intro hz
    rcases Lib.N53_1Fin.closure_half_cases hz with h1 | h1 | ⟨x, h1⟩
    · exact le_of_lt (show 0 < z.im from S13C0.pt_mem.1 h1)
    · exact absurd h1 (OnePoint.coe_ne_infty z)
    · rw [OnePoint.coe_injective h1]; show (0 : ℝ) ≤ ((x : ℝ) : ℂ).im; rw [Complex.ofReal_im]
  · intro hz
    rcases (show 0 ≤ z.im from hz).eq_or_lt with h1 | h1
    · have e : z = (z.re : ℂ) := Complex.ext rfl (by simp [← h1])
      rw [e]; exact Lib.N9_8.realPt_mem_closure_half _
    · exact subset_closure (S13C0.pt_mem.2 h1)

/-- The hole in the sphere, with `∞` if it is not bounded. -/
def hole (K : Set ℂ) : Set Sph := closure (pt '' (K ∩ closedH))

theorem mem_hole (hK : IsClosed K) {z : ℂ} : pt z ∈ hole K ↔ z ∈ K ∧ z ∈ closedH := by
  have h1 := (OnePoint.isOpenEmbedding_coe (X := ℂ)).isInducing.closure_eq_preimage_closure_image (K ∩ closedH)
  rw [(hK.inter closed_closedH).closure_eq] at h1
  exact (Set.ext_iff.1 h1 z).symm

theorem hole_sub (K : Set ℂ) : hole K ⊆ closure half := by
  refine closure_minimal ?_ isClosed_closure
  rintro _ ⟨z, hz, rfl⟩; exact pt_closed.2 hz.2

theorem pole_hole (hK : IsClosed K) : pole ∉ hole K ↔ ∃ R, ∀ z ∈ K, z ∈ closedH → ‖z‖ ≤ R := by
  have hcl := hK.inter closed_closedH
  constructor
  · intro hp
    have e : pt '' (K ∩ closedH) = hole K := by
      refine Subset.antisymm subset_closure fun w hw => ?_
      induction w using OnePoint.rec with
      | infty => exact absurd hw hp
      | coe z => exact ⟨z, (mem_hole hK).1 hw, rfl⟩
    have h1 : IsClosed (pt '' (K ∩ closedH)) := e ▸ isClosed_closure
    obtain ⟨R, hR⟩ := (OnePoint.isClosed_image_coe.1 h1).2.isBounded.exists_norm_le
    exact ⟨R, fun z h1 h2 => hR z ⟨h1, h2⟩⟩
  · rintro ⟨R, hR⟩ hp
    have hb : IsCompact (K ∩ closedH) :=
      Metric.isCompact_of_isClosed_isBounded hcl (isBounded_iff_forall_norm_le.2 ⟨R, fun z hz => hR z hz.1 hz.2⟩)
    have h1 : IsClosed (pt '' (K ∩ closedH)) := OnePoint.isClosed_image_coe.2 ⟨hcl, hb⟩
    rw [hole, h1.closure_eq] at hp
    obtain ⟨z, -, e⟩ := hp
    exact OnePoint.coe_ne_infty z e

theorem atInf_pt (φ : ℂ → ℂ) (z : ℂ) : atInfinity φ (pt z) = pt (φ z) := rfl
theorem atInf_pole (φ : ℂ → ℂ) : atInfinity φ pole = pole := rfl

section
variable (M : OutsideMatch h h' K K' φ) (f : Fine h) (f' : Fine h')
include M

theorem off_hole {z : ℂ} : pt z ∈ closure half \ hole K ↔ z ∈ closedH \ K := by
  rw [Set.mem_sdiff, pt_closed, mem_hole M.closed.1]
  exact ⟨fun h => ⟨h.1, fun h' => h.2 ⟨h', h.1⟩⟩, fun h => ⟨h.1, fun h' => h.2 h'.1⟩⟩

theorem off_hole' {z : ℂ} : pt z ∈ closure half \ hole K' ↔ z ∈ closedH \ K' := by
  rw [Set.mem_sdiff, pt_closed, mem_hole M.closed.2]
  exact ⟨fun h => ⟨h.1, fun h' => h.2 ⟨h', h.1⟩⟩, fun h => ⟨h.1, fun h' => h.2 h'.1⟩⟩

include f f'

theorem pole_to (hp : pole ∉ hole K) : pole ∉ hole K' := by
  obtain ⟨R, hR⟩ := (pole_hole M.closed.1).1 hp
  exact (pole_hole M.closed.2).2 (at_end M f f' hR).2

theorem pole_iff : pole ∈ hole K ↔ pole ∈ hole K' :=
  not_iff_not.1 ⟨pole_to M f f', pole_to (symm M f f') f' f⟩

theorem cap_maps : MapsTo (atInfinity φ) (closure half \ hole K) (closure half \ hole K') := by
  intro w hw
  induction w using OnePoint.rec with
  | infty => exact ⟨Lib.N1_1.pole_mem_closure_half, pole_to M f f' hw.2⟩
  | coe z => exact (off_hole' M).2 (M.bij.mapsTo ((off_hole M).1 hw))

omit f f' in
theorem cap_left {φ' : ℂ → ℂ} (hl : LeftInvOn φ' φ (closedH \ K)) :
    LeftInvOn (atInfinity φ') (atInfinity φ) (closure half \ hole K) := by
  intro w hw
  induction w using OnePoint.rec with
  | infty => rfl
  | coe z => exact congrArg pt (hl ((off_hole M).1 hw))

omit f f' in
theorem cap_half : MapsTo (atInfinity φ) (half \ hole K) half := by
  rintro _ ⟨⟨z, hz, rfl⟩, hn⟩
  exact ⟨φ z, M.conf.2 ⟨hz, ((off_hole M).1 ⟨subset_closure ⟨z, hz, rfl⟩, hn⟩).2⟩, rfl⟩

theorem cap_cont : ContinuousOn (atInfinity φ) (closure half \ hole K) := by
  intro w hw
  induction w using OnePoint.rec with
  | infty =>
    obtain ⟨R, hR⟩ := (pole_hole M.closed.1).1 hw.2
    have hl := (at_end M f f' hR).1
    rw [← continuousWithinAt_sdiff_self]
    show Tendsto _ (𝓝[(closure half \ hole K) \ {pole}] pole) (𝓝 pole)
    have e : 𝓝[(closure half \ hole K) \ {pole}] pole ≤ map pt (cobounded ℂ ⊓ 𝓟 closedH) := by
      have h1 : (closure half \ hole K) \ {pole} ⊆ pt '' closedH ∩ {pole}ᶜ := by
        rintro u ⟨⟨h2, -⟩, h3⟩
        induction u using OnePoint.rec with
        | infty => exact absurd rfl h3
        | coe z => exact ⟨⟨z, pt_closed.1 h2, rfl⟩, h3⟩
      refine (nhdsWithin_mono _ h1).trans ?_
      rw [inter_comm, nhdsWithin_inter', show 𝓝[{pole}ᶜ] pole = map pt (coclosedCompact ℂ) from OnePoint.nhdsNE_infty_eq,
        coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact, ← map_principal]
      exact (map_inf OnePoint.coe_injective).ge
    refine Tendsto.mono_left ?_ e
    rw [tendsto_map'_iff]
    show Tendsto (fun z => pt (φ z)) _ _
    have h3 : Tendsto φ (cobounded ℂ ⊓ 𝓟 closedH) (coclosedCompact ℂ) := by
      rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]; exact hl
    exact OnePoint.tendsto_coe_infty.comp h3
  | coe z =>
    have hz := (off_hole M).1 hw
    have hO : IsOpen (range (pt : ℂ → Sph)) := OnePoint.isOpen_range_coe
    have h1 : 𝓝[closure half \ hole K] (pt z) = map pt (𝓝[closedH \ K] z) := by
      have h2 : pt ⁻¹' (closure half \ hole K) = closedH \ K := by ext u; exact off_hole M
      have hE := (OnePoint.isOpenEmbedding_coe (X := ℂ)).isEmbedding
      rw [show map pt (𝓝[closedH \ K] z) = 𝓝[pt '' (closedH \ K)] (pt z) from hE.map_nhdsWithin_eq _ _, ← h2,
        image_preimage_eq_inter_range]
      exact (nhdsWithin_inter_of_mem' (mem_nhdsWithin_of_mem_nhds (hO.mem_nhds ⟨z, rfl⟩))).symm
    show Tendsto _ (𝓝[closure half \ hole K] (pt z)) _
    rw [h1, tendsto_map'_iff]
    exact (OnePoint.continuous_coe.tendsto _).comp (M.cont z hz)

omit M f f' in
theorem realPt_not_half (r : ℝ) : pt (r : ℂ) ∉ half := S12E2.real_not_half r

/-- Boundary points off the hole go to boundary points. -/
theorem cap_real {w : Sph} (hw : w ∈ closure half \ hole K) (hn : w ∉ half) : atInfinity φ w ∉ half := by
  induction w using OnePoint.rec with
  | infty => exact S12E2.pole_not_half
  | coe z =>
    have hz := (off_hole M).1 hw
    have h0 : z.im = 0 := by
      rcases (show 0 ≤ z.im from hz.1).eq_or_lt with h1 | h1
      · exact h1.symm
      · exact absurd (S13C0.pt_mem.2 h1) hn
    intro h1
    have h2 : 0 < (φ z).im := S13C0.pt_mem.1 h1
    rw [map_real M f f' hz h0] at h2; exact lt_irrefl _ h2

end

end CriticalFK.P439
