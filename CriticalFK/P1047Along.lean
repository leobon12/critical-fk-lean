import CriticalFK.P436Arcs
import CriticalFK.P291Piece

/-! P1047, part 3: banks which run along a cut line, with the length of the line. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint MoT MoT.Anc MoT.S12E1
open IGBlueprint.Lib.N5_3Fin (shore)
open CriticalFK.S41 (Weldable2 bank)
open scoped ENNReal Classical

namespace CriticalFK.P1047

/-- The bank `t` of the field `k` in the chart `F` runs along the line of `y`
at the times `τ`, and its length is the length of the line. -/
structure Along (y : Weld) (F : SphereMap) (k : HField) (t : Side) (τ : ℝ → ℝ) : Prop where
  cont : ContinuousOn τ (Ioi 0)
  mono : StrictMonoOn τ (Ioi 0)
  maps : MapsTo τ (Ioi 0) (Ioo 0 1)
  run : ∀ r > 0, F (realPt (t.sign * r)) = y.c.run (τ r)
  len : ∀ B ⊆ Ioi (0 : ℝ), MeasurableSet B →
    bank 2 k t B = y.seam {z | ∃ r ∈ B, pt z = y.c.run (τ r)}

variable {y : Weld} {s : Side} {p : Piece}

theorem seam_set {F : SphereMap} {t : Side} {τ : ℝ → ℝ}
    (hr : ∀ r > 0, F (realPt (t.sign * r)) = y.c.run (τ r)) {B : Set ℝ} (hB : B ⊆ Ioi 0) :
    bankImage F t B = {z | ∃ r ∈ B, pt z = y.c.run (τ r)} := by
  ext z
  constructor
  · rintro ⟨_, ⟨_, ⟨r, hr', rfl⟩, rfl⟩, he⟩
    exact ⟨r, hr', he.symm.trans (hr r (hB hr'))⟩
  · rintro ⟨r, hr', he⟩
    exact ⟨_, ⟨_, ⟨r, hr', rfl⟩, rfl⟩, (hr r (hB hr')).trans he.symm⟩

/-- The inner bank of a listed piece. -/
theorem along_piece (hy : Weldable2 y) (hp : PieceOf y s p) :
    Along y p.F (chg 2 hWin (localCoord p.F) y.h) s.opp (p.u s.opp) := by
  obtain ⟨-, h0, h1, h2, h3, h4, h5, h6⟩ := piece_in hp
  refine ⟨h3, h4, fun r hr => ?_, h6, fun B hB hm => ?_⟩
  · have h : p.u s.opp r ∈ Ioo (p.a s.opp) (p.b s.opp) := h5 ▸ mem_image_of_mem _ hr
    exact ⟨h0.trans_lt h.1, h.2.trans_le h2⟩
  · rw [hy.inner s p hp B hB hm, seam_set h6 hB]

/-- The outer bank of a piece of a piece runs along the first line, too. -/
theorem along_outer {F : SphereMap} {k : HField} {t : Side} {τ : ℝ → ℝ}
    (H : Along y F k t τ) {c : Curve} {q : Piece} (hq : S13V.PieceOn c t q)
    (hk : P291.CG {0}ᶜ k) (hk' : P291.CG {0}ᶜ (chg 2 hWin (localCoord q.F) k)) :
    ∃ τ', Along y (F ∘ q.F) (chg 2 hWin (localCoord q.F) k) t τ' := by
  obtain ⟨G, hG, mG, cG, e⟩ := S13O.outer_ray hq
  refine ⟨τ ∘ G, H.cont.comp cG hG, H.mono.comp mG hG, H.maps.comp hG,
    fun r hr => ?_, fun B hB hm => ?_⟩
  · show F (q.F (realPt (t.sign * r))) = _
    rw [e r hr]
    exact H.run _ (hG r hr)
  · have hGB : G '' B ⊆ Ioi 0 := by
      rintro _ ⟨r, hr, rfl⟩
      exact hG r (hB hr)
    have hmG : MeasurableSet (G '' B) :=
      hm.image_of_continuousOn_injOn (cG.mono hB) (mG.injOn.mono hB)
    have he : outerImage q.F t B = (fun r => t.sign * r) '' (G '' B) := by
      ext v
      constructor
      · rintro ⟨r, hr, h⟩
        rw [e r (hB hr)] at h
        exact ⟨G r, mem_image_of_mem _ hr, S13O.realPt_inj h⟩
      · rintro ⟨_, ⟨r, hr, rfl⟩, rfl⟩
        exact ⟨r, hr, e r (hB hr)⟩
    rw [P291.outer_rule hq hk hk' hB hm, he, P291.lenM_two, Measure.smul_apply, smul_eq_mul,
      ← P291.bank_apply _ _ hGB hmG, H.len _ hGB hmG]
    congr 1
    ext z
    constructor
    · rintro ⟨_, ⟨r, hr, rfl⟩, h⟩; exact ⟨r, hr, h⟩
    · rintro ⟨r, hr, h⟩; exact ⟨_, ⟨r, hr, rfl⟩, h⟩

theorem Along.image_open {F : SphereMap} {k : HField} {t : Side} {τ : ℝ → ℝ}
    (H : Along y F k t τ) : IsOpen (τ '' Ioi 0) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨r, hr, rfl⟩
  have hr' : (0 : ℝ) < r := hr
  have h1 : τ (r / 2) < τ r := H.mono (half_pos hr') hr' (by linarith)
  have h2 : τ r < τ (2 * r) := H.mono hr' (show (0 : ℝ) < 2 * r by linarith) (by linarith)
  refine mem_of_superset (Ioo_mem_nhds h1 h2) ?_
  have hs : Icc (r / 2) (2 * r) ⊆ Ioi 0 := fun z hz => (half_pos hr').trans_le hz.1
  refine (intermediate_value_Ioo (by linarith) (H.cont.mono hs)).trans (image_mono ?_)
  exact fun z hz => hs ⟨hz.1.le, hz.2.le⟩

theorem contact_meas {F : SphereMap} {k : HField} {t : Side} {τ : ℝ → ℝ}
    (H : Along y F k t τ) (s : Side) :
    MeasurableSet {r | 0 < r ∧ y.c.run (τ r) ∈ shore s} := by
  have hc : ContinuousOn (fun r => y.c.run (τ r)) (Ioi 0) :=
    (Lib.N17_2Window.continuous_run y.c).comp_continuousOn H.cont
  obtain ⟨C, hC, he⟩ := continuousOn_iff_isClosed.1 hc _ (isClosed_closure : IsClosed (shore s))
  refine (congrArg MeasurableSet (Set.ext fun r : ℝ => ?_)).mp
    (hC.measurableSet.inter (measurableSet_Ioi (a := (0 : ℝ))))
  rw [← he]
  exact and_comm

/-- The times of a bank at which the line meets the other shore have no length. -/
theorem along_contact (hy : Weldable2 y) {F : SphereMap} {k : HField} {t : Side} {τ : ℝ → ℝ}
    (H : Along y F k t τ) (s : Side) :
    bank 2 k t {r | 0 < r ∧ y.c.run (τ r) ∈ shore s} = 0 := by
  rw [H.len _ (fun r hr => hr.1) (contact_meas H s)]
  refine measure_mono_null ?_ hy.contact_seam
  rintro z ⟨r, hr, he⟩
  rcases Lib.N5_3Fin.shore_cases hr.2 with h | ⟨a, -, h⟩
  · exact absurd (he.trans h) (OnePoint.coe_ne_infty z)
  · show z.im = 0
    rw [OnePoint.coe_injective (he.trans h), Complex.ofReal_im]

end CriticalFK.P1047
