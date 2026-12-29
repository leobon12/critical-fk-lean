import CriticalFK.P1899Plan
import CriticalFK.P1995Plan
import CriticalFK.P2067Defs
import CriticalFK.P887Same

/-! P2030: a stronger link for `P1899.Gap5`. `P1899.Linked` compares the real fields only on the disk of radius 4, and trees see of a rim only the total lengths of its arcs below
the first m callers. So the lengths along a rim outside of the disk are free, and a cut of such a ring has no common mark with a density in both surfaces. New in `TiedLink`, and free in `P1899.linked_family`:
* `rooted`: the link of the proved twins (`P1995.RootedLink`), for the disk of radius 4 and `innerWindow`;
* `rings`: the rings around the first m addresses are the same curves with the same fractions of length (`SameRings`).
`TiedGap5` is the text of `P1899.Gap5` over this link. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2030
open S15 I01 P701 P557 P598 P1899
open P1602 hiding Full SliceAlike SharedSlices PooledShells

/-- The rings around the first m addresses are the same curves, passed with the same fractions of their lengths (`P2067.ringPath`: from the point where the ring is touched, in the direction of the slices). -/
def SameRings (c : GridCode) (m : ℕ) (v v' : SurfaceInput) : Prop :=
  ∃ D D' V V', P2067.Toured v D V ∧ P2067.Toured v' D' V' ∧ shellSphere c D'.2 = D.2 ∧
    ∀ d, Encodable.encode d < m → (d = [] ∨ ∃ p, nodeAt v d = some p ∧ p.2.1 = true) →
      ∀ s ∈ Icc (0 : ℝ) 1, shellSphere c (P2067.ringPath v' D' V' d s) = P2067.ringPath v D V d s

/-- `P1899.Linked` with the link of the twins and with the rings. -/
structure TiedLink (c : GridCode) (i : ℕ) (S : Finset ℂ) (ρ : ℝ) (m : ℕ) (v v' : FieldInput) : Prop where
  link : Linked c i m v v'
  rooted : P1995.RootedLink (ratio i) (shellShift c) (size c) (disk 4) innerWindow S ρ m v v'
  rings : SameRings c m v.1 v'.1

/-- **`P1899.Gap5` over tied links.** The sets E m do not depend on the balls. -/
def TiedGap5 : Prop := ForShells fun c i _ _ _ _ x y _ _ =>
  ∀ (e : LocalChartType) (G : Set (_ × MosaicMarks)), (G.Nonempty → P1629.Normal e.1) → MeasurableSet G → (∀ p ∈ G, Good .marks x (shellBandOf c) (points (shellInner c)) e p) →
    ∃ E : ℕ → Set (_ × MosaicMarks), (∀ m, MeasurableSet (E m) ∧ E m ⊆ G) ∧ (∀ᵐ p ∂x.primary.law.prod mosaicMarkLaw, p ∈ G → ∃ m, p ∈ E m) ∧
      ∀ (S : Finset ℂ) (ρ : ℝ), Off S ρ → ∀ m Γ, P1622.Couples (surfaceLaw .marks x) (surfaceLaw .marks y) Γ → (∀ᵐ r ∂Γ, TiedLink c i S ρ m (fieldInput x r.1) (fieldInput y r.2)) →
        ∃ Λ, P1622.Couples (ptLaw x) (ptLaw y) Λ ∧ Λ.map P1622.samples ≪ Γ ∧
          Γ.restrict {r | mosaicMarkLaw {u | (r.1.1,u) ∈ E m} ≠ 0} ≪ Λ.map P1622.samples ∧
          ∀ᵐ q ∂Λ, ∃ e', P1629.Normal e'.1 ∧ OneChart c x y e' (ptChart q.1,ptChart q.2) ∧ Below m x e'.1 (ptChart q.1)

/-- The old text is stronger. -/
theorem tied_of_old (h : P1899.Gap5) : TiedGap5 := by
  intro Ω Ω' _ _ _ _ x y T T' F F' L N hx hy s ex hv c i hc hl hs e G he hG hg
  obtain ⟨E,e1,e2,e3⟩ := h Ω Ω' x y T T' F F' L N hx hy s ex hv c i hc hl hs e G he hG hg
  exact ⟨E,e1,e2,fun S ρ _ m Γ hΓ hR => e3 m Γ hΓ (hR.mono fun _ h => h.link)⟩

/-! ### Windows -/

theorem size_ne (c : GridCode) : size c ≠ 0 := Complex.ofReal_ne_zero.2 (radius_pos c).ne'

theorem seen_inner (c : GridCode) : P1998.seen (shellShift c) (size c) innerWindow = shellInner c := by
  have hr := radius_pos c
  apply TopologicalSpace.Opens.ext
  ext w
  have e : ‖(size c)⁻¹ * (w - shellShift c) - 10‖ = (ringAt c).radius⁻¹ * ‖w - (ringAt c).center‖ := by
    have h1 : (size c)⁻¹ * (w - shellShift c) - 10 = (size c)⁻¹ * (w - (ringAt c).center) := by
      have h2 : shellShift c = (ringAt c).center - size c * 10 := rfl
      have := size_ne c
      rw [h2]; field_simp; ring
    rw [h1, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hr.le]
  change (9/16 < ‖(size c)⁻¹ * (w - shellShift c) - 10‖ ∧ ‖(size c)⁻¹ * (w - shellShift c) - 10‖ < 23/8) ↔
    (9/16 * (ringAt c).radius < ‖w - (ringAt c).center‖ ∧ ‖w - (ringAt c).center‖ < 23/8 * (ringAt c).radius)
  rw [e, inv_mul_eq_div, lt_div_iff₀ hr, div_lt_iff₀ hr]

theorem inner_inside : Inside innerWindow (disk 4) := by
  refine ⟨inner_compact,fun w hw => ?_⟩
  change dist w 10 < 4
  rw [dist_eq_norm]
  linarith [(inner_closure hw).2]

theorem band_inner : protoBand ⊆ points innerWindow := by
  intro w hw
  have h : 5/8 ≤ dist w 10 ∧ dist w 10 ≤ 11/4 := hw
  rw [dist_eq_norm] at h
  exact ⟨by linarith [h.1],by linarith [h.2]⟩

end CriticalFK.P2030
#print axioms CriticalFK.P2030.tied_of_old
