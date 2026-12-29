import CriticalFK.P25Det

/-! P25: existence of the two-valued sets, and the four cases of the paper. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace IGBlueprint
open scoped ENNReal Classical
namespace CriticalFK.P25
open S10

theorem std_ni {x : ℝ × ℝ} {s σ : ℝ} (h : Fits x s σ) :
    ∀ᵐ c ∂(std x s σ).law, NI H ((std x s σ).reg c) := by
  show ∀ᵐ c ∂ln (wl x s σ) (wr x s σ), _
  filter_upwards [kd_reg h.wl h.wr, ln_good h.wl h.wr] with c h1 h2
  have e : (std x s σ).reg c = H \ c.finiteTrace := h1
  rw [e]; exact ni_chord h2

theorem triv_reg (x : ℝ × ℝ) (c : Curve) : (Pm.triv x).reg c = H := by
  refine Subset.antisymm (iUnion_subset fun i => iUnion_subset fun _ => gd_id.V_sub) ?_
  refine fun z hz => mem_iUnion.2 ⟨(Side.left, 0), mem_iUnion.2 ⟨?_, ?_⟩⟩
  · show c ∈ (if ((Side.left, 0) : Ix) = (Side.left, 0) then univ else ∅ : Set Curve)
    rw [ite_eq_left rfl]; exact mem_univ _
  · show z ∈ V id
    rw [V_id]; exact hz

theorem Pm.St_ni {p : Pm} {t : Ty} (h : p.Vt t) : ∀ᵐ c ∂(p.St t).law, NI H ((p.St t).reg c) := by
  unfold Pm.St
  split_ifs with hl
  · exact ae_of_all _ fun c => by rw [triv_reg]; exact ni_self H
  · exact std_ni (Pm.fits h hl)

/-- The types of the standard tree. -/
def ty0 (p : Pm) : Nd → Ty
  | [] => ⟨.P, 0⟩
  | i :: ν => p.nx (ty0 p ν) i.1

/-- The standard tree. -/
def T0 (p : Pm) : Tr := ⟨fun ν => p.St (ty0 p ν), (0, 0)⟩

theorem ty0_vt (p : Pm) : ∀ ν, p.Vt (ty0 p ν)
  | [] => ⟨⟨by have := p.ha; show -p.a ≤ 0; linarith, p.hb.le⟩, fun h => absurd rfl h⟩
  | _ :: ν => (ty0_vt p ν).nx _

theorem T0_vl (p : Pm) : ∀ ν, (T0 p).vl ν = p.yl (ty0 p ν)
  | [] => rfl
  | i :: ν => Pm.St_lr (ty0 p ν) i

theorem T0_ok (p : Pm) : (T0 p).Ok (max p.a p.b) := fun ν => by
  rw [T0_vl]; exact Pm.St_ok (ty0_vt p ν)

theorem T0_typed (p : Pm) : Typed (T0 p) p (ty0 p) :=
  ⟨fun _ _ => rfl, fun ν _ => ty0_vt p ν, fun _ _ _ => rfl, fun ν _ => T0_vl p ν⟩

/-- The random set of the standard tree. -/
theorem T0_rgn (p : Pm) : Rgn (T0 p).P p.a p.b ((T0 p).rg (Typed.Nf p (ty0 p)))
    ((T0 p).vf (Typed.Nf p (ty0 p))) :=
  (T0_typed p).rgn (T0_ok p) rfl fun ν => Pm.St_ni (ty0_vt p ν)

theorem gap_eq : heightGap = lm4 := rfl

/-- **Existence of the two-valued sets.** -/
theorem exists_twoValuedMap (U : Window) (hU : BoundedDisk U) (c a b : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hab : 2 * heightGap ≤ a + b) :
    ∃ F : Fld U → Layer, TwoValuedMap U c a b F := by
  obtain ⟨φ, hφ⟩ := exists_chart hU
  let p : Pm := ⟨a, b, ha, hb, hab⟩
  have := (T0_ok p).prob
  exact (T0_rgn p).exists_map hφ hU ha hb c

/-- The four cases of the paper. -/
theorem four_cases (U : Window) (hU : BoundedDisk U) (c a b : ℝ) (h : IsPaperPair a b) :
    ∃ F : Fld U → Layer,
      TwoValuedMap U (c * heightGap) (a * heightGap) (b * heightGap) F ∧
      ∀ᵐ h ∂gffLaw U (fun _ => c * heightGap), ∀ n, CellIndex U (F h) n →
        (F h).label n = (c - a) * heightGap ∨ (F h).label n = (c + b) * heightGap := by
  have hg : 0 < heightGap := lm4_pos
  have h1 : 0 < a ∧ 0 < b ∧ 2 ≤ a + b := by
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num
  obtain ⟨F, hF⟩ := exists_twoValuedMap U hU (c * heightGap) (a * heightGap) (b * heightGap)
    (mul_pos h1.1 hg) (mul_pos h1.2.1 hg) (by nlinarith [h1.2.2])
  refine ⟨F, hF, ?_⟩
  have hm : Measurable fun h : Fld U => (h, F h) := measurable_id.prodMk hF.1
  filter_upwards [ae_of_ae_map hm.aemeasurable hF.2.2.2.1] with h hh n hn
  rcases hh.2.2.2 n hn with h2 | h2
  · left; rw [h2]; ring
  · right; rw [h2]; ring

end CriticalFK.P25
