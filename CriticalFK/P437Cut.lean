import CriticalFK.S41DefsWeld
import CriticalFK.P437Orbit
import MoT.S13R3M
import MoT.S13R1G

/-! P437, part 5: the two sides of a cut do not depend on the chart, and are Borel functions of a simple chord. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.S05M5
open CriticalFK.S41 (Cut)
open MoT.S13R3 (GC meas_GC Two)
open scoped NNReal ENNReal Real Classical

namespace CriticalFK.P437

abbrev D1 : Type := Dec hWin 1

/-- A cut as a decorated field. -/
def uu (p : Cut) : D1 := (p.1, fun _ => p.2)
theorem meas_uu : Measurable uu := measurable_fst.prodMk (measurable_pi_iff.2 fun _ => measurable_snd)
def vv (d : D1) : Cut := (d.1, d.2 0)
theorem meas_vv : Measurable vv := measurable_fst.prodMk ((measurable_pi_apply 0).comp measurable_snd)
theorem uu_vv (d : D1) : uu (vv d) = d := Prod.ext rfl (funext fun i => by rw [Subsingleton.elim i 0]; rfl)
theorem surface_eq (p : Cut) : Cut.surface 2 p = DBead.mk 2 (uu p) := rfl

/-- The two sides. -/
def sd (d : D1) : Chain (Bead 2) × Chain (Bead 2) := (sector 2 0 (RawChain.single d), sector 2 1 (RawChain.single d))
theorem sides_eq (p : Cut) : Cut.sides 2 p = sd (uu p) := rfl

theorem gc_act {d : D1} (h : d.2 0 ∈ GC) (x : ℝ) : (act 2 x d).2 0 ∈ GC := by
  have hx := inv_pos.2 (Real.exp_pos x)
  have e : (act 2 x d).2 0 = (d.2 0).map (dilation (Real.exp x)⁻¹) := by
    show (d.2 0).map (atInfinity (mulChart ((Real.exp x : ℝ) : ℂ)⁻¹)) = _
    congr 1; unfold dilation mulChart; rw [Complex.ofReal_inv]
  rw [e]
  exact ⟨Lib.N6_5.simple_map_dilation h.1 hx, Lib.N6_5.halfChord_map_dilation h.2 hx⟩

theorem goodW {c : Fin 1 → Curve} (h : c 0 ∈ GC) (i : Fin 2) : S13C0.GoodWalls (walls i c) :=
  S13C0.goodWalls_chord h.1 (fun s => S13C1.outwards h s) i

/-- **The sides do not depend on the chart.** -/
theorem sd_act {d : D1} (h : d.2 0 ∈ GC) (x : ℝ) : sd (act 2 x d) = sd d := by
  have hs : ∀ d : D1, beads 2 (RawChain.single d) = Chain.mk (RawChain.single (DBead.mk 2 d)) := fun d => by
    unfold beads; congr 1; funext n; unfold RawChain.map RawChain.single; split_ifs <;> rfl
  have hb : beads 2 (RawChain.single (act 2 x d)) = beads 2 (RawChain.single d) := by rw [hs, hs, mk_act]
  have hg : ∀ {d : D1}, d.2 0 ∈ GC → ∀ (i : Fin 2) (j : ℕ) l h c, RawChain.single d j = some (l, h, c) → S13C0.GoodWalls (walls i c) :=
    fun {d} hd i j l h c e => by
      obtain ⟨-, rfl⟩ := S13C0.single_eq e
      exact goodW hd i
  have k := fun i : Fin 2 => S13R1.sector_congr hb (S13C0.labelled_single _) (S13C0.labelled_single _) i (hg (gc_act h x) i) (hg h i)
  exact Prod.ext (k 0) (k 1)

/-- **Borel**: a Borel function of the sides is a Borel function of the cut, on simple chords. -/
theorem exists_code {T₂ : Chain (Bead 2) × Chain (Bead 2) → Two} (hT : Measurable T₂) :
    ∃ T : D1 → Two, Measurable T ∧ ∀ d : D1, d.2 0 ∈ GC → T d = T₂ (sd d) := by
  let G : Set (Fin 1 → Curve) := {c | c 0 ∈ GC}
  have hG : MeasurableSet G := (measurable_pi_apply 0) meas_GC
  have hGD : MeasurableSet {d : D1 | d.2 ∈ G} := measurable_snd hG
  have h1 := fun i => S13C2.measurable_sector 2 hG (fun c hc i => goodW hc i) i
  have h4 : ∀ z : {d : D1 // d.2 ∈ G}, S13C0.Labelled (RawChain.single z.1) ∧ ∀ j l h c, RawChain.single z.1 j = some (l, h, c) → c ∈ G :=
    fun z => by
      refine ⟨S13C0.labelled_single _, fun j l h c e => ?_⟩
      obtain ⟨-, e'⟩ := S13C0.single_eq e
      have := z.2; rw [e'] at this; exact this
  have h5 : Measurable fun z : {d : D1 // d.2 ∈ G} => (⟨RawChain.single z.1, h4 z⟩ :
      {r : RawChain D1 // S13C0.Labelled r ∧ ∀ j l h c, r j = some (l, h, c) → c ∈ G}) :=
    (RawChain.measurable_single.comp measurable_subtype_coe).subtype_mk
  have h6 : Measurable fun z : {d : D1 // d.2 ∈ G} => T₂ (sd z.1) := hT.comp (((h1 0).comp h5).prodMk ((h1 1).comp h5))
  have : Nonempty Two := ⟨(fun _ => none, fun _ => none)⟩
  obtain ⟨T, hT, e⟩ := (MeasurableEmbedding.subtype_coe hGD).exists_measurable_extend h6 fun _ => this
  exact ⟨T, hT, fun d hd => congrFun e ⟨d, hd⟩⟩

end CriticalFK.P437
