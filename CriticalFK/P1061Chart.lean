import CriticalFK.P986Fields
import CriticalFK.P39Trace
import CriticalFK.P201Window

/-! P1061, part 2: a random chart as a measurable random continuous map of the sphere (the plane is
folded to the closed half-plane first), images of compact sets, and the window of a random chart. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology TopologicalSpace IGBlueprint
open scoped ENNReal Classical
namespace CriticalFK.P1061
open CriticalFK.P25 CriticalFK.P609 CriticalFK.P986

/-! ## The fold -/

def foldC (z : ℂ) : ℂ := ⟨z.re, |z.im|⟩

theorem foldC_cont : Continuous foldC := by
  have h : foldC = fun z => (z.re : ℂ) + (|z.im| : ℝ) * Complex.I := by
    funext z; apply Complex.ext <;> simp [foldC]
  rw [h]
  fun_prop

theorem norm_foldC (z : ℂ) : ‖foldC z‖ = ‖z‖ := by
  rw [Complex.norm_def, Complex.norm_def]
  congr 1
  simp [foldC, Complex.normSq_apply]

/-- The fold of the sphere to the closed half-plane. -/
def fold : C(Sph, Sph) := ⟨OnePoint.map foldC, OnePoint.continuous_map foldC_cont (by
  rw [Filter.coclosedCompact_eq_cocompact]
  rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
  simp only [norm_foldC]
  exact tendsto_norm_cobounded_atTop)⟩

theorem fold_pt (z : ℂ) : fold (pt z) = pt (foldC z) := rfl

theorem fold_eq {x : Sph} (hx : x ∈ closure half) : fold x = x := by
  have h : closure half ⊆ {x : Sph | fold x = x} := by
    refine closure_minimal ?_ (isClosed_eq fold.continuous continuous_id)
    rintro _ ⟨z, hz, rfl⟩
    have h0 : (0 : ℝ) < z.im := hz
    show fold (pt z) = pt z
    rw [fold_pt]; congr 1
    exact Complex.ext rfl (abs_of_pos h0)
  exact h hx

theorem fold_mem (x : Sph) : fold x ∈ closure half := by
  induction x using OnePoint.rec with
  | infty => exact Lib.N1_1.pole_mem_closure_half
  | coe z =>
    have h : foldC z ∈ closure H := by
      have e : H = {w : ℂ | 0 < w.im} := rfl
      rw [e, Complex.closure_setOfPred_lt_im]
      exact abs_nonneg z.im
    exact image_closure_subset_closure_image OnePoint.continuous_coe ⟨_, h, rfl⟩

/-! ## The chart -/

variable {Ω : Type} [MeasurableSpace Ω]

/-- The chart after the fold. -/
def ext {f : SphereMap} (hf : Gd f) : C(Sph, Sph) :=
  ⟨fun x => f (fold x), hf.cont.comp_continuous fold.continuous fold_mem⟩

theorem ext_eq {f : SphereMap} (hf : Gd f) {x : Sph} (hx : x ∈ closure half) : ext hf x = f x :=
  congrArg f (fold_eq hx)

theorem ext_image {f : SphereMap} (hf : Gd f) {S : Set Sph} (hS : S ⊆ closure half) :
    ext hf '' S = f '' S := image_congr fun _ hx => ext_eq hf (hS hx)

theorem measurable_value {F : Ω → SphereMap} (hF : ∀ ω, Gd (F ω))
    (hm : ∀ z ∈ H, Measurable fun ω => localCoord (F ω) z) {x : Sph} (hx : x ∈ closure half) :
    Measurable fun ω => F ω x := by
  obtain ⟨u, hu, hl⟩ := mem_closure_iff_seq_limit.1 hx
  refine measurable_of_tendsto_metrizable (f := fun n ω => F ω (u n)) (fun n => ?_)
    (tendsto_pi_nhds.2 fun ω => ?_)
  · obtain ⟨z, hz, h⟩ := hu n
    have e : (fun ω => F ω (u n)) = fun ω => pt (localCoord (F ω) z) := by
      funext ω; rw [← h]; exact ((hF ω).coe hz).2
    rw [e]
    exact OnePoint.continuous_coe.measurable.comp (hm z hz)
  · exact ((hF ω).cont x hx).tendsto.comp (tendsto_nhdsWithin_iff.2
      ⟨hl, Eventually.of_forall fun n => subset_closure (hu n)⟩)

theorem measurable_ext {F : Ω → SphereMap} (hF : ∀ ω, Gd (F ω))
    (hm : ∀ z ∈ H, Measurable fun ω => localCoord (F ω) z) : Measurable fun ω => ext (hF ω) :=
  ContinuousMap.measurable_iff_eval.2 fun x => measurable_value hF hm (fold_mem x)

/-- The image of a compact set under a continuous map of the sphere. -/
def push (g : C(Sph, Sph)) (K : P39.TraceSpace) : P39.TraceSpace := K.map g g.continuous

theorem push_continuous : Continuous fun p : C(Sph, Sph) × P39.TraceSpace => push p.1 p.2 :=
  Continuous.nonemptyCompacts_map' (g := fun p : C(Sph, Sph) × P39.TraceSpace => p.1) continuous_snd
    (continuous_eval.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd))

theorem coe_push (g : C(Sph, Sph)) (K : P39.TraceSpace) : (push g K : Set Sph) = g '' K := rfl

/-- The closed half-plane. -/
def halfK : P39.TraceSpace := ⟨⟨closure half, isClosed_closure.isCompact⟩, ⟨pole, Lib.N1_1.pole_mem_closure_half⟩⟩

theorem push_half {f : SphereMap} (hf : Gd f) : (push (ext hf) halfK : Set Sph) = closure (f '' half) := by
  rw [coe_push, show (halfK : Set Sph) = closure half from rfl]
  rw [← ext_image hf subset_closure]
  exact image_closure_of_isCompact isClosed_closure.isCompact (ext hf).continuous.continuousOn

/-! ## The window -/

theorem TI_dsk {z : ℂ} (hz : z ∈ H) : TI (pt z) = pt (P460.dsk z) := by
  have h : TT' (pt (P460.dsk z)) = pt z := by
    rw [T_pt (P88.mem_disk.1 (P460.dsk_mem hz)), P460.toHalf_dsk hz]
  rw [← h]; exact TI.apply_symm_apply _

theorem win_open {f : SphereMap} (hf : Gd f) : IsOpen (P460.dsk '' V f) :=
  Disc.isOpen_image hf.V_open (P460.hdsk.1.mono hf.V_sub) (P460.hdsk.2.injOn.mono hf.V_sub)

/-- The window of a chart in the disk. -/
def Wn {f : SphereMap} (hf : Gd f) : Window := ⟨P460.dsk '' V f, win_open hf⟩

/-- The chart into the disk. -/
def cha {f : SphereMap} (hf : Gd f) (x : Sph) : Sph := TI (ext hf x)

theorem cha_cont {f : SphereMap} (hf : Gd f) : Continuous (cha hf) := TI.continuous.comp (ext hf).continuous

theorem cha_inj {f : SphereMap} (hf : Gd f) : InjOn (cha hf) (closure half) := fun x hx y hy e => by
  have h := TI.injective e
  rw [ext_eq hf hx, ext_eq hf hy] at h
  exact hf.inj hx hy h

theorem cha_half {f : SphereMap} (hf : Gd f) : cha hf '' half = pt '' points (Wn hf) := by
  show _ = pt '' (P460.dsk '' (localCoord f '' H))
  simp only [half, image_image]
  refine image_congr fun z hz => ?_
  show TI (ext hf (pt z)) = _
  rw [ext_eq hf (subset_closure ⟨z, hz, rfl⟩), (hf.coe hz).2, TI_dsk (hf.coe hz).1]

/-- A ball is in the window if it meets it and does not meet the image of the boundary. -/
theorem sub_iff {f : SphereMap} (hf : Gd f) (n : ℕ) : (P201.bl n : Set ℂ) ⊆ points (Wn hf) ↔
    (cha hf '' half ∩ pt '' (P201.bl n : Set ℂ)).Nonempty ∧
      ¬(cha hf '' (closure half \ half) ∩ pt '' (P201.bl n : Set ℂ)).Nonempty := by
  have hinj : Function.Injective pt := OnePoint.coe_injective
  have ho : IsOpen (cha hf '' half) := by
    rw [cha_half]; exact OnePoint.isOpenEmbedding_coe.isOpenMap _ (Wn hf).isOpen
  constructor
  · intro h
    have h1 : pt '' (P201.bl n : Set ℂ) ⊆ cha hf '' half := by rw [cha_half]; exact image_mono h
    refine ⟨⟨_, h1 ⟨_, P201.ctr_mem n, rfl⟩, _, P201.ctr_mem n, rfl⟩, ?_⟩
    rintro ⟨y, ⟨x, hx, rfl⟩, hy⟩
    obtain ⟨x', hx', e⟩ := h1 hy
    exact hx.2 (cha_inj hf (subset_closure hx') hx.1 e ▸ hx')
  · rintro ⟨⟨y, hy, hy'⟩, h2⟩
    have hc : IsPreconnected (pt '' (P201.bl n : Set ℂ)) :=
      (P201.bl_conn n).image _ OnePoint.continuous_coe.continuousOn
    have hk : IsClosed (cha hf '' closure half) :=
      (isClosed_closure.isCompact.image (cha_cont hf)).isClosed
    have h3 : pt '' (P201.bl n : Set ℂ) ⊆ cha hf '' half := by
      refine hc.subset_left_of_subset_union ho hk.isOpen_compl ?_ ?_ ⟨y, hy', hy⟩
      · exact disjoint_compl_right.mono_left (image_mono subset_closure)
      · intro p hp
        by_cases hq : p ∈ cha hf '' closure half
        · obtain ⟨x, hx, rfl⟩ := hq
          by_cases hh : x ∈ half
          · exact Or.inl ⟨x, hh, rfl⟩
          · exact (h2 ⟨_, ⟨x, ⟨hx, hh⟩, rfl⟩, hp⟩).elim
        · exact Or.inr hq
    rw [cha_half] at h3
    exact (image_subset_image_iff hinj).1 h3

theorem measurable_Wn {F : Ω → SphereMap} (hF : ∀ ω, Gd (F ω))
    (hm : ∀ z ∈ H, Measurable fun ω => localCoord (F ω) z) : Measurable fun ω => Wn (hF ω) := by
  refine P201.meas_win_iff fun n => ?_
  simp only [sub_iff]
  have ho : IsOpen (pt '' (P201.bl n : Set ℂ)) := OnePoint.isOpenEmbedding_coe.isOpenMap _ (P201.bl n).isOpen
  have hv (x : Sph) : Measurable fun ω => cha (hF ω) x :=
    TI.continuous.measurable.comp (ContinuousMap.measurable_iff_eval.1 (measurable_ext hF hm) x)
  have hh (S : Set Sph) : MeasurableSet {ω | (cha (hF ω) '' S ∩ pt '' (P201.bl n : Set ℂ)).Nonempty} :=
    Lib.N11_4.ChoiceMeas.hits_image (fun ω => (cha_cont (hF ω)).continuousOn) (fun x _ => hv x) _ ho
  exact (hh _).inter (hh _).compl

#print axioms measurable_Wn
#print axioms push_half
end CriticalFK.P1061
