import CriticalFK.P2263Reach
import CriticalFK.P2263Inner
import CriticalFK.P2263Outer
import CriticalFK.P2263End
import CriticalFK.P2181Plan

/-! P2263: **`P2181.Gap3`: long contacts.** The labels which a slice of a ring creates are, on every caller below, finitely many arcs, each empty or long (`slice_seen`); a later passage or a
remaining cell reads long arcs of them (`slice_long`); so every limit of common slots is a limit of common places (`broad_of`). -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P2263
open I01 S08 P799 P965 P1153 P1513 P1645 P872 P865 P1514 P1647
open P873 (IsCentral)
open P1648 (Eater)

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {m : MosaicMarks} {h : ℕ}

section one
variable (E : Sure p ω h m)
include E

/-- **What a working piece sees of a slice.** -/
theorem slice_seen {i : ℕ} {r : MosaicRequest} (hi : (mosaicRequests h)[i]? = some r) (hr : r.isChunk = true) {k : ℕ} (hk : k < 2) {i' : ℕ} {r' : MosaicRequest} {t' : MosaicTime}
    (W : Eater p ω h m i' r' t') : SeenLong p ω h m (fun j => chartInterface (p.finite j ω) (p.scale j) h m (i, true, k)) r'.address t' := by
  by_cases hc : IsCentral r
  · obtain ⟨a, b, rfl⟩ := hc
    interval_cases k
    · exact root_seen E W (.inl rfl) (blue_long E hi) (P1648.blue_rim E.gen.env hi).2
    · exact root_seen E W (.inr rfl) (red_long E hi) (P1648.red_rim E.gen.env hi).2
  have hring : isRing r = true := by
    cases r with
    | central a b => exact (hc ⟨a, b, rfl⟩).elim
    | face => rfl
    | chunk => rfl
    | _ => cases hr
  have hj := (ring_jump hring).1
  interval_cases k
  · exact outer_seen E hi hj W (outer_long E hi hring) (P1648.outer_mem E.gen.env hi hring)
  · exact inner_seen E hi hj W (fun n' hn' hb => inner_long E hi hring hn' hb) (P1648.inner_mem E.gen.env hi hring)

/-- **One slice and one passage or remaining cell.** -/
theorem slice_long {i : ℕ} {r : MosaicRequest} (hi : (mosaicRequests h)[i]? = some r) (hr : r.isChunk = true) {k : ℕ} (hk : k < 2) {i' k' : ℕ} (hk' : k' < 2)
    (hr' : (∃ a t u, (mosaicRequests h)[i']? = some (.sweep a t u)) ∨ ∃ a t, (mosaicRequests h)[i']? = some (.terminal a t)) :
    AllLong p.scale (fun j => chartInterface (p.finite j ω) (p.scale j) h m (i, true, k)) fun j => chartInterface (p.finite j ω) (p.scale j) h m (i', false, k') := by
  rcases hr' with ⟨a, t, u, hr'⟩ | ⟨a, t, hr'⟩
  · have W : Eater p ω h m i' (.sweep a t u) t :=
      { get := hr', cen := (by rintro ⟨_, _, h⟩; cases h), fre := (by rintro a h; cases h), work := ⟨hr', rfl, .inl rfl⟩
        cut := .sweep_first (List.mem_of_getElem? hr'), first := .of_forall fun j => rfl
        live := (sweep_states E.gen.env hr').mono fun j ⟨c, z, w, h1, h2, h3, _⟩ => ⟨c, z, h1, h2, h3⟩ }
    exact sweep_long E hr' hk' ((slice_seen E hi hr hk W).imp id And.left)
  · have hv := E.gen.env.set.legal.at hr'
    have hc : ¬ IsCentral (.terminal a t) := by rintro ⟨_, _, h⟩; cases h
    have hl : Live p ω h m a t := live_of E.gen.env hr' hc (hv.mono fun j hj => hj.2.2.1)
    have W : Eater p ω h m i' (.terminal a t) t :=
      { get := hr', cen := hc, fre := (by rintro a h; cases h), work := ⟨hr', rfl, .inr (.inr ⟨t, rfl⟩)⟩
        cut := .stop (List.mem_of_getElem? hr'), first := .of_forall fun j => rfl, live := hl }
    exact terminal_long E hr' hk' hl (slice_seen E hi hr hk W)
end one

/-- **Almost every sample and choice of marks.** -/
theorem sure_ae (hT : S48.TreeExists) (hF : S48.FanTheorem) (hp : Extraction p) (hm : HasMosaicLimits p) (h : ℕ) :
    ∀ᵐ z ∂p.law.prod mosaicMarkLaw, eventuallyAdmissible p z.1 h z.2 → Sure p z.1 h z.2 := by
  have X : P964.Ext p := by
    rcases hp with hp | ⟨n, hp⟩
    · exact P964.ext_raw hT hF ⟨hp, hm⟩
    · exact P964.ext_exact hT hF hp
  have := X.prob
  have := P657.seeds_probability
  have : SFinite mosaicMarkLaw := by unfold mosaicMarkLaw; infer_instance
  have hb : ∀ᵐ z ∂p.law.prod mosaicMarkLaw, SliceBalance p z.1 := Measure.quasiMeasurePreserving_fst.ae (X.mesh.mono fun ω h => h.2.2.2.2)
  filter_upwards [P1644.set3_ae hT hF hp hm, hb, P2254.gen_ae hT hF hp hm h, P1681.generic_ae p X.finite h] with z h1 h2 h3 h4 ha
  exact ⟨h3 ha, h1.ready, h2, ha, (h3 ha).tame, h4⟩

/-- **`P2181.Gap3`: long contacts.** -/
theorem Gap3_of (hT : CriticalFK.S48.TreeExists) (hF : CriticalFK.S48.FanTheorem) : CriticalFK.P2181.Gap3 := by
  intro Ω _ _ y hy q _ K W _ _
  have hp : IsMarkedPrimaryExtraction y.primary := P591.marked_of_surface .free y hy
  have hG : ∀ᵐ ω ∂y.primary.law, ∀ᵐ u ∂mosaicMarkLaw, P2181.Calm y ω u ∧ ∀ h, eventuallyAdmissible y.primary ω h u → Sure y.primary ω h u := by
    have : SFinite mosaicMarkLaw := P599.marks_sfinite
    filter_upwards [P2181.calm_ae hT hF hy, Measure.ae_ae_of_ae_prod (p := fun z => ∀ h, eventuallyAdmissible y.primary z.1 h z.2 → Sure y.primary z.1 h z.2)
      (ae_all_iff.2 fun h => sure_ae hT hF (.inl hp.1) hp.2 h)] with ω h1 h2 using h1.and h2
  refine ⟨_, univ, hG, .of_forall fun _ => trivial, fun ω hω r _ _ => ?_⟩
  filter_upwards [hω] with u ⟨T, hu⟩ e J π ok p i P s j Q s1 t1 hi k hk l hl hm _
  have E := hu _ (P2176.ok_admitted ok)
  obtain ⟨a1, a2, -, a4⟩ := P2181.base (j := j) T ok s1 hi hk l
  obtain ⟨r1, b1, c1⟩ := P2181.chunk_cuts (P2176.spot_reads ok s1) hi
  have hc : r1.isChunk = true := by rcases c1 with ⟨a, b, rfl⟩ | ⟨n, ε, a, b, rfl⟩ <;> rfl
  have hj : (∃ a t u', (mosaicRequests e.1.key.requests)[j]? = some (.sweep a t u')) ∨ ∃ a t, (mosaicRequests e.1.key.requests)[j]? = some (.terminal a t) := by
    have r2 := P2176.spot_reads (p := s) (i := j) (P := Q) ok t1
    cases Q with
    | sweep a e f => obtain ⟨A, t, t', h, -⟩ := r2; exact .inl ⟨_, _, _, h⟩
    | rest a e => obtain ⟨A, t, h, -⟩ := r2; exact .inr ⟨_, _, h⟩
    | _ => exact hm.elim
  exact broad_of a4 a1 a2 (slice_long E b1 hc hk hl hj)

end CriticalFK.P2263
#print axioms CriticalFK.P2263.Gap3_of
