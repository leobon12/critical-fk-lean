import CriticalFK.P2185Generic
import CriticalFK.P2185Plan
import CriticalFK.P1629Syntax

/-! P2231: `P2185.Gap3`, the exceptional positions of the rims are covered by a Borel null set which is a function of what is above.
`Evil N` is the set of exceptional positions of a child, read from the parent (`N`: cover at the parent); `evil_zero`: its sections are null; `evil_null`: it is measurable up to null sets; `evil_of`: it contains the exceptional positions.
The induction over the address is `Gap3_of`. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2231
open S08 S07 I01 P598 P1645 P143 P1644 P2114 P2069 P2185
open P1153 (path tot)
open P2036 (nd)

/-- What is above a child: what is above the parent with its source number, the path of the parent, the length of the child. -/
abbrev Dn (a : List ℕ) := (Up a × ℝ) × S12.SidePath × ℝ

/-- The level of the parent which belongs to the position r; h is the level after the jump, L the length of the child. -/
def back (s : F14.Side) (h L r : ℝ) : ℝ := match s with
  | .left => h + L - r
  | .right => r + h

/-- Levels of the parent which are exceptional. -/
def Lev {a : List ℕ} (N : Set (Up a × ℝ)) (y : Up a × ℝ) (w : S12.SidePath) (s : F14.Side) (H : ℝ) : Prop :=
  (∃ u : ℝ≥0, (0 < u ∧ 0 < tot w u) ∧ Val (sideVal w s) u H) ∨ H = sideVal w s 0 ∨ (y, H - sideVal w s 0) ∈ Ways N

/-- Exceptional positions of a child. -/
def Evil {a : List ℕ} (N : Set (Up a × ℝ)) (d : Dn a) (r : ℝ) : Prop :=
  r = 0 ∨ r = d.2.2 ∨ ∃ s, ∃ τ : ℝ≥0, J (sideVal d.2.1 s) τ ∧ Lev N d.1 d.2.1 s (back s (sideVal d.2.1 s τ) d.2.2 r)

theorem back_quasi (s : F14.Side) (h L : ℝ) : Measure.QuasiMeasurePreserving (back s h L) volume volume := by
  cases s
  · exact (Measure.measurePreserving_sub_left volume (h + L)).quasiMeasurePreserving
  · exact (measurePreserving_add_right volume h).quasiMeasurePreserving

theorem jumps_countable (w : S12.SidePath) (s : F14.Side) : {τ | J (sideVal w s) τ}.Countable :=
  MoT.S32L4.countable_jumps (side w (ix s)).property

theorem evil_zero {a : List ℕ} {N : Set (Up a × ℝ)} {d : Dn a} (h1 : volume {H : ℝ | P2186.Hit H d.2.1} = 0) (h2 : volume {t | (d.1.1, t) ∈ N} = 0) : volume {r | Evil N d r} = 0 := by
  have hl : ∀ s, volume {H | Lev N d.1 d.2.1 s H} = 0 := fun s => by
    have h3 : volume {H | (d.1, H - sideVal d.2.1 s 0) ∈ Ways N} = 0 :=
      (measurePreserving_sub_right volume (sideVal d.2.1 s 0)).quasiMeasurePreserving.preimage_null (ways_zero h2)
    refine measure_mono_null ?_ (measure_union_null h1 (measure_union_null (measure_singleton (sideVal d.2.1 s 0)) h3))
    rintro H (⟨u, hu, hv⟩ | h | h)
    · exact .inl ⟨u, hu, ix s, hv⟩
    · exact .inr (.inl h)
    · exact .inr (.inr h)
  have h4 : volume (⋃ s : F14.Side, ⋃ τ ∈ {τ | J (sideVal d.2.1 s) τ}, back s (sideVal d.2.1 s τ) d.2.2 ⁻¹' {H | Lev N d.1 d.2.1 s H}) = 0 := by
    have : (⋃ s : F14.Side, ⋃ τ ∈ {τ | J (sideVal d.2.1 s) τ}, back s (sideVal d.2.1 s τ) d.2.2 ⁻¹' {H | Lev N d.1 d.2.1 s H}) =
        ⋃ s ∈ ({.left, .right} : Set F14.Side), ⋃ τ ∈ {τ | J (sideVal d.2.1 s) τ}, back s (sideVal d.2.1 s τ) d.2.2 ⁻¹' {H | Lev N d.1 d.2.1 s H} := by
      ext x; simp only [mem_iUnion]
      exact ⟨fun ⟨s, h⟩ => ⟨s, by cases s <;> simp, h⟩, fun ⟨s, _, h⟩ => ⟨s, h⟩⟩
    rw [this]
    exact (measure_biUnion_null_iff (Set.toFinite _).countable).2 fun s _ => (measure_biUnion_null_iff (jumps_countable _ s)).2 fun τ _ => (back_quasi s _ _).preimage_null (hl s)
  refine measure_mono_null ?_ (measure_union_null (measure_singleton (0:ℝ)) (measure_union_null (measure_singleton d.2.2) h4))
  rintro r (h | h | ⟨s, τ, h5, h6⟩)
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (mem_iUnion.2 ⟨s, mem_iUnion₂.2 ⟨τ, h5, h6⟩⟩))

theorem evil_null {a : List ℕ} {N : Set (Up a × ℝ)} (hN : MeasurableSet N) (μ : Measure (Dn a × ℝ)) [SFinite μ] : NullMeasurableSet {q : Dn a × ℝ | Evil N q.1 q.2} μ := by
  let E : F14.Side → Set ((Dn a × ℝ) × (ℝ≥0 × ℝ≥0)) := fun s => {q | J (side q.1.1.2.1 (ix s)).val q.2.1 ∧
    (((0 < q.2.2 ∧ 0 < tot q.1.1.2.1 q.2.2) ∧ Val (side q.1.1.2.1 (ix s)).val q.2.2 (back s ((side q.1.1.2.1 (ix s)).val q.2.1) q.1.1.2.2 q.1.2)) ∨
      back s ((side q.1.1.2.1 (ix s)).val q.2.1) q.1.1.2.2 q.1.2 = (side q.1.1.2.1 (ix s)).val 0 ∨
      (q.1.1.1, back s ((side q.1.1.2.1 (ix s)).val q.2.1) q.1.1.2.2 q.1.2 - (side q.1.1.2.1 (ix s)).val 0) ∈ Ways N)}
  have mw : Measurable fun q : (Dn a × ℝ) × (ℝ≥0 × ℝ≥0) => q.1.1.2.1 := measurable_fst.fst.snd.fst
  have mE : ∀ s, MeasurableSet (E s) := fun s => by
    have m1 : Measurable fun q : (Dn a × ℝ) × (ℝ≥0 × ℝ≥0) => (side q.1.1.2.1 (ix s)).val q.2.1 := meas_val (meas_side mw s) measurable_snd.fst
    have m0 : Measurable fun q : (Dn a × ℝ) × (ℝ≥0 × ℝ≥0) => (side q.1.1.2.1 (ix s)).val 0 := meas_val (meas_side mw s) measurable_const
    have mL : Measurable fun q : (Dn a × ℝ) × (ℝ≥0 × ℝ≥0) => q.1.1.2.2 := measurable_fst.fst.snd.snd
    have mr : Measurable fun q : (Dn a × ℝ) × (ℝ≥0 × ℝ≥0) => q.1.2 := measurable_fst.snd
    have mb : Measurable fun q : (Dn a × ℝ) × (ℝ≥0 × ℝ≥0) => back s ((side q.1.1.2.1 (ix s)).val q.2.1) q.1.1.2.2 q.1.2 := by
      cases s
      exacts [(m1.add mL).sub mr, mr.add m1]
    exact (meas_J (meas_side mw s) measurable_snd.fst).inter ((((measurableSet_lt measurable_const measurable_snd.snd).inter (measurableSet_lt measurable_const (meas_tot mw measurable_snd.snd))).inter
      (meas_Val (meas_side mw s) measurable_snd.snd mb)).union ((measurableSet_eq_fun mb m0).union ((measurable_fst.fst.fst.prodMk (mb.sub m0)) (ways_meas hN))))
  have h := fun s => MoT.Pf.S18_N7m.nullMeasurableSet_proj (Y := ℝ≥0 × ℝ≥0) μ (mE s)
  have e : {q : Dn a × ℝ | Evil N q.1 q.2} = {q | q.2 = 0} ∪ ({q | q.2 = q.1.2.2} ∪ ({q | ∃ y, (q, y) ∈ E .left} ∪ {q | ∃ y, (q, y) ∈ E .right})) := by
    have k : ∀ (q : Dn a × ℝ) s, (∃ τ : ℝ≥0, J (sideVal q.1.2.1 s) τ ∧ Lev N q.1.1 q.1.2.1 s (back s (sideVal q.1.2.1 s τ) q.1.2.2 q.2)) ↔ ∃ y, (q, y) ∈ E s := fun q s => by
      constructor
      · rintro ⟨τ, h1, ⟨u, h2, h3⟩ | h2 | h2⟩
        exacts [⟨(τ,u), h1, .inl ⟨h2, h3⟩⟩, ⟨(τ,0), h1, .inr (.inl h2)⟩, ⟨(τ,0), h1, .inr (.inr h2)⟩]
      · rintro ⟨⟨τ, u⟩, h1, ⟨h2, h3⟩ | h2 | h2⟩
        exacts [⟨τ, h1, .inl ⟨u, h2, h3⟩⟩, ⟨τ, h1, .inr (.inl h2)⟩, ⟨τ, h1, .inr (.inr h2)⟩]
    ext q
    simp only [mem_union, mem_ofPred_eq, ← k, Evil]
    refine or_congr_right (or_congr_right ⟨?_, ?_⟩)
    · rintro ⟨s, h⟩
      cases s
      exacts [.inl h, .inr h]
    · rintro (h | h)
      exacts [⟨_, h⟩, ⟨_, h⟩]
  rw [e]
  exact (measurableSet_eq_fun measurable_snd measurable_const).nullMeasurableSet.union
    ((measurableSet_eq_fun measurable_snd measurable_fst.snd.snd).nullMeasurableSet.union ((h .left).union (h .right)))

/-! ## Addresses -/

/-- What is above the parent and the parent, from what is above the child. -/
def down (a : List ℕ) (n : ℕ) (u : Up (a ++ [n])) : Dn a :=
  have h : ∀ i : Fin a.length, i.1 < (a ++ [n]).length := fun i => by simp only [List.length_append, List.length_singleton]; omega
  have h' : a.length < (a ++ [n]).length := by simp
  (((fun i => u.1 ⟨i.1, h i⟩, fun i => u.2.1 ⟨i.1, h i⟩, tot (u.1 ⟨a.length, h'⟩) 0), u.2.1 ⟨a.length, h'⟩), u.1 ⟨a.length, h'⟩, u.2.2)

theorem down_meas (a : List ℕ) (n : ℕ) : Measurable (down a n) := by
  have h1 : ∀ i, Measurable fun u : Up (a ++ [n]) => u.1 i := fun i => (measurable_pi_apply i).comp measurable_fst
  have h2 : ∀ i, Measurable fun u : Up (a ++ [n]) => u.2.1 i := fun i => (measurable_pi_apply i).comp measurable_snd.fst
  exact (((Measurable.of_eval fun i => h1 _).prodMk ((Measurable.of_eval fun i => h2 _).prodMk (meas_tot (h1 _) measurable_const))).prodMk (h2 _)).prodMk ((h1 _).prodMk measurable_snd.snd)

theorem down_above (L : PrimaryLimit) (s : Bool) (a : List ℕ) (n : ℕ) (h : L.perimeter (S48.sideAddress s a) = tot (pathAt L (S48.sideAddress s a)) 0) :
    down a n (above L s (a ++ [n])) = ((above L s a, L.sources (Encodable.encode (S48.sideAddress s a))), pathAt L (S48.sideAddress s a), L.perimeter (S48.sideAddress s (a ++ [n]))) := by
  have e : ∀ i ≤ a.length, (a ++ [n]).take i = a.take i := fun i hi => List.take_append_of_le_length hi
  have e' : (a ++ [n]).take a.length = a := by simp
  simp only [down, P1645.above, e', h]
  refine Prod.ext (Prod.ext (Prod.ext ?_ (Prod.ext ?_ rfl)) rfl) rfl
  · funext i; simp only [e i.1 i.2.le]
  · funext i; simp only [e i.1 i.2.le]

theorem side_child (s : Bool) (a : List ℕ) (n : ℕ) : S48.sideAddress s (a ++ [n]) = P598.kid (S48.sideAddress s a) n := by
  rw [P2066.kid_child]
  cases s <;> cases a <;> simp [S48.sideAddress, P873.child]

theorem kid_two {b b' : S12.Address} {n n' : ℕ} (h : P598.kid b n = P598.kid b' n') : b = b' ∧ n = n' := P1629.child_inj (by rw [← P2066.kid_child, ← P2066.kid_child]; exact h)

theorem side_root (s : Bool) (b : S12.Address) (n : ℕ) : S48.sideAddress s [] ≠ P598.kid b n := by
  cases s
  · exact (P2110.child_ne b n).1.symm
  · exact (P2110.child_ne b n).2.symm

/-! ## One surface -/

theorem bad_root {v : SurfaceInput} (F : P2066.Facts v) {s : Bool} {r : ℝ} (h : Bad v (S48.sideAddress s []) r) : r = 0 ∨ r = perimOf (nd v (S48.sideAddress s [])) := by
  generalize hb : S48.sideAddress s [] = b at h
  cases h with
  | zero => exact .inl rfl
  | full h => cases Option.some.inj ((F.node_at _).symm.trans h); exact .inr rfl
  | val => exact absurd hb (side_root s _ _)
  | up => exact absurd hb (side_root s _ _)

theorem back_onKid (s : F14.Side) (h L H : ℝ) : back s h L (onKid s (h + L) h H) = H := by
  cases s <;> simp only [back, onKid] <;> ring

theorem evil_of {v : SurfaceInput} (F : P2066.Facts v) {b : S12.Address} {n : ℕ} (pos : ∀ t : ℝ≥0, (t : ℝ≥0∞) < lifeOf (nd v b) → 0 < tot (path (nd v b)) t) (hP : 0 < perimOf (nd v b))
    {a : List ℕ} {N : Set (Up a × ℝ)} {u : Up a} {S : ℝ} (hL : u.2.2 = perimOf (nd v b)) (hS : sourceOf (nd v b) = 0 ∨ sourceOf (nd v b) = S) (hN : ∀ r, Bad v b r → (u, r) ∈ N)
    {r : ℝ} (h : Bad v (P598.kid b n) r) : Evil N ((u, S), path (nd v b), perimOf (nd v (P598.kid b n))) r := by
  have node : ∀ {b p}, nodeAt v b = some p → p = nd v b := fun h => (Option.some.inj ((F.node_at _).symm.trans h)).symm
  have born : ∀ {s τ L}, Kid v b n s τ false L → (τ : ℝ≥0∞) < lifeOf (nd v b) ∧ J (sideVal (path (nd v b)) s) τ ∧ L = perimOf (nd v (P598.kid b n)) ∧
      valAt (path (nd v b)) s (τ,false) = sideVal (path (nd v b)) s τ + L := fun {s τ L} hK => by
    obtain ⟨-, h2, h3⟩ := alive_of (F.node_at b) hK
    have hj := jump_left hK (F.node_at b)
    simp only [Bool.false_eq_true, ite_false] at hj
    refine ⟨h2, fun e => ?_, ?_, hj⟩
    · rw [hj] at e; linarith
    · obtain ⟨-, c, h4, -, h5⟩ := hK
      rw [← h5, node h4]
  generalize hb : P598.kid b n = d at h
  cases h with
  | zero => exact .inl rfl
  | full h => subst hb; cases node h; exact .inr (.inl rfl)
  | @val b' p n' s τ L t H h1 h2 h3 h4 =>
    obtain ⟨rfl, rfl⟩ := kid_two hb
    cases node h1
    obtain ⟨k1, k2, rfl, k4⟩ := born h2
    refine .inr (.inr ⟨s, τ, k2, ?_⟩)
    rw [k4, back_onKid]
    rcases eq_or_ne t 0 with rfl | h0
    · refine .inr (.inl ?_)
      rcases h4 with h4 | h4
      · exact h4.symm
      · rw [leftLim_zero] at h4; exact h4.symm
    · exact .inl ⟨t, ⟨pos_iff_ne_zero.2 h0, pos t (lt_of_le_of_lt (by exact_mod_cast h3) k1)⟩, h4⟩
  | @up b' p n' s τ L r' h1 h2 h3 h4 =>
    obtain ⟨rfl, rfl⟩ := kid_two hb
    cases node h1
    obtain ⟨k1, k2, rfl, k4⟩ := born h2
    refine .inr (.inr ⟨s, τ, k2, ?_⟩)
    rw [k4, back_onKid]
    obtain ⟨m, f, e⟩ := land_way hP (s := s) (r := r') rfl
    exact .inr (.inr (mem_ways hL hS (hN r' h4) e))

/-! ## The cover -/

/-- A null-measurable cover with null sections for almost every sample gives a Borel cover. -/
theorem cover_of {Ω X : Type} [MeasurableSpace Ω] [MeasurableSpace X] {P : Measure Ω} [IsProbabilityMeasure P] {f : Ω → X} (hf : AEMeasurable f P) {Z : Set (X × ℝ)}
    (hZ : ∀ (μ : Measure (X × ℝ)) [SFinite μ], NullMeasurableSet Z μ) (h : ∀ᵐ ω ∂P, volume {r | (f ω, r) ∈ Z} = 0) :
    ∃ N, MeasurableSet N ∧ ((P.map f).prod volume) N = 0 ∧ Z ⊆ N := by
  refine ⟨toMeasurable ((P.map f).prod volume) Z, measurableSet_toMeasurable _ _, ?_, subset_toMeasurable _ _⟩
  rw [measure_toMeasurable]
  have e : P.map f = P.map (hf.mk f) := Measure.map_congr hf.ae_eq_mk
  have mg : Measurable (Prod.map (hf.mk f) (id : ℝ → ℝ)) := hf.measurable_mk.prodMap measurable_id
  have e2 : (P.map f).prod (volume : Measure ℝ) = (P.prod volume).map (Prod.map (hf.mk f) id) := by
    rw [e, ← Measure.map_prod_map _ _ hf.measurable_mk measurable_id, Measure.map_id]
  rw [e2, Measure.map_apply₀ mg.aemeasurable (hZ _)]
  refine measure_eq_zero_iff_ae_notMem.2 (ae_swap ((hZ _).preimage ⟨mg, Measure.AbsolutelyContinuous.rfl⟩) ?_)
  filter_upwards [h, hf.ae_eq_mk] with ω h1 h2
  refine measure_eq_zero_iff_ae_notMem.1 ?_
  change volume {r | (hf.mk f ω, r) ∈ Z} = 0
  rw [← h2]; exact h1

theorem hit_zero {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {f : Ω → S12.SidePath} (hf : AEMeasurable f P) (h : ∀ c, ∀ᵐ ω ∂P, ¬ P2186.Hit c (f ω)) :
    ∀ᵐ ω ∂P, volume {c : ℝ | P2186.Hit c (f ω)} = 0 := by
  have hZ : ∀ (μ : Measure (ℝ × S12.SidePath)) [SFinite μ], NullMeasurableSet {q : ℝ × S12.SidePath | P2186.Hit q.1 q.2} μ := fun μ _ => by
    have hk : ∀ i, Measurable fun q : (ℝ × S12.SidePath) × ℝ≥0 => side q.1.2 i := fun i => (measurable_pi_apply i).comp (measurable_side.comp measurable_fst.snd)
    refine MoT.Pf.S18_N7m.nullMeasurableSet_proj (Y := ℝ≥0) μ (E := {q : (ℝ × S12.SidePath) × ℝ≥0 | (0 < q.2 ∧ 0 < tot q.1.2 q.2) ∧ ∃ i, Val (side q.1.2 i).val q.2 q.1.1}) ?_
    refine ((measurableSet_lt measurable_const measurable_snd).inter (measurableSet_lt measurable_const (meas_tot measurable_fst.snd measurable_snd))).inter ?_
    change MeasurableSet {q : (ℝ × S12.SidePath) × ℝ≥0 | ∃ i, Val (side q.1.2 i).val q.2 q.1.1}
    simp only [ofPred_exists]
    exact .iUnion fun i => meas_Val (hk i) measurable_snd measurable_fst.fst
  have mg : Measurable fun q : ℝ × Ω => (q.1, hf.mk f q.2) := measurable_fst.prodMk (hf.measurable_mk.comp measurable_snd)
  have h1 : ∀ᵐ q ∂(volume : Measure ℝ).prod P, q ∉ {q : ℝ × Ω | P2186.Hit q.1 (hf.mk f q.2)} := by
    refine ae_swap ((hZ (((volume : Measure ℝ).prod P).map _)).preimage ⟨mg, Measure.AbsolutelyContinuous.rfl⟩) (.of_forall fun c => ?_)
    filter_upwards [h c, hf.ae_eq_mk] with ω h2 h3
    rwa [← h3]
  have h2 : ∀ᵐ q ∂P.prod (volume : Measure ℝ), ¬ P2186.Hit q.2 (hf.mk f q.1) := by
    rw [← Measure.prod_swap] at h1
    exact ae_of_ae_map measurable_swap.aemeasurable h1
  filter_upwards [Measure.ae_ae_of_ae_prod h2, hf.ae_eq_mk] with ω h3 h4
  rw [h4]; exact measure_eq_zero_iff_ae_notMem.2 h3

/-- **`P2185.Covered`** from the named steps. -/
theorem covered_of (hT : CriticalFK.S48.TreeExists) (hF : CriticalFK.S48.FanTheorem) : Covered := by
  intro κ Ω _ x hx he s a
  obtain ⟨hp, hm⟩ := P590.extraction_of hx
  have hprob : IsProbabilityMeasure x.primary.law := by
    rcases hp with h | ⟨n, h⟩
    exacts [(P964.ext_raw hT hF ⟨h, hm⟩).prob, (P964.ext_exact hT hF h).prob]
  have hC : ChainLaw := P1679.Gap6_of hT hF P1678.Gap5_of
  have base : ∀ᵐ ω ∂x.primary.law, P2066.Facts (surfaceInput x ω) ∧ P1697.Typ x.primary ω ∧ (∀ b (t : ℝ≥0), (t : ℝ≥0∞) < lifeOf (nd (surfaceInput x ω) b) → 0 < tot (path (nd (surfaceInput x ω) b)) t) ∧
      (∀ b, 0 < perimOf (nd (surfaceInput x ω) b)) ∧ ∀ b, (x.primary.limit ω).perimeter b = perimOf (nd (surfaceInput x ω) b) := by
    filter_upwards [P1860.fit_ae hT hF hx, P2186.Gap3_of hT hF κ Ω x hx he] with ω a1 a2
    have F := P2066.facts_of a1.1
    have a3 : ∀ b (t : ℝ≥0), (t : ℝ≥0∞) < lifeOf (nd (surfaceInput x ω) b) → 0 < tot (path (nd (surfaceInput x ω) b)) t := fun b t ht =>
      add_pos (a2.pos b _ .left t (F.node_at b) ht) (a2.pos b _ .right t (F.node_at b) ht)
    refine ⟨F, a1.2.typ, a3, fun b => ?_, fun b => ?_⟩
    · obtain ⟨τ, h1, -⟩ := F.tree.kid b 0
      exact a3 b 0 (zero_le.trans_lt (F.tree.last b τ h1))
    · rw [P594.perimeter_eq]; exact (F.perim _).symm
  induction a using List.reverseRecOn with
  | nil =>
    obtain ⟨N, n1, n2, n3⟩ := cover_of (hC Ω x.primary hp hm s []).1 (Z := {q : Up [] × ℝ | q.2 = 0 ∨ q.2 = q.1.2.2})
      (fun μ _ => ((measurableSet_eq_fun measurable_snd measurable_const).union (measurableSet_eq_fun measurable_snd measurable_fst.snd.snd)).nullMeasurableSet)
      (.of_forall fun ω => measure_union_null (measure_singleton (0:ℝ)) (measure_singleton _))
    refine ⟨N, n1, n2, ?_⟩
    filter_upwards [base] with ω ⟨F, _, _, _, per⟩ r h
    exact n3 ((bad_root F h).imp_right fun e => e.trans (per _).symm)
  | append_singleton a n ih =>
    obtain ⟨N, n1, n2, n3⟩ := ih
    obtain ⟨a1, a2, a3, -, -⟩ := hC Ω x.primary hp hm s a
    have hit := hit_zero a3 fun c => P2186.caller_miss hC hp hm (S48.sideAddress s a) c
    have sec : ∀ᵐ ω ∂x.primary.law, volume {t | (above (x.primary.limit ω) s a, t) ∈ N} = 0 := by
      rw [Measure.prod_apply n1, lintegral_eq_zero_iff (measurable_measure_prodMk_left n1)] at n2
      exact ae_of_ae_map a1 n2
    have dn : ∀ᵐ ω ∂x.primary.law, down a n (above (x.primary.limit ω) s (a ++ [n])) = ((above (x.primary.limit ω) s a, (x.primary.limit ω).sources (Encodable.encode (S48.sideAddress s a))),
        pathAt (x.primary.limit ω) (S48.sideAddress s a), (x.primary.limit ω).perimeter (S48.sideAddress s (a ++ [n]))) := by
      filter_upwards [base] with ω ⟨_, _, _, _, per⟩
      exact down_above _ s a n (per _)
    obtain ⟨N', m1, m2, m3⟩ := cover_of (hC Ω x.primary hp hm s (a ++ [n])).1 (Z := {q : Up (a ++ [n]) × ℝ | Evil N (down a n q.1) q.2})
      (fun μ _ => (evil_null n1 (μ.map (Prod.map (down a n) id))).preimage ⟨(down_meas a n).prodMap measurable_id, Measure.AbsolutelyContinuous.rfl⟩) (by
        filter_upwards [hit, sec, dn] with ω h1 h2 h3
        rw [h3]; exact evil_zero h1 h2)
    refine ⟨N', m1, m2, ?_⟩
    filter_upwards [base, n3, dn] with ω ⟨F, T, pos, pers, per⟩ h1 h2 r h
    refine m3 ?_
    change Evil N (down a n (above (x.primary.limit ω) s (a ++ [n]))) r
    rw [h2, per, side_child]
    rw [side_child] at h
    exact evil_of F (pos _) (pers _) (per _) (source_or T _) h1 h

/-- **`P2185.Gap3`.** -/
theorem Gap3_of (hT : CriticalFK.S48.TreeExists) (hF : CriticalFK.S48.FanTheorem) : CriticalFK.P2185.Gap3 := covered_of hT hF

end CriticalFK.P2231
#print axioms CriticalFK.P2231.Gap3_of
