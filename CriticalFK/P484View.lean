import CriticalFK.S48DefsNear
import CriticalFK.P142Enumeration
import MoT.Pf.S18_N7ma

/-! P484: views of the cells. All maps are made total, so that they are jointly measurable at every sample. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P484
open S48

/-- The retraction of the plane onto the closed disk. -/
def retr (z : ℂ) : S07.ClosedDisk := ⟨((max 1 ‖z‖ : ℝ) : ℂ)⁻¹ * z, by
  have h : 0 < max 1 ‖z‖ := lt_max_of_lt_left one_pos
  rw [mem_closedBall_zero_iff, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg h.le,
    inv_mul_le_iff₀ h, mul_one]
  exact le_max_right _ _⟩

theorem continuous_retr : Continuous retr := by
  refine Continuous.subtype_mk (Continuous.mul (Continuous.inv₀ (by fun_prop) fun z => ?_) continuous_id) _
  have h : 0 < max 1 ‖z‖ := lt_max_of_lt_left one_pos
  exact_mod_cast h.ne'

theorem retr_of_mem {z : ℂ} (h : z ∈ Metric.closedBall (0 : ℂ) 1) : retr z = ⟨z, h⟩ := by
  apply Subtype.ext
  have : max 1 ‖z‖ = 1 := max_eq_left (by simpa using h)
  simp [retr, this]

variable {Ω : Type} [MeasurableSpace Ω]

/-- The closure map of the piece `n`, on the whole plane. -/
def nmap (T : TreeSpace Ω) (ω : Ω) (n : ℕ) (z : ℂ) : ℂ := T.shut ω n (retr z)

theorem nmap_eq (T : TreeSpace Ω) (ω : Ω) (n : ℕ) : EqOn (T.map ω n) (nmap T ω n) (Metric.closedBall 0 1) := by
  intro z hz
  change S48.ext (T.shut ω n) z = _
  rw [S48.ext, dite_eq_left hz, nmap, retr_of_mem hz]

def NiceView (V : Ω → ℂ → ℂ) : Prop := (∀ ω, Continuous (V ω)) ∧ ∀ u, Measurable fun ω => V ω u

theorem NiceView.joint {V : Ω → ℂ → ℂ} (h : NiceView V) : Measurable fun p : Ω × ℂ => V p.1 p.2 :=
  (measurable_uncurry_of_continuous_of_measurable (u := fun u ω => V ω u) h.1 h.2).comp measurable_swap

theorem NiceView.child {T : TreeSpace Ω} (hT : IsDiskTree T) {V : Ω → ℂ → ℂ} (h : NiceView V) {S : Ω → Ω}
    (hS : Measurable S) (n : ℕ) : NiceView fun ω => V ω ∘ nmap T (S ω) n := by
  refine ⟨fun ω => (h.1 ω).comp ((T.shut (S ω) n).continuous.comp continuous_retr), fun u => ?_⟩
  exact h.joint.comp (measurable_id.prodMk ((hT.2.2.2.2.1 n (retr u)).comp hS))

/-! ### Regular samples -/

/-- The step geometry holds at the sample and at all shifts, up to `d` of them. -/
def Her (T : TreeSpace Ω) : ℕ → Ω → Prop
  | 0, _ => True
  | d + 1, ω => StepGeometry (T.step ω) ∧ ∀ n, Her T d (T.shift n ω)

theorem ae_her {T : TreeSpace Ω} (hT : IsDiskTree T) : ∀ d, ∀ᵐ ω ∂T.law, Her T d ω
  | 0 => .of_forall fun _ => trivial
  | d + 1 => by
      refine hT.2.2.2.2.2.2.2.and (ae_all_iff.2 fun n => ?_)
      have h := ae_her hT d
      rw [← shift_law hT n] at h
      exact ae_of_ae_map (hT.2.2.2.1 n).aemeasurable h

/-- The piece `n` is there exactly if the path has a jump number `n`. -/
theorem piece_iff {T : TreeSpace Ω} {ω : Ω} (h : StepGeometry (T.step ω)) (n : ℕ) :
    (T.piece ω n).isSome ↔ (S07.jumpEnumeration (T.path ω) n).isSome := by
  refine ⟨fun h1 => ?_, h.2.2.2.2.2.2.2.2.1 n⟩
  by_contra h2
  rw [Option.not_isSome_iff_eq_none] at h2
  have : T.piece ω n = none := by
    change (match S07.jumpEnumeration (T.path ω) n with
      | none => none | some j => S07.jumpComponent (T.step ω).branch j.1 j.2) = none
    rw [h2]
  rw [this] at h1; cases h1

theorem nmap_mapsTo {T : TreeSpace Ω} {ω : Ω} (h : StepGeometry (T.step ω)) {n : ℕ} (hn : (T.piece ω n).isSome) :
    MapsTo (nmap T ω n) (Metric.closedBall 0 1) (Metric.closedBall 0 1) := by
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 hn
  have h1 : MapsTo (nmap T ω n) (Metric.ball 0 1) (Metric.ball 0 1) := fun z hz => by
    rw [← nmap_eq T ω n (Metric.ball_subset_closedBall hz)]
    exact (h.2.2.2.2.2.2.2.2.2.1 n c hc).2.1 hz
  have h2 := h1.closure ((T.shut ω n).continuous.comp continuous_retr)
  rwa [closure_ball _ one_ne_zero] at h2

theorem map_mapsTo {T : TreeSpace Ω} {ω : Ω} (h : StepGeometry (T.step ω)) {n : ℕ} (hn : (T.piece ω n).isSome) :
    MapsTo (T.map ω n) (Metric.closedBall 0 1) (Metric.closedBall 0 1) := fun z hz => by
  rw [nmap_eq T ω n hz]; exact nmap_mapsTo h hn hz

/-! ### Sets inside of a cell -/

def InsideView (T : TreeSpace Ω) (ε : ℝ) : ℕ → Ω → (ℂ → ℂ) → Set ST3.Sphere → Prop
  | 0, _, v, S => ∀ z ∈ S, ∃ u ∈ Metric.closedBall (0 : ℂ) 1, dist z (OnePoint.some (v u)) < ε
  | d + 1, ω, v, S => ∃ n, (S07.jumpEnumeration (T.path ω) n).isSome ∧
      InsideView T ε d (T.shift n ω) (v ∘ nmap T ω n) S

theorem inside_iff (T : TreeSpace Ω) (ε : ℝ) (S : Set ST3.Sphere) : ∀ (d : ℕ) (ω : Ω) (v v' : ℂ → ℂ), Her T d ω →
    EqOn v v' (Metric.closedBall 0 1) →
    ((∃ A ∈ cells T d ω, ∀ z ∈ S, ∃ u ∈ A, dist z (OnePoint.some (v u)) < ε) ↔ InsideView T ε d ω v' S)
  | 0, ω, v, v', _, hv => by
      simp only [cells, mem_singleton_iff, exists_eq_left, InsideView]
      refine forall₂_congr fun z _ => exists_congr fun u => and_congr_right fun hu => ?_
      rw [hv hu]
  | d + 1, ω, v, v', ⟨h1, h2⟩, hv => by
      simp only [cells, InsideView, mem_ofPred_eq]
      have key : ∀ n, (T.piece ω n).isSome → EqOn (v ∘ T.map ω n) (v' ∘ nmap T ω n) (Metric.closedBall 0 1) :=
        fun n hn z hz => by
          rw [Function.comp_apply, Function.comp_apply, hv (map_mapsTo h1 hn hz), nmap_eq T ω n hz]
      constructor
      · rintro ⟨A, ⟨n, hn, B, hB, rfl⟩, h⟩
        refine ⟨n, (piece_iff h1 n).1 hn, (inside_iff T ε S d _ _ _ (h2 n) (key n hn)).1 ⟨B, hB, fun z hz => ?_⟩⟩
        obtain ⟨_, ⟨u, hu, rfl⟩, h⟩ := h z hz
        exact ⟨u, hu, h⟩
      · rintro ⟨n, hn, h⟩
        have hn' := (piece_iff h1 n).2 hn
        obtain ⟨B, hB, h⟩ := (inside_iff T ε S d _ _ _ (h2 n) (key n hn')).2 h
        refine ⟨_, ⟨n, hn', B, hB, rfl⟩, fun z hz => ?_⟩
        obtain ⟨u, hu, h⟩ := h z hz
        exact ⟨_, ⟨u, hu, rfl⟩, h⟩

theorem insideOne_iff {T : TreeSpace Ω} {ε : ℝ} {d : ℕ} {ω : Ω} (h : Her T d ω) (S : Set ST3.Sphere) :
    InsideOne ε (cells T d ω) S ↔ InsideView T ε d ω id S :=
  inside_iff T ε S d ω id id h fun _ _ => rfl

/-- The jumps of the random path are events. -/
theorem measurable_slot {T : TreeSpace Ω} (hT : IsDiskTree T) (n : ℕ) :
    MeasurableSet {ω | (S07.jumpEnumeration (T.path ω) n).isSome} := by
  have h := ((P142.measurable_option_iff.1
    ((measurable_pi_apply n).comp P142.isJumpEnumeration.1)).comp hT.2.2.1).fst (measurableSet_singleton 1)
  convert h using 1
  ext ω
  simp only [mem_ofPred_eq, mem_preimage, Function.comp_apply, mem_singleton_iff, P142.code]
  split_ifs with h <;> simp [h]

/-- One closed cell, moving measurably, contains nearly a measurable family of sets: an event up to null sets. -/
theorem null_near {V : Ω → ℂ → ℂ} (hV : NiceView V) (μ : Measure Ω) [SFinite μ] {ε : ℝ} {A : Ω → Set ST3.Sphere}
    (hA : MeasurableSet {p : Ω × ST3.Sphere | p.2 ∈ A p.1}) :
    NullMeasurableSet {ω | ∀ z ∈ A ω, ∃ u ∈ Metric.closedBall (0 : ℂ) 1, dist z (OnePoint.some (V ω u)) < ε} μ := by
  let e : ℕ → S07.ClosedDisk := TopologicalSpace.denseSeq _
  have m : ∀ k, Measurable fun p : Ω × ST3.Sphere => dist p.2 (OnePoint.some (V p.1 (e k)) : ST3.Sphere) := fun k =>
    measurable_snd.dist (OnePoint.continuous_coe.measurable.comp ((hV.2 _).comp measurable_fst))
  have hE : MeasurableSet ({p : Ω × ST3.Sphere | p.2 ∈ A p.1} ∩
      ⋂ k, {p | ε ≤ dist p.2 (OnePoint.some (V p.1 (e k)) : ST3.Sphere)}) :=
    hA.inter (.iInter fun k => measurableSet_le measurable_const (m k))
  have h := (MoT.Pf.S18_N7m.nullMeasurableSet_proj μ hE).compl
  convert h using 1
  ext ω
  simp only [mem_ofPred_eq, mem_compl_iff, mem_inter_iff, mem_iInter, not_exists, not_and, not_forall, not_le]
  refine forall₂_congr fun z _ => ⟨fun ⟨u, hu, h⟩ => ?_, fun ⟨k, h⟩ => ⟨_, (e k).2, h⟩⟩
  have hc : Continuous fun w : S07.ClosedDisk => dist z (OnePoint.some (V ω w) : ST3.Sphere) :=
    continuous_const.dist (OnePoint.continuous_coe.comp ((hV.1 ω).comp continuous_subtype_val))
  obtain ⟨_, ⟨k, rfl⟩, hk⟩ := (TopologicalSpace.denseRange_denseSeq S07.ClosedDisk).inter_open_nonempty _
    (isOpen_lt hc continuous_const) ⟨⟨u, hu⟩, h⟩ |>.imp fun _ h => h.symm
  exact ⟨k, hk⟩

theorem null_inside {T : TreeSpace Ω} (hT : IsDiskTree T) (μ : Measure Ω) [SFinite μ] {ε : ℝ} {A : Ω → Set ST3.Sphere}
    (hA : MeasurableSet {p : Ω × ST3.Sphere | p.2 ∈ A p.1}) : ∀ (d : ℕ) {S : Ω → Ω} {V : Ω → ℂ → ℂ},
    Measurable S → NiceView V → NullMeasurableSet {ω | InsideView T ε d (S ω) (V ω) (A ω)} μ
  | 0, S, V, _, hV => null_near hV μ hA
  | d + 1, S, V, hS, hV => by
      have e : {ω | InsideView T ε (d + 1) (S ω) (V ω) (A ω)} = ⋃ n, (S ⁻¹' {ω | (S07.jumpEnumeration (T.path ω) n).isSome} ∩
          {ω | InsideView T ε d (T.shift n (S ω)) (V ω ∘ nmap T (S ω) n) (A ω)}) := by
        ext ω; simp [InsideView]
      rw [e]
      exact NullMeasurableSet.iUnion fun n => ((measurable_slot hT n).preimage hS).nullMeasurableSet.inter
        (null_inside hT μ hA d ((hT.2.2.2.1 n).comp hS) (hV.child hT hS n))

end CriticalFK.P484
