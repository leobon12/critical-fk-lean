import CriticalFK.P1663Modes
import CriticalFK.P967Disks

/-! P1663: `Sound` is an event, and one step: if the detached disk of rank `i` is fine and sound at `a`, then the root is sound at `i :: a`. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1663
open I01 P1193

/-- The node is there. -/
def Has (t : S12.PrimaryInput) (a : S12.Address) : Prop := (t a).isRight = true

theorem paths_some {t : S12.PrimaryInput} {a : S12.Address} {p : S12.SidePath} :
    paths t a = some p ↔ Has t a ∧ P967.nodePath (t a) = p := by
  unfold paths Has
  cases h : t a <;> simp

theorem sound_iff (ρ : ℝ) (k : ℕ) (t : S12.PrimaryInput) (a : S12.Address) : Sound ρ k (paths t) a ↔
    (Has t [] ∧ total (P967.nodePath (t [])) 0 = k) ∧
    (Has t a ∧ ρ * k ≤ total (P967.nodePath (t a)) 0 ∧ ρ * total (P967.nodePath (t a)) 0 ≤ k ∧
      ∀ s : Fin 2, ρ * total (P967.nodePath (t a)) 0 ≤ 2 * P967.nodePath (t a) 0 s + 1) ∧
    ∀ b i, b ++ [i] <+: a → Has t b ∧ Has t (b ++ [i]) ∧ Shut (P967.nodePath (t b)) (P967.nodePath (t (b ++ [i]))) := by
  unfold Sound
  simp only [paths_some]
  refine and_congr ⟨?_, ?_⟩ (and_congr ⟨?_, ?_⟩ (forall_congr' fun b => forall_congr' fun i => imp_congr_right fun _ => ⟨?_, ?_⟩))
  · rintro ⟨p, ⟨h, rfl⟩, h2⟩; exact ⟨h, h2⟩
  · rintro ⟨h, h2⟩; exact ⟨_, ⟨h, rfl⟩, h2⟩
  · rintro ⟨p, ⟨h, rfl⟩, h2⟩; exact ⟨h, h2⟩
  · rintro ⟨h, h2⟩; exact ⟨_, ⟨h, rfl⟩, h2⟩
  · rintro ⟨p, q, ⟨h, rfl⟩, ⟨h', rfl⟩, h2⟩; exact ⟨h, h', h2⟩
  · rintro ⟨h, h', h2⟩; exact ⟨_, _, ⟨h, rfl⟩, ⟨h', rfl⟩, h2⟩

theorem coord_measurable (a : S12.Address) (t : ℝ≥0) (s : Fin 2) :
    Measurable fun T : S12.PrimaryInput => P967.nodePath (T a) t s :=
  (measurable_pi_iff.1 ((WithLp.measurable_ofLp 2 (Fin 2 → ℝ)).comp ((GMCTilings.CadlagPath.measurable_eval t).comp
    (P967.nodePath_continuous.measurable.comp (measurable_pi_apply a)))) s)

theorem total_measurable (a : S12.Address) (t : ℝ≥0) : Measurable fun T : S12.PrimaryInput => total (P967.nodePath (T a)) t :=
  (((coord_measurable a t 0).add (coord_measurable a t 1)).const_mul 2).add_const 2

theorem mall {X : Type*} [MeasurableSpace X] {ι : Sort*} [Countable ι] {p : ι → X → Prop} (h : ∀ i, MeasurableSet {x | p i x}) :
    MeasurableSet {x | ∀ i, p i x} := by
  convert MeasurableSet.iInter h using 1; ext; simp

theorem mex {X : Type*} [MeasurableSpace X] {ι : Sort*} [Countable ι] {p : ι → X → Prop} (h : ∀ i, MeasurableSet {x | p i x}) :
    MeasurableSet {x | ∃ i, p i x} := by
  convert MeasurableSet.iUnion h using 1; ext; simp

theorem mand {X : Type*} [MeasurableSpace X] {p q : X → Prop} (h : MeasurableSet {x | p x}) (h' : MeasurableSet {x | q x}) :
    MeasurableSet {x | p x ∧ q x} := h.inter h'

theorem has_measurable (a : S12.Address) : MeasurableSet {T : S12.PrimaryInput | Has T a} := by
  have h : MeasurableSet (range (Sum.inr : S12.PrimaryNode → Unit ⊕ S12.PrimaryNode)) := measurableSet_range_inr
  have hm : Measurable fun T : S12.PrimaryInput => T a := measurable_pi_apply a
  have e : {T : S12.PrimaryInput | Has T a} = (fun T : S12.PrimaryInput => T a) ⁻¹' range Sum.inr := by
    ext T
    change (T a).isRight = true ↔ T a ∈ range Sum.inr
    cases T a <;> simp
  rw [e]; exact hm h

theorem sound_measurable (ρ : ℝ) (k : ℕ) (a : S12.Address) : MeasurableSet {t : S12.PrimaryInput | Sound ρ k (paths t) a} := by
  simp only [sound_iff]
  refine mand (mand (has_measurable _) (measurableSet_eq_fun (total_measurable _ _) measurable_const)) (mand ?_ ?_)
  · exact mand (has_measurable a) (mand (measurableSet_le measurable_const (total_measurable _ _))
      (mand (measurableSet_le ((total_measurable _ _).const_mul _) measurable_const)
        (mall fun s => measurableSet_le ((total_measurable _ _).const_mul _) (((coord_measurable _ _ s).const_mul 2).add_const 1))))
  · refine mall fun b => mall fun i => mall fun _ => mand (has_measurable _) (mand (has_measurable _) ?_)
    exact mex fun N => mall fun n => mall fun _ => measurableSet_lt ((total_measurable _ _).add_const 2) (total_measurable _ _)

theorem mode_measurable (k : ℕ) : Measurable (slotMode k) := by
  refine measurable_const.prodMk (measurable_const.prodMk ((measurable_pi_iff.2 fun j => ?_).prodMk (measurable_pi_iff.2 fun j => ?_)))
  · exact (measurable_of_countable fun n : ℕ => (.inr (if n < k then (n : ℝ) / k else 1) : Unit ⊕ ℝ)).comp (measurable_pi_apply j)
  · have h : Measurable fun σ : ℕ → ℕ => (σ j.unpair.1, σ j.unpair.2) := (measurable_pi_apply _).prodMk (measurable_pi_apply _)
    exact (measurable_of_countable fun n : ℕ × ℕ => (.inr (if min n.1 k ≤ min n.2 k then 0 else 1) : Unit ⊕ ℕ)).comp h

/-- The bad event of an entry, jointly in list and disk. -/
theorem bad_measurable (ρ : ℝ) (k n : ℕ) (a : S12.Address) : MeasurableSet {z : (ℕ → ℕ) × S48.FanInput |
    ¬ Sound ρ k (paths (P564.entryTree 2 z.2.1 z.2.2 (slotMode n z.1))) a} :=
  ((P564.entryTree_measurable 2).comp (measurable_snd.prodMk ((mode_measurable n).comp measurable_fst)))
    (sound_measurable ρ k a).compl

theorem bad_measurable' (ρ : ℝ) (k : ℕ) (m : EntryMode) (a : S12.Address) : MeasurableSet {z : S48.FanInput |
    ¬ Sound ρ k (paths (P564.entryTree 2 z.1 z.2 m)) a} :=
  ((P564.entryTree_measurable 2).comp (measurable_id.prodMk measurable_const)) (sound_measurable ρ k a).compl

/-! ### One step -/

/-- The path of the root. -/
def rootPath (q : Word) : S12.SidePath := P661.sidesPath 2 fun j => (S08.runLengths q.1 (q.2.take j)).getD q.1

theorem total_sides (c : ℕ → S08.SideLengths) (t : ℝ≥0) :
    total (P661.sidesPath 2 c) t = (c ⌊t / P163.clockMesh 2⌋₊).perimeter := by
  unfold total S08.SideLengths.perimeter
  rw [P661.sidesPath_apply (by norm_num)]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  push_cast; ring

theorem total_root (q : Word) : total (rootPath q) 0 = q.1.perimeter := by
  rw [rootPath, total_sides]
  simp [S08.runLengths]

theorem side_root (q : Word) : rootPath q 0 0 = q.1.left / 2 ∧ rootPath q 0 1 = q.1.right / 2 := by
  rw [rootPath, P661.sidesPath_apply (by norm_num)]
  simp [S08.runLengths]

theorem shut_root {q : Word} (h : (S08.runLengths q.1 q.2).isSome) {p : S12.SidePath} (hp : (survivor q : ℝ) + 2 < total p 0) :
    Shut (rootPath q) p := by
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 h
  have hm : 0 < P163.clockMesh 2 := P163.clockMesh_pos (by norm_num)
  obtain ⟨N, hN⟩ := exists_nat_ge ((q.2.length : ℝ≥0) * P163.clockMesh 2)
  refine ⟨N, fun n hn => ?_⟩
  have h1 : q.2.length ≤ ⌊(n : ℝ≥0) / P163.clockMesh 2⌋₊ := by
    refine Nat.le_floor ?_
    rw [le_div_iff₀ hm]
    exact hN.trans (by exact_mod_cast hn)
  rw [rootPath, total_sides, List.take_of_length_le h1, hc, Option.getD_some]
  simpa [survivor, hc] using hp

theorem sound_step {k : ℕ} {q : Word} {i : ℕ} {a : S12.Address} {T T' : S12.Address → Option S12.SidePath} {ρ₁ ρ₂ : ℝ} {E : Set ℕ} {n : ℕ}
    (h1 : 0 < ρ₁) (h1' : ρ₁ ≤ 1) (h2 : 0 < ρ₂) (hk : q.1.perimeter = k) (hr : T [] = some (rootPath q)) (hT : ∀ a, T (i :: a) = T' a)
    (hf : FineN n ρ₁ k E i q) (hs : Sound ρ₂ (P909.sizeAt q (P909.pick q i)) T' a) : Sound (ρ₁ * ρ₂) k T (i :: a) := by
  obtain ⟨f1, -, f2, f3, f4, -⟩ := hf
  obtain ⟨⟨p0, s1, s2⟩, ⟨p, s3, s4, s5, s6⟩, s7⟩ := hs
  set k' := P909.sizeAt q (P909.pick q i)
  have ht : 0 ≤ total p 0 := (by positivity : 0 ≤ ρ₂ * (k' : ℝ)).trans s4
  refine ⟨⟨_, hr, by rw [total_root, hk]⟩, ⟨p, (hT a).trans s3, ?_, ?_, fun s => ?_⟩, fun b j hb => ?_⟩
  · calc ρ₁ * ρ₂ * k = ρ₂ * (ρ₁ * k) := by ring
      _ ≤ ρ₂ * k' := by gcongr
      _ ≤ _ := s4
  · calc ρ₁ * ρ₂ * total p 0 = ρ₁ * (ρ₂ * total p 0) := by ring
      _ ≤ ρ₁ * k' := by gcongr
      _ ≤ _ := f4
  · refine le_trans ?_ (s6 s)
    calc ρ₁ * ρ₂ * total p 0 ≤ 1 * ρ₂ * total p 0 := by gcongr
      _ = _ := by ring
  · cases b with
    | nil =>
      obtain rfl : j = i := by simpa using hb
      refine ⟨_, p0, hr, (hT []).trans s1, shut_root f1 ?_⟩
      rw [s2]; exact_mod_cast f2
    | cons l b =>
      rw [List.cons_append, List.cons_prefix_cons] at hb
      obtain ⟨rfl, hb⟩ := hb
      obtain ⟨p1, p2, g1, g2, g3⟩ := s7 b j hb
      exact ⟨p1, p2, (hT b).trans g1, (hT _).trans g2, g3⟩

theorem sound_nil {k : ℕ} {q : Word} {T : S12.Address → Option S12.SidePath} {ρ : ℝ} (h1 : ρ ≤ 1) (hk : q.1.perimeter = k)
    (hr : T [] = some (rootPath q)) (hs : ∀ s, ρ * k ≤ q.1.get s + 1) : Sound ρ k T [] := by
  have hk0 : (0:ℝ) ≤ k := Nat.cast_nonneg k
  refine ⟨⟨_, hr, by rw [total_root, hk]⟩, ⟨_, hr, ?_, ?_, fun s => ?_⟩, fun b j hb => by simp at hb⟩
  · rw [total_root, hk]; nlinarith
  · rw [total_root, hk]; nlinarith
  · rw [total_root, hk]
    fin_cases s
    · have := hs .left
      simp only [S08.SideLengths.get] at this
      change _ ≤ 2 * rootPath q 0 0 + 1
      rw [(side_root q).1]; linarith
    · have := hs .right
      simp only [S08.SideLengths.get] at this
      change _ ≤ 2 * rootPath q 0 1 + 1
      rw [(side_root q).2]; linarith

/-- What `Splits` says about paths. -/
theorem splits_root {k : ℕ} {m : EntryMode} {x : S48.FanInput} {q : Word} {y : ℕ → S48.FanInput} (h : Splits k m x q y) :
    paths (P564.entryTree 2 x.1 x.2 m) [] = some (rootPath q) := by
  unfold paths
  rw [(h.2 2).1]
  rfl

theorem splits_child {k : ℕ} {m : EntryMode} {x : S48.FanInput} {q : Word} {y : ℕ → S48.FanInput} (h : Splits k m x q y) {i : ℕ}
    (h1 : i < q.2.length) (h2 : survivor q < P909.sizeAt q (P909.pick q i)) (a : S12.Address) :
    paths (P564.entryTree 2 x.1 x.2 m) (i :: a) =
      paths (P564.entryTree 2 (y (P909.pick q i)).1 (y (P909.pick q i)).2 (childMode k m q (P909.pick q i))) a := by
  unfold paths
  rw [(h.2 2).2 i h1 h2 a]
  cases P564.entryTree 2 (y (P909.pick q i)).1 (y (P909.pick q i)).2 (childMode k m q (P909.pick q i)) a <;> rfl

end CriticalFK.P1663
