import CriticalFK.P484Jump
import CriticalFK.P484Open

/-! P484: nearness of the explorations is an event up to null sets, for a fixed placement. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P484
open S48

variable {Ω : Type} [MeasurableSpace Ω]

theorem tree_iff (T : TreeSpace Ω) (ε : ℝ) : ∀ (d : ℕ) (x : FDisk) (cell : S03.DiskDart x.1.2 → Set ST3.Sphere)
    (ω : Ω) (v v' : ℂ → ℂ), Her T d ω → EqOn v v' (Metric.closedBall 0 1) →
    (TreeNear T ε d x cell ω v ↔ TN T ε d x cell ω v')
  | 0, x, cell, ω, v, v', _, hv => by
      simp only [TreeNear, TN]
      refine and_congr_right fun _ => forall_congr' fun a => forall₂_congr fun z _ => exists_congr fun u =>
        and_congr_right fun hu => ?_
      rw [hv hu]
  | d + 1, x, cell, ω, v, v', ⟨h1, h2⟩, hv => by
      simp only [TreeNear, TN]
      have key : ∀ n, (T.piece ω n).isSome → EqOn (v ∘ T.map ω n) (v' ∘ nmap T ω n) (Metric.closedBall 0 1) :=
        fun n hn z hz => by
          rw [Function.comp_apply, Function.comp_apply, hv (map_mapsTo h1 hn hz), nmap_eq T ω n hz]
      have hs : ∀ n, n ∈ dom T ε ω → (T.piece ω n).isSome := fun n hn => (piece_iff h1 n).2 hn.1
      refine and_congr (and_congr_right fun _ => forall_congr' fun a => forall₂_congr fun z _ => exists_congr fun u =>
        and_congr_right fun hu => by rw [hv hu]) (exists_congr fun b => exists_congr fun w => exists_congr fun l =>
        and_congr_right fun _ => and_congr_right fun _ => ?_)
      constructor
      · rintro ⟨m, m1, m2, m3, m4⟩
        have hf := finite_dom m1 fun n => (m4 n).imp fun p hp => hp.1
        have hf' : {n : ℕ | ∃ c, T.piece ω n = some c ∧ ε ≤ c.perimeter}.Finite := Set.finite_coe_iff.1 hf
        let m' : ℕ →₀ ℕ := Finsupp.onFinset hf'.toFinset
          (fun n => if h : ∃ c, T.piece ω n = some c ∧ ε ≤ c.perimeter then m ⟨n, h⟩ else 0) fun n hn => by
            by_contra h0
            exact hn (dite_eq_right fun h => h0 ((Set.Finite.mem_toFinset _).2 h))
        have e : ∀ n (hn : n ∈ dom T ε ω), m' n = m ⟨n, (mem_dom h1 n).2 hn⟩ := fun n hn =>
          dite_eq_left ((mem_dom h1 n).2 hn)
        refine ⟨m', fun n n' hn hn' h => ?_, fun n hn => ?_, fun i p hp h => m3 i p hp fun n hn => ?_, fun n hn => ?_⟩
        · rw [e n hn, e n' hn'] at h
          exact congrArg Subtype.val (m1 h)
        · rw [e n hn]
          exact (slot_near_iff h1 (hs n hn)).1 fun c hc => m2 ⟨n, _⟩ c hc
        · have hd := (mem_dom h1 n.val).1 n.2
          exact h n.val hd ((e _ hd).trans hn)
        · rw [e n hn]
          obtain ⟨p, hp, hsize, h⟩ := m4 ⟨n, (mem_dom h1 n).2 hn⟩
          exact ⟨p, hp, (piece_size_near_iff h1 (hs n hn) _ ε).1 hsize,
            (tree_iff T ε d _ _ _ _ _ (h2 n) (key n (hs n hn))).1 h⟩
      · rintro ⟨m, m1, m2, m3, m4⟩
        refine ⟨fun n => m n.val, fun n n' h => Subtype.ext (m1 _ _ ((mem_dom h1 _).1 n.2) ((mem_dom h1 _).1 n'.2) h),
          fun n c hc => ?_, fun i p hp h => m3 i p hp fun n hn => h ⟨n, (mem_dom h1 n).2 hn⟩, fun n => ?_⟩
        · have hd := (mem_dom h1 n.val).1 n.2
          exact (slot_near_iff h1 (hs _ hd)).2 (m2 _ hd) c hc
        · have hd := (mem_dom h1 n.val).1 n.2
          obtain ⟨p, hp, hsize, h⟩ := m4 _ hd
          exact ⟨p, hp, (piece_size_near_iff h1 (hs _ hd) _ ε).2 hsize,
            (tree_iff T ε d _ _ _ _ _ (h2 _) (key _ (hs _ hd))).2 h⟩

instance countable_piece (D : S08.Filling) : Countable (Piece D) := by
  have h : ∀ F : S08.Filling, Countable (S03.DiskDart F.2 → S03.DiskDart D.2) := fun F => inferInstance
  refine Function.Injective.countable (f := fun p : Piece D =>
    (⟨p.filling, p.dart⟩ : Σ F : S08.Filling, S03.DiskDart F.2 → S03.DiskDart D.2)) ?_
  rintro ⟨a, b⟩ ⟨a', b'⟩ h
  cases h; rfl

theorem countable_step : Countable F14.Step := by
  refine Function.Injective.countable (f := fun s : F14.Step =>
    (match s with | .bridge s j => (S07.toBool (S08.continuumSide s), .inl j) | .face s r => (S07.toBool (S08.continuumSide s), .inr r) :
      Bool × (ℕ ⊕ List ℕ))) ?_
  rintro (⟨s, j⟩ | ⟨s, r⟩) (⟨s', j'⟩ | ⟨s', r'⟩) h <;> cases s <;> cases s' <;>
    simp_all [S07.toBool, S08.continuumSide]

theorem countable_sides : Countable S08.SideLengths := by
  refine Function.Injective.countable (f := fun s : S08.SideLengths => (s.left, s.right)) ?_
  rintro ⟨a, b⟩ ⟨a', b'⟩ h
  simp_all

theorem measurable_totalArea : Measurable LoopDisk.totalArea := by
  have h : Measurable fun y : LoopDisk => (y.1.1.2.1 : Measure ℂ) :=
    measurable_subtype_coe.comp measurable_fst.fst.snd.fst
  exact ((Measure.measurable_coe MeasurableSet.univ).comp h).ennreal_toReal

theorem measurableSet_dom {T : TreeSpace Ω} (hT : IsDiskTree T) (ε : ℝ) (n : ℕ) :
    MeasurableSet {ω | n ∈ dom T ε ω} :=
  (measurable_slot hT n).inter (measurableSet_le measurable_const ((P156.measurable_jumpSize n).comp hT.2.2.1))

theorem null_imp {μ : Measure Ω} {A B : Set Ω} (hA : MeasurableSet A) (hB : NullMeasurableSet B μ) :
    NullMeasurableSet {ω | ω ∈ A → ω ∈ B} μ := by
  have : {ω | ω ∈ A → ω ∈ B} = Aᶜ ∪ B := by ext ω; simp [imp_iff_not_or]
  rw [this]; exact hA.compl.nullMeasurableSet.union hB

theorem null_all {ι : Sort*} [Countable ι] {μ : Measure Ω} {P : ι → Ω → Prop}
    (h : ∀ i, NullMeasurableSet {ω | P i ω} μ) : NullMeasurableSet {ω | ∀ i, P i ω} μ := by
  have : {ω | ∀ i, P i ω} = ⋂ i, {ω | P i ω} := by ext; simp
  rw [this]; exact .iInter h

theorem null_ex {ι : Sort*} [Countable ι] {μ : Measure Ω} {P : ι → Ω → Prop}
    (h : ∀ i, NullMeasurableSet {ω | P i ω} μ) : NullMeasurableSet {ω | ∃ i, P i ω} μ := by
  have : {ω | ∃ i, P i ω} = ⋃ i, {ω | P i ω} := by ext; simp
  rw [this]; exact .iUnion h

theorem null_const {μ : Measure Ω} (p : Prop) : NullMeasurableSet {_ω : Ω | p} μ := (MeasurableSet.const p).nullMeasurableSet

theorem null_base {T : TreeSpace Ω} (hT : IsDiskTree T) (μ : Measure Ω) [SFinite μ] {ε : ℝ} (x : FDisk)
    {cell : S03.DiskDart x.1.2 → Set ST3.Sphere} (hc : ∀ a, MeasurableSet (cell a)) {S : Ω → Ω} {V : Ω → ℂ → ℂ}
    (hS : Measurable S) (hV : NiceView V) : NullMeasurableSet {ω | |finiteArea x - (T.disk (S ω)).totalArea| < ε ∧
      ∀ a, ∀ z ∈ cell a, ∃ u ∈ Metric.closedBall (0 : ℂ) 1, dist z (OnePoint.some (V ω u)) < ε} μ :=
  (measurableSet_lt (measurable_const.sub (measurable_totalArea.comp (hT.2.1.comp hS))).abs
    measurable_const).nullMeasurableSet.inter (null_all fun a => null_near hV μ (A := fun _ => cell a) (measurable_snd (hc a)))

theorem null_TN {T : TreeSpace Ω} (hT : IsDiskTree T) (μ : Measure Ω) [IsFiniteMeasure μ] {ε : ℝ} (hε : 0 < ε) :
    ∀ (d : ℕ) (x : FDisk) (cell : S03.DiskDart x.1.2 → Set ST3.Sphere) (_ : ∀ a, MeasurableSet (cell a))
      (S : Ω → Ω) (V : Ω → ℂ → ℂ), Measurable S → NiceView V →
      NullMeasurableSet {ω | TN T ε d x cell (S ω) (V ω)} μ
  | 0, x, cell, hc, S, V, hS, hV => null_base hT μ x hc hS hV
  | d + 1, x, cell, hc, S, V, hS, hV => by
      have := countable_step
      have := countable_sides
      have hp := hT.2.2.1.comp hS
      have hd : ∀ n, MeasurableSet {ω | n ∈ dom T ε (S ω)} := fun n => hS (measurableSet_dom hT ε n)
      refine (null_base hT μ x hc hS hV).inter (null_ex fun b => null_ex fun w => null_ex fun l =>
        (null_const _).inter ((null_pathNear hp hε _ b w).inter (null_ex fun m => ?_)))
      refine (null_all fun n => null_all fun n' => null_imp (hd n) (null_imp (hd n') (null_const _))).inter
        ((null_all fun n => null_imp (hd n) (measurable_slotNear hp ε _ b w (m n) n).nullMeasurableSet).inter
        ((null_all fun i => null_all fun p => ?_).inter (null_all fun n => null_imp (hd n) (null_ex fun p => null_ex fun hp => ?_))))
      · by_cases h : l[i]? = some p
        · simp only [h, true_imp_iff]
          have e : {ω | (∀ n, n ∈ dom T ε (S ω) → m n ≠ i) → (p.filling.1 : ℝ) / x.1.1 < 2 * ε} =
              {ω | ∀ n, n ∈ dom T ε (S ω) → m n ≠ i}ᶜ ∪ {_ω | (p.filling.1 : ℝ) / x.1.1 < 2 * ε} := by
            ext ω; exact imp_iff_not_or
          rw [e]
          exact (null_all fun n => null_imp (hd n) (null_const _)).compl.union (null_const _)
        · simp only [h, false_imp_iff]; exact null_const True
      · refine (measurableSet_lt (measurable_const.sub
          ((P156.measurable_jumpSize n).comp (hT.2.2.1.comp hS))).abs measurable_const).nullMeasurableSet.inter ?_
        exact null_TN hT μ hε d (p.filling, childTape x.2 (m n)) (fun a => cell (p.dart a)) (fun a => hc _)
          (fun ω => T.shift n (S ω)) (fun ω => V ω ∘ nmap T (S ω) n) ((hT.2.2.2.1 n).comp hS) (hV.child hT hS n)

end CriticalFK.P484
