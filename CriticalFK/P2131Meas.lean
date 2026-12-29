import CriticalFK.P2046Spot
import CriticalFK.P2131Rare

/-! P2131: whether two tiles are drawn within distance r of each other, is a Borel event (`near_measurable`); the proof is that of `P2046.spot_hits`. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2131
open I01 P1856

/-- The flags of a map, numbered. -/
abbrev Num (n : ℕ+) (i : ℕ) := i < Fintype.card (ST1.Flag n)
def flagNo {n : ℕ+} (i : ℕ) (h : Num n i) : ST1.Flag n := (Fintype.equivFin (ST1.Flag n)).symm ⟨i,h⟩

theorem flagNo_surj {n : ℕ+} (t : ST1.Flag n) : ∃ i h, flagNo i h = t :=
  ⟨_, (Fintype.equivFin (ST1.Flag n) t).2, (Fintype.equivFin (ST1.Flag n)).symm_apply_apply t⟩

/-- The set of the flag number i; empty, if there is no such flag. -/
def flagPart (i : ℕ) {n : ℕ+} (M : ST1.Decorated n) : Set (ST1.FlagSphere M.1.val) :=
  if h : Num n i then range (ST1.flagInclusion M.1.val (flagNo i h)) else ∅

theorem flagPart_compact (i : ℕ) {n : ℕ+} (M : ST1.Decorated n) : IsCompact (flagPart i M) := by
  unfold flagPart
  split_ifs with h
  · exact isCompact_range (P536.flag_continuous _ _)
  · exact isCompact_empty

abbrev MapCode := Σ k : ℕ, ST1.F (ST4.size k)

variable (C : Case)

/-- The drawn flag number i. -/
def drawn (j i : ℕ) (ω : C.Ω) : Set ST1.Sphere := C.drawing j ω '' flagPart i (ST1.representative (C.x.primary.finite j ω).2.1.1.1)

theorem drawn_compact (j i : ℕ) (ω : C.Ω) : IsCompact (drawn C j i ω) := (flagPart_compact i _).image (C.drawing j ω).continuous

variable (hf : ∀ j, Measurable (C.x.primary.finite j)) (hc : HasMeasurableCharts C.x.primary) (hs : Measurable C.x.sphere)
include hf hc hs

theorem drawn_hits (j i : ℕ) {O : Set ST1.Sphere} (hO : IsOpen O) : MeasurableSet {ω | (drawn C j i ω ∩ O).Nonempty} := by
  let K : C.Ω → Set ST1.Sphere := fun ω => C.x.primary.placement ω j '' flagPart i (ST1.representative (C.x.primary.finite j ω).2.1.1.1)
  have hg : Measurable fun ω => (⟨(C.x.primary.finite j ω).1,(C.x.primary.finite j ω).2.1.1.1⟩ : MapCode) :=
    (map_measurable fun k c => (⟨k,c⟩ : MapCode)).comp (P704.bareOf_measurable.comp (hf j))
  have h1 : ∀ B : Set ST1.Sphere, IsCompact B → MeasurableSet {s | (K s ∩ B).Nonempty} := fun B hB =>
    P536.hit_measurable C.x.primary j (hf j) (hc j).1 (fun d : MapCode => d.1) (fun d => d.2) (fun d => flagPart i (ST1.representative d.2))
      (fun d => flagPart_compact i _) id measurable_id _ hg _ (fun z => rfl) hB
  have h2 : Measurable fun s => P591.placesOf (K s) := by
    refine measurable_pi_iff.2 fun i => measurable_to_bool ?_
    obtain ⟨F,hF,hF',hFU,-⟩ := (P591.ballUnion_open i).exists_iUnion_isClosed
    have he : (fun s => P591.placesOf (K s) i) ⁻¹' {true} = ⋃ n, {s | (K s ∩ F n).Nonempty} := by
      ext z
      simp only [mem_preimage, P591.placesOf, mem_singleton_iff, decide_eq_true_eq, mem_iUnion, mem_ofPred_eq]
      rw [← hFU, inter_iUnion, nonempty_iUnion]
    rw [he]
    exact MeasurableSet.iUnion fun n => h1 _ (hF n).isCompact
  have h3 : Measurable fun s : C.Ω => P591.placesOf (gaugeMap C.g (C.x.sphere s).1 '' K s) := by
    have he : (fun s : C.Ω => P591.placesOf (gaugeMap C.g (C.x.sphere s).1 '' K s)) =
        fun s => P591.gaugeRead C.g ((C.x.sphere s).1,P591.placesOf (K s)) := funext fun s => P591.gaugeRead_eq _ _ _
    rw [he]
    exact (P591.gaugeRead_measurable C.g).comp ((measurable_fst.comp hs).prodMk h2)
  have hO' : IsOpen (C.move.symm ⁻¹' O) := hO.preimage C.move.symm.continuous
  have h4 : {s | (drawn C j i s ∩ O).Nonempty} =
      ⋃ i, ⋃ (_ : ballUnion i ⊆ C.move.symm ⁻¹' O), {s | P591.placesOf (gaugeMap C.g (C.x.sphere s).1 '' K s) i = true} := by
    ext s
    have h5 : drawn C j i s = C.move.symm '' (gaugeMap C.g (C.x.sphere s).1 '' K s) := by
      rw [image_image, image_image]; rfl
    simp only [mem_ofPred_eq, mem_iUnion, h5, P591.placesOf, decide_eq_true_eq]
    constructor
    · rintro ⟨-, ⟨y, hy, rfl⟩, hz⟩
      obtain ⟨i, h6, h7⟩ := P591.exists_ballUnion isCompact_singleton hO' (singleton_subset_iff.2 hz)
      exact ⟨i, h7, y, hy, h6 rfl⟩
    · rintro ⟨i, hi, y, hy, h6⟩
      exact ⟨_, ⟨y, hy, rfl⟩, hi h6⟩
  rw [h4]
  exact .iUnion fun i => .iUnion fun _ => ((measurable_pi_apply i).comp h3) (measurableSet_singleton true)

omit hf hc hs in
/-- Two compact sets within distance r, seen on balls around a dense sequence. -/
theorem near_iff {A B : Set ST1.Sphere} (hA : IsCompact A) (hB : IsCompact B) (r : ℝ) : (∃ x ∈ A, ∃ y ∈ B, dist x y ≤ r) ↔
    ∀ N : ℕ, ∃ i : ℕ, (A ∩ Metric.ball (TopologicalSpace.denseSeq ST1.Sphere i) (1 / ((N : ℝ) + 1))).Nonempty ∧
      (B ∩ Metric.ball (TopologicalSpace.denseSeq ST1.Sphere i) (r + 1 / ((N : ℝ) + 1))).Nonempty := by
  constructor
  · rintro ⟨x, hx, y, hy, hxy⟩ N
    obtain ⟨-, ⟨i, rfl⟩, hi⟩ := Metric.dense_iff.1 (TopologicalSpace.denseRange_denseSeq ST1.Sphere) x (1 / ((N : ℝ) + 1)) (by positivity) |>.imp fun _ h => And.symm h
    rw [Metric.mem_ball, dist_comm] at hi
    refine ⟨i, ⟨x, hx, hi⟩, y, hy, ?_⟩
    rw [Metric.mem_ball]
    linarith [dist_triangle_left y (TopologicalSpace.denseSeq ST1.Sphere i) x]
  · intro h
    obtain ⟨i, ⟨a, ha, -⟩, b, hb, -⟩ := h 0
    obtain ⟨⟨x, y⟩, ⟨hx, hy⟩, hm⟩ := (hA.prod hB).exists_isMinOn ⟨(a,b), ha, hb⟩ (f := fun p => dist p.1 p.2) continuous_dist.continuousOn
    refine ⟨x, hx, y, hy, le_of_forall_pos_le_add fun ε hε => ?_⟩
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt (half_pos hε)
    obtain ⟨i, ⟨a, ha, ha'⟩, b, hb, hb'⟩ := h N
    have h1 : dist x y ≤ dist a b := hm (show (a,b) ∈ A ×ˢ B from ⟨ha, hb⟩)
    rw [Metric.mem_ball] at ha' hb'
    linarith [dist_triangle_right a b (TopologicalSpace.denseSeq ST1.Sphere i)]

theorem near_measurable (j i i' : ℕ) (r : ℝ) : MeasurableSet {ω | ∃ x ∈ drawn C j i ω, ∃ y ∈ drawn C j i' ω, dist x y ≤ r} := by
  have e : {ω | ∃ x ∈ drawn C j i ω, ∃ y ∈ drawn C j i' ω, dist x y ≤ r} = ⋂ N : ℕ, ⋃ q : ℕ,
      {ω | (drawn C j i ω ∩ Metric.ball (TopologicalSpace.denseSeq ST1.Sphere q) (1 / ((N : ℝ) + 1))).Nonempty} ∩
      {ω | (drawn C j i' ω ∩ Metric.ball (TopologicalSpace.denseSeq ST1.Sphere q) (r + 1 / ((N : ℝ) + 1))).Nonempty} := by
    ext ω
    simp only [mem_iInter, mem_iUnion, mem_inter_iff, mem_ofPred_eq]
    exact near_iff (drawn_compact C j i ω) (drawn_compact C j i' ω) r
  rw [e]
  exact .iInter fun N => .iUnion fun q => (drawn_hits C hf hc hs j i Metric.isOpen_ball).inter (drawn_hits C hf hc hs j i' Metric.isOpen_ball)

/-- Two tiles whose flags are in the relation R are drawn within distance r. -/
theorem pair_measurable (R : ∀ k (c : ST1.F (ST4.size k)), ST1.Flag (ST4.size k) → ST1.Flag (ST4.size k) → Prop) (j : ℕ) (r : ℝ) :
    MeasurableSet {ω | ∃ t u : Fl C.x ω j, R _ (C.x.primary.finite j ω).2.1.1.1 t u ∧
      ∃ p q, dist (C.drawing j ω (ST1.flagInclusion (dec C.x ω j).1.val t p)) (C.drawing j ω (ST1.flagInclusion (dec C.x ω j).1.val u q)) ≤ r} := by
  have e : {ω | ∃ t u : Fl C.x ω j, R _ (C.x.primary.finite j ω).2.1.1.1 t u ∧
      ∃ p q, dist (C.drawing j ω (ST1.flagInclusion (dec C.x ω j).1.val t p)) (C.drawing j ω (ST1.flagInclusion (dec C.x ω j).1.val u q)) ≤ r} =
      ⋃ i : ℕ, ⋃ i' : ℕ, {ω | ∃ (h : Num _ i) (h' : Num _ i'), R _ (C.x.primary.finite j ω).2.1.1.1 (flagNo i h) (flagNo i' h')} ∩
        {ω | ∃ x ∈ drawn C j i ω, ∃ y ∈ drawn C j i' ω, dist x y ≤ r} := by
    ext ω
    simp only [mem_iUnion, mem_inter_iff, mem_ofPred_eq]
    constructor
    · rintro ⟨t, u, h1, p, q, h2⟩
      obtain ⟨i, h, rfl⟩ := flagNo_surj t
      obtain ⟨i', h', rfl⟩ := flagNo_surj u
      refine ⟨i, i', ⟨h, h', h1⟩, _, mem_image_of_mem _ ?_, _, mem_image_of_mem _ ?_, h2⟩
      · rw [flagPart, dite_eq_left h]; exact mem_range_self p
      · rw [flagPart, dite_eq_left h']; exact mem_range_self q
    · rintro ⟨i, i', ⟨h, h', h1⟩, -, ⟨a, ha, rfl⟩, -, ⟨b, hb, rfl⟩, h2⟩
      rw [flagPart, dite_eq_left h] at ha
      rw [flagPart, dite_eq_left h'] at hb
      obtain ⟨p, rfl⟩ := ha
      obtain ⟨q, rfl⟩ := hb
      exact ⟨_, _, h1, p, q, h2⟩
  rw [e]
  refine .iUnion fun i => .iUnion fun i' => MeasurableSet.inter ?_ (near_measurable C hf hc hs j i i' r)
  exact ((map_measurable fun k c => (∃ (h : Num _ i) (h' : Num _ i'), R k c (flagNo i h) (flagNo i' h'))).comp (P704.bareOf_measurable.comp (hf j))).setOf

end CriticalFK.P2131
