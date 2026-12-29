import CriticalFK.P1491Sets
import CriticalFK.P1487Rim
import CriticalFK.P1287Gluing
import CriticalFK.P506Repair

/-! P1491: from the limit sets of the main half (`MainSets`) to connected sets in the finite disk at a fixed distance (`MainSep`). -/
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped Classical BigOperators ENNReal NNReal
namespace CriticalFK.P1491
open I01 P579

section Finite
variable {n : ℕ+} {M : ST1.Decorated n}

theorem range_closed (t : ST1.Flag n) : IsClosed (range (ST1.flagInclusion M.1.val t)) := by
  have : T2Space (ST1.FlagSphere M.1.val) := P70.flagSphere_t2 _
  exact (isCompact_range (P1287.flagInclusion_continuous _ t)).isClosed

theorem side_closed (t : ST1.Flag n) (i : Fin 3) :
    IsClosed (ST1.flagInclusion M.1.val t '' {p | ST1.barycentric p i = 0}) := by
  have : T2Space (ST1.FlagSphere M.1.val) := P70.flagSphere_t2 _
  have h1 : Continuous fun p : ST1.Triangle => ST1.barycentric p i := by
    fin_cases i <;> simp only [ST1.barycentric] <;> fun_prop
  exact ((isClosed_singleton.preimage h1).isCompact.image (P1287.flagInclusion_continuous _ t)).isClosed

theorem trace_closed (s : S03.TutteSide M) : IsClosed (tutteSideTrace M s) := by
  cases s with
  | inl t => exact side_closed t 1
  | inr q => exact (side_closed _ _).union (side_closed _ _)

theorem cell_closed (D : EmbeddedDisk M) : IsClosed D.cell := by
  have : T2Space (ST1.FlagSphere M.1.val) := P70.flagSphere_t2 _
  have : Finite (S03.DiskDart D.filling.2) := by
    rcases D.filling with ⟨p, D | D⟩
    · exact inferInstanceAs (Finite (Fin 0))
    · exact inferInstanceAs (Finite (ST1.Dart D.1))
  refine ((isClosed_iUnion_of_finite fun t => isClosed_iUnion_of_finite fun _ => range_closed t).union
    (isClosed_iUnion_of_finite fun a => trace_closed _)).union ?_
  by_cases h : D.filling.1 = 0
  · simp only [h, true_and]; exact isClosed_singleton
  · simp [h]

theorem slotTrace_nonempty (T : EmbeddedDisk M) (i : ℕ) : (T.slotTrace i).Nonempty := by
  rcases Nat.eq_zero_or_pos T.filling.1 with h | h
  · rw [P1487.point_tip h]; exact singleton_nonempty _
  · obtain ⟨a, ha⟩ := P490.bd_exists T.filling.2 h i
    rw [P1487.slotTrace_some ha]
    exact ⟨_, P506.sideOrigin_mem_trace M _⟩

/-- The arc at the slot itself is not empty. -/
theorem arc_nonempty (T : EmbeddedDisk M) (x : ℕ) (hq : 0 < T.filling.1) {k : ℝ} (hk : 0 ≤ k) :
    (T.arc x {i | (i : ℝ) ≤ k}).Nonempty := by
  obtain ⟨z, hz⟩ := slotTrace_nonempty T (x % T.filling.1)
  unfold EmbeddedDisk.arc
  refine ⟨z, mem_iUnion₂.2 ⟨x % T.filling.1, ⟨Nat.mod_lt _ hq, ?_⟩, hz⟩⟩
  have h1 : x % T.filling.1 + (T.filling.1 - x % T.filling.1) = T.filling.1 := by have := Nat.mod_lt x hq; omega
  simp only [h1, Nat.mod_self, Nat.zero_le, min_eq_left, mem_ofPred_eq, Nat.cast_zero]
  exact hk

theorem arc_mono (T : EmbeddedDisk M) (x : ℕ) {S S' : Set ℕ} (hS : S ⊆ S') : T.arc x S ⊆ T.arc x S' := by
  intro z hz
  unfold EmbeddedDisk.arc at hz ⊢
  obtain ⟨i, hi, hz⟩ := mem_iUnion₂.1 hz
  exact mem_iUnion₂.2 ⟨i, ⟨hi.1, hS hi.2⟩, hz⟩

theorem arc_cell (T : EmbeddedDisk M) (x : ℕ) (S : Set ℕ) : T.arc x S ⊆ T.cell := by
  intro z hz
  unfold EmbeddedDisk.arc at hz
  obtain ⟨i, -, hz⟩ := mem_iUnion₂.1 hz
  exact P1487.slotTrace_cell T i hz

/-- Every rim point is within `k` of the slot or beyond. -/
theorem arc_split (T : EmbeddedDisk M) (x : ℕ) (k : ℝ) :
    T.arc x univ ⊆ T.arc x {i | (i : ℝ) ≤ k} ∪ T.arc x {i | k < (i : ℝ)} := by
  intro z hz
  unfold EmbeddedDisk.arc at hz ⊢
  obtain ⟨i, hi, hz⟩ := mem_iUnion₂.1 hz
  rcases le_or_gt ((min ((i+(T.filling.1-x%T.filling.1))%T.filling.1) ((x+(T.filling.1-i))%T.filling.1) : ℕ) : ℝ) k with h | h
  · exact .inl (mem_iUnion₂.2 ⟨i, ⟨hi.1, h⟩, hz⟩)
  · exact .inr (mem_iUnion₂.2 ⟨i, ⟨hi.1, h⟩, hz⟩)
end Finite

section Distance
variable {Y : Type*} [PseudoMetricSpace Y]

theorem far_apart {N F : Set Y} (hN : IsCompact N) (hF : IsCompact F) [T2Space Y] (h : Disjoint N F) :
    ∃ a > 0, ∀ u ∈ N, ∀ v ∈ F, a ≤ dist u v := by
  obtain ⟨r, hr, H⟩ := exists_pos_forall_lt_edist hN hF.isClosed h
  refine ⟨r, by exact_mod_cast hr, fun u hu v hv => ?_⟩
  have := (H u hu v hv).le
  rw [edist_dist, ← ENNReal.ofReal_coe_nnreal] at this
  exact (ENNReal.ofReal_le_ofReal_iff dist_nonneg).1 this

/-- A closed bound passes to points of the closure where the chart is continuous. -/
theorem near_closure {Z : Type*} [TopologicalSpace Z] {C A : Set Z} (hC : IsClosed C) {g : Z → Y} (hg : ContinuousOn g C)
    (hA : A ⊆ C) {Q : Set Y} {ε ε' : ℝ} (hε : ε < ε') (h : ∀ p ∈ A, ∃ u ∈ Q, dist (g p) u < ε) :
    ∀ p ∈ closure A, ∃ u ∈ Q, dist (g p) u < ε' := by
  intro p hp
  have hpC := hC.closure_subset_iff.2 hA hp
  have hm : g p ∈ closure (g '' A) := (hg.mono (closure_minimal hA hC)).image_closure ⟨p, hp, rfl⟩
  obtain ⟨_, ⟨q, hq, rfl⟩, hd⟩ := Metric.mem_closure_iff.1 hm (ε' - ε) (by linarith)
  obtain ⟨u, hu, h1⟩ := h q hq
  exact ⟨u, hu, by linarith [dist_triangle (g p) (g q) u]⟩
end Distance

theorem unit_pos {r : ℝ} (hr : 1 < r) : 0 < unitPerimeter r := by
  unfold unitPerimeter; have := Real.log_pos hr; positivity

/-- `P579.Unpinched` for spread sets: no point is a bottleneck. -/
theorem unpinched_of {X : ℕ → Type*} [∀ n, TopologicalSpace (X n)] {C A B : ∀ n, Set (X n)} {h : ∀ n, X n → ST1.Sphere} {ψ : ℂ → ST1.Sphere}
    (hD : Disc C h ψ) (hA : Spread A h) (hB : Spread B h) (hAC : ∀ᶠ n in atTop, A n ⊆ C n) (hBC : ∀ᶠ n in atTop, B n ⊆ C n) :
    ∀ᶠ n in atTop, ∀ v ∈ C n, ∃ S, IsPreconnected S ∧ S ⊆ C n \ {v} ∧ (S ∩ A n).Nonempty ∧ (S ∩ B n).Nonempty := by
  obtain ⟨a, ha, hA⟩ := hA
  obtain ⟨b, hb, hB⟩ := hB
  obtain ⟨δ, hδ, H⟩ := hD.avoid (c := min a b / 2) (by positivity)
  filter_upwards [hA, hB, hAC, hBC, H] with n h1 h2 h3 h4 h5 v hv
  have pick : ∀ {c : ℝ} {p q : X n}, min a b ≤ c → c ≤ dist (h n p) (h n q) →
      min a b / 2 ≤ dist (h n p) (h n v) ∨ min a b / 2 ≤ dist (h n q) (h n v) := by
    intro c p q hc hpq
    by_contra hcon
    push Not at hcon
    have := dist_triangle_right (h n p) (h n q) (h n v)
    linarith
  obtain ⟨p, hp, q, hq, hpq⟩ := h1
  obtain ⟨p', hp', q', hq', hpq'⟩ := h2
  obtain ⟨x, hx, hxv⟩ : ∃ x ∈ A n, min a b / 2 ≤ dist (h n x) (h n v) :=
    (pick (min_le_left _ _) hpq).elim (fun h => ⟨p, hp, h⟩) fun h => ⟨q, hq, h⟩
  obtain ⟨y, hy, hyv⟩ : ∃ x ∈ B n, min a b / 2 ≤ dist (h n x) (h n v) :=
    (pick (min_le_right _ _) hpq').elim (fun h => ⟨p', hp', h⟩) fun h => ⟨q', hq', h⟩
  obtain ⟨T, hT, hT1, hxT, hyT, hT2⟩ := h5 x (h3 hx) y (h4 hy) v hv hxv hyv
  refine ⟨T, hT1, fun z hz => ⟨hT hz, ?_⟩, ⟨x, hxT, hx⟩, ⟨y, hyT, hy⟩⟩
  rintro rfl
  have := hT2 z hz
  rw [dist_self] at this
  linarith

variable {red : Bool} {e : PassageCase} {ρ : ℕ → ℝ} {y : ℕ → TargetedSample} {J : ∀ n, JoinedDisk (y n).main.1 (y n).main.2}
  {h : ∀ n, ST1.FlagSphere (ST1.representative (J n).sample.1).1.val → ST1.Sphere} {ψ : ℂ → ST1.Sphere} {N F : Set ST1.Sphere}

/-- **The main half with one constant.** -/
theorem main_sep (hD : Disc (fun n => (Coloured.interiorAt red (J n)).cell) h ψ) (hv : 0 < e.regime.v) (hρ : Tendsto ρ atTop atTop)
    (hc : ∀ n, ContinuousOn (h n) (Coloured.interiorAt red (J n)).cell)
    (hS : MainSets red e ρ y J h (ψ '' closedBall 0 1) N F)
    (h56 : e.hasHelper = true → Apart2 (fun n => nearArc red e (ρ n) (unitPerimeter (ρ n)) (y n) (J n) 5)
      (fun n => beyond red e (ρ n) (unitPerimeter (ρ n)) (y n) (J n) 6) h)
    (h68 : e.hasHelper = true → Apart2 (fun n => nearArc red e (ρ n) (unitPerimeter (ρ n)) (y n) (J n) 6)
      (fun n => beyond red e (ρ n) (unitPerimeter (ρ n)) (y n) (J n) 8) h) :
    ∃ ε > 0, ∀ᶠ n in atTop, MainSep red e (ρ n) (unitPerimeter (ρ n)) (y n) (J n) (h n) ε := by
  have imp : ∀ {p : ℝ → Prop}, (e.hasHelper = true → ∃ b > 0, p b) → ∃ b > 0, e.hasHelper = true → p b := fun {p} H => by
    by_cases hh : e.hasHelper = true
    · obtain ⟨b, hb, h⟩ := H hh; exact ⟨b, hb, fun _ => h⟩
    · exact ⟨1, one_pos, fun h => absurd h hh⟩
  obtain ⟨a, ha, hNF⟩ := far_apart hS.compact_near hS.compact_far hS.disj
  obtain ⟨b, hb, hb'⟩ := imp hS.arc_far
  obtain ⟨c, hc0, hc'⟩ := imp hS.arc_near
  obtain ⟨d, hd, hd'⟩ := imp h56
  obtain ⟨d₂, hd2, hd2'⟩ := imp h68
  obtain ⟨ε, hε, e1, e2, e3, e4, e5⟩ : ∃ ε > 0, 4 * ε ≤ a ∧ 4 * ε ≤ b ∧ 4 * ε ≤ c ∧ 4 * ε ≤ d ∧ 4 * ε ≤ d₂ :=
    ⟨min a (min b (min c (min d d₂))) / 4, by positivity, by
      have := min_le_left a (min b (min c (min d d₂))); linarith, by
      have := (min_le_right a _).trans (min_le_left b (min c (min d d₂))); linarith, by
      have := (min_le_right a _).trans ((min_le_right b _).trans (min_le_left c (min d d₂))); linarith, by
      have := (min_le_right a _).trans ((min_le_right b _).trans ((min_le_right c _).trans (min_le_left d d₂))); linarith, by
      have := (min_le_right a _).trans ((min_le_right b _).trans ((min_le_right c _).trans (min_le_right d d₂))); linarith⟩
  have dN : Dense (fun n => (Coloured.interiorAt red (J n)).cell) h N := fun u hu => hD.dense u (hS.sub_near hu)
  have dF : Dense (fun n => (Coloured.interiorAt red (J n)).cell) h F := fun u hu => hD.dense u (hS.sub_far hu)
  obtain ⟨δ, hδ, hN⟩ := thicken hD.linked dN hS.compact_near hS.conn_near.isPreconnected hS.conn_near.nonempty hε
  obtain ⟨δ', hδ', hF⟩ := thicken hD.linked dF hS.compact_far hS.conn_far.isPreconnected hS.conn_far.nonempty hε
  have hun := unpinched_of hD hS.spread_near hS.spread_far hS.near_cell (Eventually.of_forall fun _ => inter_subset_right)
  have har : ∀ᶠ n in atTop, e.hasHelper = true → ∀ p ∈ nearArc red e (ρ n) (unitPerimeter (ρ n)) (y n) (J n) 4, ∃ u ∈ N, dist (h n p) u < δ := by
    by_cases hh : e.hasHelper = true
    · exact (hS.arc hh δ hδ).mono fun n g _ => g
    · exact Eventually.of_forall fun n g => absurd g hh
  have all : ∀ {p : ℕ → Prop}, (e.hasHelper = true → ∀ᶠ n in atTop, p n) → ∀ᶠ n in atTop, e.hasHelper = true → p n := fun {p} H => by
    by_cases hh : e.hasHelper = true
    · exact (H hh).mono fun n g _ => g
    · exact Eventually.of_forall fun n g => absurd g hh
  refine ⟨ε, hε, ?_⟩
  filter_upwards [hN, hF, hun, har, hS.near δ hδ, hS.far δ' hδ', hS.wall, hS.near_cell, all hS.rim, all hb', all hc', all hd', all hd2',
    hρ.eventually_gt_atTop 1] with n gN gF gun gar g1 g2 g3 g4 g5 g6 g7 g8 g9 g10
  have hP := unit_pos g10
  have hvr : (0:ℝ) < e.regime.v := by exact_mod_cast hv
  refine ⟨g3, ?_⟩
  by_cases hh : e.hasHelper = true
  swap
  · obtain ⟨N', n1, n2, n3, n4⟩ := gN _ g4 g1
    obtain ⟨F', f1, f2, f3, f4⟩ := gF _ inter_subset_right g2
    refine ⟨N', F', n2, n3, n1, f2, f3, f1, fun _ v hv => ?_, fun x hx x' hx' => ?_, fun g => absurd g hh⟩
    · obtain ⟨S, s1, s2, s3, s4⟩ := gun v hv.1
      exact ⟨S, s1, s2, s3.mono (inter_subset_inter_right _ n3), s4.mono (inter_subset_inter_right _ f3)⟩
    · obtain ⟨u, hu, h1⟩ := n4 x hx
      obtain ⟨u', hu', h2⟩ := f4 x' hx'
      have := hNF u hu u' hu'
      have := dist_triangle4 u (h n x) (h n x') u'
      rw [dist_comm] at h1
      linarith
  replace gar := gar hh; replace g5 := g5 hh; replace g6 := g6 hh; replace g7 := g7 hh; replace g8 := g8 hh; replace g9 := g9 hh
  have g6' : ∀ p ∈ nearArc red e (ρ n) (unitPerimeter (ρ n)) (y n) (J n) 8, ∀ u ∈ F, b ≤ dist (h n p) u := g6
  have g7' : ∀ p ∈ beyond red e (ρ n) (unitPerimeter (ρ n)) (y n) (J n) 5, ∀ u ∈ N, c ≤ dist (h n p) u := g7
  have g8' : ∀ p ∈ nearArc red e (ρ n) (unitPerimeter (ρ n)) (y n) (J n) 5, ∀ q ∈ beyond red e (ρ n) (unitPerimeter (ρ n)) (y n) (J n) 6,
    d ≤ dist (h n p) (h n q) := g8
  have g9' : ∀ p ∈ nearArc red e (ρ n) (unitPerimeter (ρ n)) (y n) (J n) 6, ∀ q ∈ beyond red e (ρ n) (unitPerimeter (ρ n)) (y n) (J n) 8,
    d₂ ≤ dist (h n p) (h n q) := g9
  set P := unitPerimeter (ρ n)
  set C := (Coloured.interiorAt red (J n)).cell with hC
  set K := usedDisk red e (ρ n) (y n) (J n)
  have hCc : IsClosed C := cell_closed _
  have hKc : IsClosed K.cell := cell_closed _
  have hKC : K.cell ⊆ C := g5.sub
  have mono : ∀ {k k' : ℝ}, k ≤ k' → nearArc red e (ρ n) P (y n) (J n) k ⊆ nearArc red e (ρ n) P (y n) (J n) k' := fun {k k'} hk =>
    arc_mono _ _ fun i (hi : (i:ℝ) ≤ k * _ * P) => show (i:ℝ) ≤ k' * _ * P from hi.trans (by gcongr)
  have monb : ∀ {k k' : ℝ}, k ≤ k' → beyond red e (ρ n) P (y n) (J n) k' ⊆ beyond red e (ρ n) P (y n) (J n) k := fun {k k'} hk =>
    arc_mono _ _ fun i (hi : k' * _ * P < (i:ℝ)) => show k * _ * P < (i:ℝ) from lt_of_le_of_lt (by gcongr) hi
  have hAK : ∀ S, usedArc red e (ρ n) (y n) (J n) S ⊆ K.cell := fun S => arc_cell _ _ _
  have split : ∀ k : ℝ, usedArc red e (ρ n) (y n) (J n) univ ⊆ nearArc red e (ρ n) P (y n) (J n) k ∪ beyond red e (ρ n) P (y n) (J n) k :=
    fun k => arc_split _ _ _
  obtain ⟨N', n1, n2, n3, n4⟩ := gN (closure (nearMain red e (ρ n) P (y n) (J n)) ∪ nearArc red e (ρ n) P (y n) (J n) 4)
    (union_subset g4 ((hAK _).trans hKC)) (by rintro p (hp | hp); exacts [g1 p hp, gar p hp])
  obtain ⟨F', f1, f2, f3, f4⟩ := gF _ inter_subset_right g2
  -- points of the rim near the limit sets
  have rimN : ∀ x ∈ usedArc red e (ρ n) (y n) (J n) univ, (∃ u ∈ N, dist (h n x) u < 2 * ε) → x ∈ nearArc red e (ρ n) P (y n) (J n) 5 := by
    rintro x hx ⟨u, hu, hxu⟩
    refine (split 5 hx).resolve_right fun hx' => ?_
    have := g7' x hx' u hu; linarith
  have rimF : ∀ x ∈ usedArc red e (ρ n) (y n) (J n) univ, (∃ u ∈ F, dist (h n x) u < 2 * ε) → x ∈ beyond red e (ρ n) P (y n) (J n) 8 := by
    rintro x hx ⟨u, hu, hxu⟩
    refine (split 8 hx).resolve_left fun hx' => ?_
    have := g6' x hx' u hu; linarith
  have weak : ∀ {Q : Set ST1.Sphere} {x}, (∃ u ∈ Q, dist (h n x) u < ε) → ∃ u ∈ Q, dist (h n x) u < 2 * ε :=
    fun ⟨u, hu, h⟩ => ⟨u, hu, by linarith⟩
  have cutN : IsConnected (N' \ K.cell ∪ nearArc red e (ρ n) P (y n) (J n) 5) := by
    refine cut_connected n2.isPreconnected hKc g5.arc_near (fun x hx => ?_) ?_
    · refine rimN x (g5.outer ⟨closure_mono (sdiff_subset_sdiff_left n1) hx.1, hx.2⟩) ?_
      exact near_closure hCc (hc n) (sdiff_subset.trans n1) (by linarith) (fun p hp => n4 p hp.1) x hx.1
    · obtain ⟨p, hp⟩ : (nearArc red e (ρ n) P (y n) (J n) 4).Nonempty := by
        obtain ⟨p, hp⟩ := g5.arc_near.nonempty
        unfold nearArc usedArc EmbeddedDisk.arc at hp ⊢
        obtain ⟨i, ⟨hi, -⟩, -⟩ := mem_iUnion₂.1 hp
        exact arc_nonempty _ _ (by omega) (by positivity)
      exact ⟨p, n3 (.inr hp), hAK _ hp⟩
  have cutF : IsConnected (F' \ K.cell ∪ beyond red e (ρ n) P (y n) (J n) 8) := by
    refine cut_connected f2.isPreconnected hKc g5.arc_far (fun x hx => ?_) ?_
    · refine rimF x (g5.outer ⟨closure_mono (sdiff_subset_sdiff_left f1) hx.1, hx.2⟩) ?_
      exact near_closure hCc (hc n) (sdiff_subset.trans f1) (by linarith) (fun p hp => f4 p hp.1) x hx.1
    · obtain ⟨p, hp, hp'⟩ := g5.touch
      exact ⟨p, f3 ⟨hp, hKC (hAK _ hp')⟩, hAK _ hp'⟩
  have inN : closure (nearMain red e (ρ n) P (y n) (J n)) ∪ nearArc red e (ρ n) P (y n) (J n) 4 ⊆ N' \ K.cell ∪ nearArc red e (ρ n) P (y n) (J n) 5 := by
    rintro x (hx | hx)
    · by_cases hxK : x ∈ K.cell
      · exact .inr (rimN x (g5.near ⟨hx, hxK⟩) (weak (n4 x (n3 (.inl hx)))))
      · exact .inl ⟨n3 (.inl hx), hxK⟩
    · exact .inr (mono (by norm_num) hx)
  have inF : closure (farMain red e (ρ n) P (y n) (J n)) ∩ C ⊆ F' \ K.cell ∪ beyond red e (ρ n) P (y n) (J n) 8 := by
    intro x hx
    by_cases hxK : x ∈ K.cell
    · exact .inr (rimF x (g5.far ⟨hx.1, hxK⟩) (weak (f4 x (f3 hx))))
    · exact .inl ⟨f3 hx, hxK⟩
  have dA : ∀ x ∈ nearArc red e (ρ n) P (y n) (J n) 6, ∀ x' ∈ F' \ K.cell ∪ beyond red e (ρ n) P (y n) (J n) 8, ε ≤ dist (h n x) (h n x') := by
    rintro x hx x' (hx' | hx')
    · obtain ⟨u, hu, h1⟩ := f4 x' hx'.1
      have := g6' x (mono (by norm_num) hx) u hu
      have := dist_triangle (h n x) (h n x') u
      linarith
    · have := g9' x hx x' hx'; linarith
  refine ⟨_, _, cutN, subset_union_left.trans inN, union_subset (sdiff_subset.trans n1) ((hAK _).trans hKC), cutF, inF,
    union_subset (sdiff_subset.trans f1) ((hAK _).trans hKC), fun _ v hv => ?_, ?_, fun _ => ⟨subset_union_right.trans inN, dA, ?_, ?_, ?_⟩⟩
  · obtain ⟨S, s1, s2, s3, s4⟩ := gun v hv.1
    exact ⟨S, s1, s2, s3.mono (inter_subset_inter_right _ (subset_union_left.trans inN)), s4.mono (inter_subset_inter_right _ inF)⟩
  · rintro x (hx | hx) x' hx'
    · obtain ⟨u, hu, h1⟩ := n4 x hx.1
      rcases hx' with hx' | hx'
      · obtain ⟨u', hu', h2⟩ := f4 x' hx'.1
        have := hNF u hu u' hu'
        have := dist_triangle4 u (h n x) (h n x') u'
        rw [dist_comm] at h1
        linarith
      · have := g7' x' (monb (by norm_num) hx') u hu
        have := dist_triangle_left (h n x') u (h n x)
        linarith
    · exact dA x (mono (by norm_num) hx) x' hx'
  · rintro x ⟨hx | hx, hxK⟩
    · exact absurd hxK hx.2
    · exact hx
  · rintro x ⟨hx | hx, hxK⟩
    · exact absurd hxK hx.2
    · exact mono (by norm_num) hx
  · rintro x (hx | hx) x' hx'
    · obtain ⟨u, hu, h1⟩ := n4 x hx.1
      have := g7' x' (monb (by norm_num) hx') u hu
      have := dist_triangle_left (h n x') u (h n x)
      linarith
    · have := g8' x hx x' hx'; linarith

end CriticalFK.P1491
