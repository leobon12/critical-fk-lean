import CriticalFK.P1987Usual
import CriticalFK.P1987Fit
import CriticalFK.P1987Row

/-! P1987. THE ASSEMBLY of Gap 7: if no neighbourhood of a typical scale s works, there are charts x_i and keys k'_i with the limit s for which
the twin does not exist; along a subsequence the x_i are of one kind; the blueprint of k'_i along x_i is legal, so it is the chart of a map y. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal BigOperators
namespace CriticalFK.P1987
open I01 P1402 P1893
open P1302 (callers readsTarget stopStep)
open P1751 (requests)
open P1752 (spots)

/-- A key of positive reference mass is sound. -/
def KeySound : Prop := ∀ c : FiniteChartCode, c.Separable → ∀ P : ℝ, 1 < P → ∀ k, completedReferenceLaw c P {k} ≠ 0 → Sound c k

/-- A good chart is drawn with the data of its own key. This is false for a single chart (a caller which is kept whole may have no old slot
but its source, then no target is allowed); near a typical scale it holds for all large i. -/
def OwnBlueprint : Prop := OnScales fun c bound P => ∀ ok, Quiet c P ok → ∀ s, Generic c s → ∀ J M X J' K, Duel c bound P ok s J M X J' K →
  ∀ᶠ i in atTop, ∃ B W, Legal c B W ∧ Drawn c (P (J i)) (M i) (X i) (P (J i)) (keyOf c (P (J i)) (M i) (X i)) B ∧ Aims c (X i) B W ∧
    ∀ a ∈ callers c, W.birth a = poolBirth (X i) a

/-- The marks can be put at the places of the keys k'_i. -/
def MarksFit : Prop := OnScales fun c bound P => ∀ ok, Quiet c P ok → ∀ s, Generic c s → ∀ J M X J' K, Duel c bound P ok s J M X J' K →
  ∀ᶠ i in atTop, ∃ u', boundedChartMarks c bound (u', (M i).2) ∧ Marked c (P (J i)) (M i) (X i) (P (J' i)) (K i) (u', (M i).2)

/-- The ranks select the same jumps. -/
def NamesFit : Prop := OnScales fun c bound P => ∀ ok, Quiet c P ok → ∀ s, Generic c s → ∀ J M X J' K, Duel c bound P ok s J M X J' K →
  ∀ᶠ i in atTop, ∀ B, Drawn c (P (J i)) (M i) (X i) (P (J' i)) (K i) B → Selects c B ∧ Ranked c (P (J i)) (M i) (X i) (P (J' i)) (K i) B ∧
    S03.centralWindow B.runs.length B.runs.sum

/-- What is fixed along a subsequence: the entry which each reader takes, and the order of the pieces of each caller. -/
def Fixes (c : FiniteChartCode) (Q : ℕ → ℝ) (M : ℕ → MosaicMarks) (X : ℕ → PalmSample) (ι : S12.Address → ℕ) (L : S12.Address → List ℕ) : Prop :=
  (∀ i a, readsTarget c a → targetPoolIndex (X i) a = some (ι a)) ∧ ∀ i, ∀ a ∈ callers c, Row c (Q i) (M i) (X i) a (stopStep c (X i) (Q i) (M i) a) (L a)

/-- The blueprints of the keys k'_i are legal, if those of the charts x_i are. -/
def LegalFit : Prop := OnScales fun c bound P => ∀ ok, Quiet c P ok → ∀ s, Generic c s → ∀ J M X J' K, Duel c bound P ok s J M X J' K →
  ∀ ι L, Fixes c (fun i => P (J i)) M X ι L →
  ∀ (B : ℕ → Blueprint) (W : ℕ → Views), (∀ i, Legal c (B i) (W i) ∧ Drawn c (P (J i)) (M i) (X i) (P (J i)) (keyOf c (P (J i)) (M i) (X i)) (B i) ∧
    Aims c (X i) (B i) (W i) ∧ ∀ a ∈ callers c, (W i).birth a = poolBirth (X i) a) →
  ∀ᶠ i in atTop, ∃ B' W', Legal c B' W' ∧ Drawn c (P (J i)) (M i) (X i) (P (J' i)) (K i) B' ∧ Aims c (X i) B' W' ∧
    ∀ a ∈ callers c, W'.birth a = poolBirth (X i) a

theorem Duel.sub {c : FiniteChartCode} {bound : ℕ} {P : ℕ → ℝ} {ok : ℕ → RawChartKey c → Prop} {s : ChartScales} {J : ℕ → ℕ} {M : ℕ → MosaicMarks}
    {X : ℕ → PalmSample} {J' : ℕ → ℕ} {K : ℕ → RawChartKey c} (H : Duel c bound P ok s J M X J' K) {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hf : Firm c (fun i => P (J (φ i))) (M ∘ φ) (X ∘ φ)) : Duel c bound P ok s (J ∘ φ) (M ∘ φ) (X ∘ φ) (J' ∘ φ) (K ∘ φ) :=
  ⟨H.chart.sub hφ, fun _ _ => H.kind _ _, hf, fun _ => H.code _, fun _ => H.proper _, H.late.comp hφ.tendsto_atTop, fun _ => H.good _,
    H.near.comp hφ.tendsto_atTop⟩

/-- The entry of a reader is a mark of the code. -/
theorem index_mark {c : FiniteChartCode} {P : ℝ} {m : MosaicMarks} {x : PalmSample} (hc : codeAt c P m x = c) {a : S12.Address} (hr : readsTarget c a) {n : ℕ}
    (h : targetPoolIndex x a = some n) : (poolBirth x a, n + 1) ∈ c.key.marks := by
  have e : c.key.marks = chartMarkKeys x c.key.requests := (congrArg (fun d : FiniteChartCode => d.key.marks) hc).symm
  obtain ⟨q, hq, rfl, h1, h2⟩ := hr
  rw [e, chartMarkKeys, List.mem_dedup, List.mem_flatMap]
  refine ⟨q, hq, ?_⟩
  have h3 : (poolBirth x q.address, n + 1) ∈ callerMarkKeys x q.address := by simp [callerMarkKeys, h]
  cases q with
  | central t u => exact (h2 t u rfl).elim
  | terminal a t =>
    cases t with
    | start => exact (h1 rfl).elim
    | _ => exact h3
  | _ => exact h3

/-- **Along a subsequence entries and orders are fixed.** -/
theorem fixes_ex {c : FiniteChartCode} (Q : ℕ → ℝ) (M : ℕ → MosaicMarks) (X : ℕ → PalmSample) (hD : ∀ i, Draft c (Q i) (M i) (X i))
    (hc : ∀ i, codeAt c (Q i) (M i) (X i) = c) (hi : ∀ i a, readsTarget c a → ∃ n, targetPoolIndex (X i) a = some n) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ ι L, Fixes c (Q ∘ φ) (M ∘ φ) (X ∘ φ) ι L := by
  have hR : ∀ i a, ∃ L, a ∈ callers c → Row c (Q i) (M i) (X i) a (stopStep c (X i) (Q i) (M i) a) L := fun i a => by
    by_cases ha : a ∈ callers c
    · obtain ⟨L, h⟩ := row_of (hD i) (hc i) ha; exact ⟨L, fun _ => h⟩
    · exact ⟨[], fun h => (ha h).elim⟩
  choose R hR using hR
  let N := (requests c).length
  let S : ℕ → Set (S12.Address × ℕ) := fun i => {q | readsTarget c q.1 ∧ targetPoolIndex (X i) q.1 = some q.2}
  have f0 : ({a | readsTarget c a} : Set S12.Address).Finite := (callers c).finite_toSet.subset fun a ha => reads_mem ha
  have f1 : ({n | ∃ q ∈ c.key.marks, q.2 = n + 1} : Set ℕ).Finite := by
    refine ((c.key.marks.map fun q => q.2 - 1).finite_toSet).subset ?_
    rintro n ⟨q, hq, h⟩
    exact List.mem_map.2 ⟨q, hq, by simp [h]⟩
  have f2 : {l : List ℕ | l.length ≤ N ∧ ∀ j ∈ l, j < N}.Finite := by
    refine ((finite_le_nat N).biUnion fun n _ => finite_lists (finite_lt_nat N) n).subset ?_
    rintro l ⟨h1, h2⟩
    exact mem_biUnion (x := l.length) h1 ⟨rfl, h2⟩
  obtain ⟨φ, h1, h2⟩ := subseq_of_finite (fun i => (S i, (callers c).map (R i))) ((f0.prod f1).finite_subsets.prod (finite_lists f2 (callers c).length))
    fun i => ⟨fun q hq => ⟨hq.1, _, index_mark (hc i) hq.1 hq.2, rfl⟩, by simp, fun l hl => by
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hl
      have h := hR i a ha
      have hlt : ∀ j ∈ R i a, j < N := fun j hj => by obtain ⟨r, h3, -⟩ := h.kind j hj; exact (List.getElem?_eq_some_iff.1 h3).1
      refine ⟨?_, hlt⟩
      have := (h.nodup.subperm (l₂ := List.range N) fun j hj => List.mem_range.2 (hlt j hj)).length_le
      simpa using this⟩
  refine ⟨φ, h1, fun a => (targetPoolIndex (X (φ 0)) a).getD 0, R (φ 0), fun i a ha => ?_, fun i a ha => ?_⟩
  · obtain ⟨n, hn⟩ := hi (φ 0) a ha
    have h3 : (a, n) ∈ S (φ i) := by rw [(Prod.mk.inj (h2 i 0)).1]; exact ⟨ha, hn⟩
    exact h3.2.trans (by simp only [hn, Option.getD_some])
  · have h3 := List.map_inj_left.1 (Prod.mk.inj (h2 i 0)).2 a ha
    rw [← h3]; exact hR (φ i) a ha

/-- A map which plays the blueprint of k' along the chart x, at the marks m'. -/
structure Scene (c : FiniteChartCode) (P : ℝ) (m : MosaicMarks) (x : PalmSample) (P' : ℝ) (k' : RawChartKey c) (m' : MosaicMarks) (B : Blueprint)
    (W : Views) (y : PalmSample) : Prop where
  scale : 1 < P ∧ 1 < P'
  chart : Draft c P m x
  code : codeAt c P m x = c
  proper : H22.IsProper (spots c x P m)
  sound : Sound c k'
  legal : Legal c B W
  drawn : Drawn c P m x P' k' B
  aims : Aims c x B W
  birth : ∀ a ∈ callers c, W.birth a = poolBirth x a
  select : Selects c B
  ranked : Ranked c P m x P' k' B
  window : S03.centralWindow B.runs.length B.runs.sum
  marked : Marked c P m x P' k' m'
  up : y.2.2.2 = false
  aimed : P1920.Aimed c y
  seeds : ∀ q, 0 < y.2.1.2 q ∧ y.2.1.2 q < 1
  plays : Plays c B W y

/-- The map shows the requests at the places of k'. -/
def ReadOrder : Prop := ∀ (c : FiniteChartCode), c.Separable → ∀ P m x P' k' m' B W y, Scene c P m x P' k' m' B W y →
  Echo c P m x P' k' m' y

/-- Then it is parallel to x. -/
def ReadParallel : Prop := ∀ (c : FiniteChartCode), c.Separable → ∀ P m x P' k' m' B W y, Scene c P m x P' k' m' B W y → Echo c P m x P' k' m' y →
  Parallel c P m x P' m' y ∧ P1300.SidesBalanced c P' y m' ∧ 0 < palmBlue y ∧ S03.centralWindow (palmBlue y) (palmRed y)

/-- Then it has the key k'. -/
def ReadKey : Prop := ∀ (c : FiniteChartCode), c.Separable → ∀ P m x P' k' m' B W y, Scene c P m x P' k' m' B W y → Echo c P m x P' k' m' y →
  Draft c P' m' y → keyOf c P' m' y = k' ∧ H22.IsProper (spots c y P' m') ∧
    P1752.Twin c (keyOf c P m x) (m.2, spots c x P m) k' (m'.2, spots c y P' m')

theorem twins_of (hq : QuietKeys) (hk : KeySound) (ho : OwnBlueprint) (hm : MarksFit) (hn : NamesFit) (hl : LegalFit) (h1 : ReadOrder)
    (h2 : ReadParallel) (h3 : ReadKey) (hB : Build) (hO : Order) (hS : Settle) : TwinDrafts := by
  intro c hc bound P hP hlim
  obtain ⟨ok1, a1, b1⟩ := hS c hc bound P hP hlim
  obtain ⟨ok2, a2, b2⟩ := quiet_of hq c hc bound P hP hlim
  have hQ : Quiet c P fun j k => ok1 j k ∧ ok2 j k := ⟨b2.small.mono fun j hj k h => hj k h.2, fun v hv q => (b2.free v hv q).mono fun j hj k h => hj k h.2⟩
  refine ⟨fun j k => ok1 j k ∧ ok2 j k, a1.and a2, fun s hs => ?_⟩
  by_contra hno
  push Not at hno
  obtain ⟨V, hV⟩ := (𝓝 s).exists_antitone_basis
  have key : ∀ n : ℕ, ∃ (j : ℕ) (m : MosaicMarks) (x : PalmSample) (j' : ℕ) (k' : RawChartKey c),
      (n ≤ j ∧ boundedChartMarks c bound m ∧ Draft c (P j) m x ∧ codeAt c (P j) m x = c ∧ KeyFine c (P j) (keyOf c (P j) m x) ∧
        (ok1 j (keyOf c (P j) m x) ∧ ok2 j (keyOf c (P j) m x)) ∧ keyScales c (P j) (keyOf c (P j) m x) ∈ V n ∧ H22.IsProper (spots c x (P j) m)) ∧
      (n ≤ j' ∧ KeyFine c (P j') k' ∧ (ok1 j' k' ∧ ok2 j' k') ∧ keyScales c (P j') k' ∈ V n) ∧
      ∀ u' y, boundedChartMarks c bound (u', m.2) → Draft c (P j') (u', m.2) y → keyOf c (P j') (u', m.2) y = k' →
        H22.IsProper (spots c y (P j') (u', m.2)) →
        P1752.Twin c (keyOf c (P j) m x) (m.2, spots c x (P j) m) k' (m.2, spots c y (P j') (u', m.2)) → ¬ SameKind c (P j) m x (P j') (u', m.2) y := by
    intro n
    obtain ⟨j, hj, k, g1, g2, g3, m, x, g4, g5, g6, g7, g8, j', hj', k', g9, g10, g11, g12⟩ :=
      hno _ isOpen_interior (mem_interior_iff_mem_nhds.2 (hV.1.mem_of_mem (i := n) trivial)) n
    subst g7
    exact ⟨j, m, x, j', k', ⟨hj, g4, g5, g6, g1, g2, interior_subset g3, g8⟩, ⟨hj', g9, g10, interior_subset g11⟩, g12⟩
  choose J M X J' K k1 k2 k3 using key
  have A : Approach c bound P (fun j k => ok1 j k ∧ ok2 j k) s J M X := ⟨tendsto_atTop_mono (fun n => (k1 n).1) tendsto_id,
    fun i => ⟨(k1 i).2.1, (k1 i).2.2.1, (k1 i).2.2.2.2.1, (k1 i).2.2.2.2.2.1⟩, hV.tendsto fun i => (k1 i).2.2.2.2.2.2.1⟩
  obtain ⟨φ, hφ, hkind⟩ := kinds (c := c) bound (P ∘ J) M X fun i => (k1 i).2.1
  have A' := A.sub hφ
  have A1 : Approach c bound P ok1 s (J ∘ φ) (M ∘ φ) (X ∘ φ) :=
    ⟨A'.late, fun i => ⟨(A'.good i).1, (A'.good i).2.1, (A'.good i).2.2.1, (A'.good i).2.2.2.1⟩, A'.near⟩
  have hlate : Tendsto J' atTop atTop := tendsto_atTop_mono (fun n => (k2 n).1) tendsto_id
  have hnear : Tendsto (fun i => keyScales c (P (J' i)) (K i)) atTop (𝓝 s) := hV.tendsto fun i => (k2 i).2.2.2
  have D₀ : Duel c bound P (fun j k => ok1 j k ∧ ok2 j k) s (J ∘ φ) (M ∘ φ) (X ∘ φ) (J' ∘ φ) (K ∘ φ) :=
    ⟨A', hkind, b1 s hs _ _ _ A1 hkind, fun i => (k1 (φ i)).2.2.2.1, fun i => (k1 (φ i)).2.2.2.2.2.2.2, hlate.comp hφ.tendsto_atTop,
      fun i => ⟨(k2 (φ i)).2.1, (k2 (φ i)).2.2.1⟩, hnear.comp hφ.tendsto_atTop⟩
  obtain ⟨N, hN⟩ := eventually_atTop.1 (ho c hc bound P hP hlim _ hQ s hs _ _ _ _ _ D₀)
  have hσ : StrictMono fun i => i + N := fun i j h => Nat.add_lt_add_right h N
  -- entries and orders are fixed along a further subsequence
  obtain ⟨ψ, hψ, ι, L, hL⟩ := fixes_ex (fun i => P (J (φ (i + N)))) (fun i => M (φ (i + N))) (fun i => X (φ (i + N))) (fun i => (k1 (φ (i + N))).2.2.1)
    (fun i => (k1 (φ (i + N))).2.2.2.1) fun i a ha => by
      obtain ⟨B, W, -, -, h, -⟩ := hN (i + N) (Nat.le_add_left _ _)
      obtain ⟨n, v, h, -⟩ := h a ha
      exact ⟨n, h⟩
  have hρ : StrictMono fun i => ψ i + N := hσ.comp hψ
  obtain ⟨χ, hχ⟩ : ∃ χ : ℕ → ℕ, χ = fun i => φ (ψ i + N) := ⟨_, rfl⟩
  have D : Duel c bound P (fun j k => ok1 j k ∧ ok2 j k) s (J ∘ χ) (M ∘ χ) (X ∘ χ) (J' ∘ χ) (K ∘ χ) := by
    rw [hχ]; exact D₀.sub hρ (b1 s hs _ _ _ (A1.sub hρ) fun _ _ => hkind _ _)
  have hL' : Fixes c (fun i => P ((J ∘ χ) i)) (M ∘ χ) (X ∘ χ) ι L := by rw [hχ]; exact hL
  have hBW : ∀ i, ∃ B W, Legal c B W ∧ Drawn c (P (J (χ i))) (M (χ i)) (X (χ i)) (P (J (χ i))) (keyOf c (P (J (χ i))) (M (χ i)) (X (χ i))) B ∧
      Aims c (X (χ i)) B W ∧ ∀ a ∈ callers c, W.birth a = poolBirth (X (χ i)) a := by rw [hχ]; exact fun i => hN (ψ i + N) (Nat.le_add_left _ _)
  choose B W hBW using hBW
  obtain ⟨i, ⟨B', W', l1, l2, l3, l4⟩, ⟨u', e1, e2⟩, e3⟩ := ((hl c hc bound P hP hlim _ hQ s hs _ _ _ _ _ D ι L hL' B W hBW).and
    ((hm c hc bound P hP hlim _ hQ s hs _ _ _ _ _ D).and (hn c hc bound P hP hlim _ hQ s hs _ _ _ _ _ D))).exists
  obtain ⟨f1, f2, f3⟩ := e3 B' l2
  obtain ⟨y, y1, y2, y3, y4⟩ := hB c B' W' l1 f1 f3
  have S : Scene c (P (J (χ i))) (M (χ i)) (X (χ i)) (P (J' (χ i))) (K (χ i)) (u', (M (χ i)).2) B' W' y :=
    ⟨⟨hP _, hP _⟩, (k1 _).2.2.1, (k1 _).2.2.2.1, (k1 _).2.2.2.2.2.2.2, hk c hc _ (hP _) _ (k2 _).2.1.1, l1, l2, l3, l4, f1, f2, f3, e2, y1, y2, y3, y4⟩
  have E := h1 c hc _ _ _ _ _ _ _ _ _ S
  obtain ⟨p1, p2, p3, p4⟩ := h2 c hc _ _ _ _ _ _ _ _ _ S E
  have hD := hO c hc _ _ (hP _) (hP _) _ _ _ _ (k1 (χ i)).2.2.1 p1 p2 y1 p3 p4 y2 y3
  obtain ⟨q1, q2, q3⟩ := h3 c hc _ _ _ _ _ _ _ _ _ S E hD
  exact k3 (χ i) u' y e1 hD q1 q2 q3 p1.kind

end CriticalFK.P1987
