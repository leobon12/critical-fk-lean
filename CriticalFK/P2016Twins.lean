import CriticalFK.P2016Defs

/-! P2016. The assembly `P1987.twins_of` without `IsProper`. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal BigOperators
namespace CriticalFK.P2016
open I01 P1402 P1893 P1987
open P1302 (callers readsTarget stopStep)
open P1751 (requests)

/-- `P1893.TwinDrafts` for all charts, with the marks of the end of a ring. -/
def TwinAll : Prop := OnScales fun c bound P => ∃ ok : ℕ → RawChartKey c → Prop, Usual c P ok ∧ ∀ s, Generic c s →
  ∃ V, IsOpen V ∧ s ∈ V ∧ ∃ n₀ : ℕ, ∀ j ≥ n₀, ∀ k, KeyFine c (P j) k → ok j k → keyScales c (P j) k ∈ V →
    ∀ m x, boundedChartMarks c bound m → Draft c (P j) m x → codeAt c (P j) m x = c → keyOf c (P j) m x = k →
      ∀ j' ≥ n₀, ∀ k', KeyFine c (P j') k' → ok j' k' → keyScales c (P j') k' ∈ V →
        ∃ u' y, boundedChartMarks c bound (u',m.2) ∧ Draft c (P j') (u',m.2) y ∧ keyOf c (P j') (u',m.2) y = k' ∧ SameKind c (P j) m x (P j') (u',m.2) y

/-- The proof of `P1987.twins_of`. -/
theorem twins_of (hq : QuietKeys) (hk : KeySound) (ho : OwnBlueprint) (hm : MarksFit) (hn : NamesFit) (hl : LegalFit) (h1 : ReadOrder)
    (h2 : ReadParallel) (h3 : ReadKey) (hB : Build) (hO : Order) (hS : Settle) : TwinAll := by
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
        (ok1 j (keyOf c (P j) m x) ∧ ok2 j (keyOf c (P j) m x)) ∧ keyScales c (P j) (keyOf c (P j) m x) ∈ V n) ∧
      (n ≤ j' ∧ KeyFine c (P j') k' ∧ (ok1 j' k' ∧ ok2 j' k') ∧ keyScales c (P j') k' ∈ V n) ∧
      ∀ u' y, boundedChartMarks c bound (u', m.2) → Draft c (P j') (u', m.2) y → keyOf c (P j') (u', m.2) y = k' → ¬ SameKind c (P j) m x (P j') (u', m.2) y := by
    intro n
    obtain ⟨j, hj, k, g1, g2, g3, m, x, g4, g5, g6, g7, j', hj', k', g9, g10, g11, g12⟩ :=
      hno _ isOpen_interior (mem_interior_iff_mem_nhds.2 (hV.1.mem_of_mem (i := n) trivial)) n
    subst g7
    exact ⟨j, m, x, j', k', ⟨hj, g4, g5, g6, g1, g2, interior_subset g3⟩, ⟨hj', g9, g10, interior_subset g11⟩, g12⟩
  choose J M X J' K k1 k2 k3 using key
  have A : Approach c bound P (fun j k => ok1 j k ∧ ok2 j k) s J M X := ⟨tendsto_atTop_mono (fun n => (k1 n).1) tendsto_id,
    fun i => ⟨(k1 i).2.1, (k1 i).2.2.1, (k1 i).2.2.2.2.1, (k1 i).2.2.2.2.2.1⟩, hV.tendsto fun i => (k1 i).2.2.2.2.2.2⟩
  obtain ⟨φ, hφ, hkind⟩ := kinds (c := c) bound (P ∘ J) M X fun i => (k1 i).2.1
  have A' := A.sub hφ
  have A1 : Approach c bound P ok1 s (J ∘ φ) (M ∘ φ) (X ∘ φ) :=
    ⟨A'.late, fun i => ⟨(A'.good i).1, (A'.good i).2.1, (A'.good i).2.2.1, (A'.good i).2.2.2.1⟩, A'.near⟩
  have hlate : Tendsto J' atTop atTop := tendsto_atTop_mono (fun n => (k2 n).1) tendsto_id
  have hnear : Tendsto (fun i => keyScales c (P (J' i)) (K i)) atTop (𝓝 s) := hV.tendsto fun i => (k2 i).2.2.2
  have D₀ : Duel c bound P (fun j k => ok1 j k ∧ ok2 j k) s (J ∘ φ) (M ∘ φ) (X ∘ φ) (J' ∘ φ) (K ∘ φ) :=
    ⟨A', hkind, b1 s hs _ _ _ A1 hkind, fun i => (k1 (φ i)).2.2.2.1, hlate.comp hφ.tendsto_atTop,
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
    ⟨⟨hP _, hP _⟩, (k1 _).2.2.1, (k1 _).2.2.2.1, hk c hc _ (hP _) _ (k2 _).2.1.1, l1, l2, l3, l4, f1, f2, f3, e2, y1, y2, y3, y4⟩
  have E := h1 c hc _ _ _ _ _ _ _ _ _ S
  obtain ⟨p1, p2, p3, p4⟩ := h2 c hc _ _ _ _ _ _ _ _ _ S E
  have hD := hO c hc _ _ (hP _) (hP _) _ _ _ _ (k1 (χ i)).2.2.1 p1 p2 y1 p3 p4 y2 y3
  have q1 := h3 c hc _ _ _ _ _ _ _ _ _ S E hD
  exact k3 (χ i) u' y e1 hD q1 p1.kind

end CriticalFK.P2016
