import CriticalFK.P1893Seq
import CriticalFK.P594Topology

/-! P1893. **THE ASSEMBLY**: the surgery from its pieces.
(1) Twins: if the claim fails near a typical scale s, there are charts x_i with the code c and twins y_i without this code, all with scales → s.
Along a subsequence they are of one kind, and the loose targets can be chosen alike; then the sequence x_0, y_0, x_1, y_1, ... is regular, its
code settles, so y_i has the code c for large i.
(2) Exchange: write the new lists on the tape, then exchange the nuisance data. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal BigOperators
namespace CriticalFK.P1893
open I01 P1299 P1402
open P1302 (callers setTape)
open P1751 (requests npart npMass Even)
open P1752 (spots Twin)
open H22 (IsProper Live layout hidden pool box)

/-- Twins with the right code, at typical maps. -/
def TwinCharts (c : FiniteChartCode) (bound : ℕ) (P : ℕ → ℝ) (ok : ℕ → RawChartKey c → Prop) (V : Set ChartScales) (n₀ : ℕ) : Prop :=
  ∀ j ≥ n₀, ∀ m x, boundedChartMarks c bound m → Draft c (P j) m x → codeAt c (P j) m x = c →
    KeyFine c (P j) (keyOf c (P j) m x) → ok j (keyOf c (P j) m x) → keyScales c (P j) (keyOf c (P j) m x) ∈ V → IsProper (spots c x (P j) m) →
      ∀ j' ≥ n₀, ∀ k', KeyFine c (P j') k' → ok j' k' → keyScales c (P j') k' ∈ V →
        ∃ u' y, boundedChartMarks c bound (u',m.2) ∧ Draft c (P j') (u',m.2) y ∧ codeAt c (P j') (u',m.2) y = c ∧ keyOf c (P j') (u',m.2) y = k' ∧
          IsProper (spots c y (P j') (u',m.2)) ∧ Twin c (keyOf c (P j) m x) (m.2, spots c x (P j) m) k' (m.2, spots c y (P j') (u',m.2))

theorem inter_comp {α β : Type*} (P : α → β) (f g : ℕ → α) : (fun i => P (inter f g i)) = inter (P ∘ f) (P ∘ g) := by
  funext i; unfold inter; split_ifs <;> rfl

/-- **Half (1).** -/
theorem twin_charts (hS : Settle) (hT : TwinDrafts) (hM : Matched) (hp : PortsSettle) (ht : TransportsSettle) :
    OnScales fun c bound P => ∃ ok : ℕ → RawChartKey c → Prop, Usual c P ok ∧ ∀ s, Generic c s →
      ∃ V, IsOpen V ∧ s ∈ V ∧ ∃ n₀, TwinCharts c bound P ok V n₀ := by
  intro c hc bound P hP hlim
  obtain ⟨ok1, a1, b1⟩ := hS c hc bound P hP hlim
  obtain ⟨ok2, a2, b2⟩ := hT c hc bound P hP hlim
  refine ⟨fun j k => ok1 j k ∧ ok2 j k, a1.and a2, fun s hs => ?_⟩
  obtain ⟨V0, hV0, hs0, n0, h0⟩ := b2 s hs
  have b1 := b1 s hs
  by_contra hno
  push Not at hno
  obtain ⟨B, hB⟩ := (𝓝 s).exists_antitone_basis
  have hV : ∀ n, IsOpen (interior (B n) ∩ V0) ∧ s ∈ interior (B n) ∩ V0 := fun n =>
    ⟨isOpen_interior.inter hV0, mem_interior_iff_mem_nhds.2 (hB.1.mem_of_mem trivial), hs0⟩
  have key : ∀ n : ℕ, ∃ (j : ℕ) (m : MosaicMarks) (x : PalmSample) (j' : ℕ) (u' : Seeds) (y : PalmSample),
      (n ≤ j ∧ boundedChartMarks c bound m ∧ Draft c (P j) m x ∧ codeAt c (P j) m x = c ∧ KeyFine c (P j) (keyOf c (P j) m x) ∧
        ok1 j (keyOf c (P j) m x) ∧ keyScales c (P j) (keyOf c (P j) m x) ∈ B n) ∧
      (n ≤ j' ∧ boundedChartMarks c bound (u', m.2) ∧ Draft c (P j') (u', m.2) y ∧ KeyFine c (P j') (keyOf c (P j') (u', m.2) y) ∧
        ok1 j' (keyOf c (P j') (u', m.2) y) ∧ keyScales c (P j') (keyOf c (P j') (u', m.2) y) ∈ B n) ∧
      SameKind c (P j) m x (P j') (u', m.2) y ∧
      ∀ z, Draft c (P j') (u', m.2) z → keyOf c (P j') (u', m.2) z = keyOf c (P j') (u', m.2) y →
        spots c z (P j') (u', m.2) = spots c y (P j') (u', m.2) → codeAt c (P j') (u', m.2) z ≠ c := by
    intro n
    have h1 := hno _ (hV n).1 (hV n).2 (max n n0)
    unfold TwinCharts at h1
    push Not at h1
    obtain ⟨j, hj, m, x, g1, g2, g3, g4, g5, g6, g7, j', hj', k', g8, g9, g10, g11⟩ := h1
    obtain ⟨u', y, e1, e2, e3, e4, e5, e6⟩ := h0 j (le_trans (le_max_right _ _) hj) _ g4 g5.2 g6.2 m x g1 g2 g3 rfl g7 j'
      (le_trans (le_max_right _ _) hj') k' g8 g9.2 g10.2
    refine ⟨j, m, x, j', u', y, ⟨le_trans (le_max_left _ _) hj, g1, g2, g3, g4, g5.1, interior_subset g6.1⟩,
      ⟨le_trans (le_max_left _ _) hj', e1, e2, e3 ▸ g8, e3 ▸ g9.1, e3 ▸ interior_subset g10.1⟩, e6, fun z z1 z2 z3 z4 => ?_⟩
    exact g11 u' z e1 z1 z4 (z2.trans e3) (z3 ▸ e4) (z3 ▸ e5)
  choose J M X J' U Y k1 k2 k3 k4 using key
  have A : Approach c bound P ok1 s J M X := ⟨tendsto_atTop_mono (fun n => (k1 n).1) tendsto_id,
    fun i => ⟨(k1 i).2.1, (k1 i).2.2.1, (k1 i).2.2.2.2.1, (k1 i).2.2.2.2.2.1⟩, hB.tendsto fun i => (k1 i).2.2.2.2.2.2⟩
  have A' : Approach c bound P ok1 s J' (fun i => (U i, (M i).2)) Y := ⟨tendsto_atTop_mono (fun n => (k2 n).1) tendsto_id,
    fun i => ⟨(k2 i).2.1, (k2 i).2.2.1, (k2 i).2.2.2.1, (k2 i).2.2.2.2.1⟩, hB.tendsto fun i => (k2 i).2.2.2.2.2⟩
  obtain ⟨ψ, hψ, hk⟩ := kinds (c := c) bound (P ∘ J) M X fun i => (k1 i).2.1
  have F := b1 _ _ _ ((A.sub hψ).mix (A'.sub hψ)) (by
    have := alike_mix (c := c) (Q := P ∘ J ∘ ψ) (Q' := P ∘ J' ∘ ψ) (M := M ∘ ψ) (M' := (fun i => (U i, (M i).2)) ∘ ψ) (X := X ∘ ψ) (X' := Y ∘ ψ)
      hk fun i => k3 (ψ i)
    rw [← inter_comp P] at this
    exact this)
  rw [inter_comp P] at F
  obtain ⟨φ, hφ, u, hu, hL⟩ := hM c hc _ _ _ _ _ _ F
  have hθ : StrictMono (ψ ∘ φ) := hψ.comp hφ
  have A'' : Approach c bound P ok1 s (J' ∘ ψ ∘ φ) ((fun i => (U i, (M i).2)) ∘ ψ ∘ φ) (fun i => setTape (Y (ψ (φ i))) (u i)) := by
    have := A'.sub hθ
    refine ⟨this.late, fun i => ⟨(this.good i).1, (hu i).draft, ?_, ?_⟩, this.near.congr fun i => ?_⟩
    · have h1 := (this.good i).2.2.1
      have h2 := (hu i).key
      dsimp only [Function.comp_apply] at h1 h2 ⊢
      rw [h2]; exact h1
    · have h1 := (this.good i).2.2.2
      have h2 := (hu i).key
      dsimp only [Function.comp_apply] at h1 h2 ⊢
      rw [h2]; exact h1
    · have h2 := (hu i).key
      dsimp only [Function.comp_apply] at h2 ⊢
      rw [h2]
  have F' := b1 _ _ _ ((A.sub hθ).mix A'') (by
    have := alike_mix (c := c) (Q := P ∘ J ∘ ψ ∘ φ) (Q' := P ∘ J' ∘ ψ ∘ φ) (M := M ∘ ψ ∘ φ) (M' := (fun i => (U i, (M i).2)) ∘ ψ ∘ φ)
      (X := X ∘ ψ ∘ φ) (X' := fun i => setTape (Y (ψ (φ i))) (u i)) (fun i j => hk (φ i) (φ j)) fun i => (k3 (ψ (φ i))).trans (hu i).kind
    rw [← inter_comp P] at this
    exact this)
  rw [inter_comp P] at F'
  have hfix := code_settles hp ht hc F' hL
  have e : (fun j => codeAt c (inter (P ∘ J ∘ ψ ∘ φ) (P ∘ J' ∘ ψ ∘ φ) j) (inter (M ∘ ψ ∘ φ) ((fun i => (U i, (M i).2)) ∘ ψ ∘ φ) j)
      (inter (X ∘ ψ ∘ φ) (fun i => setTape (Y (ψ (φ i))) (u i)) j)) =
      inter (fun i => codeAt c (P (J (ψ (φ i)))) (M (ψ (φ i))) (X (ψ (φ i))))
        fun i => codeAt c (P (J' (ψ (φ i)))) (U (ψ (φ i)), (M (ψ (φ i))).2) (setTape (Y (ψ (φ i))) (u i)) := by
    funext i; unfold inter; split_ifs <;> rfl
  rw [e] at hfix
  obtain ⟨i, hi⟩ := (inter_fixed hfix).exists
  exact k4 (ψ (φ i)) _ (hu i).draft (hu i).key (hu i).spots (hi.symm.trans (k1 (ψ (φ i))).2.2.2.1)

variable {c : FiniteChartCode}

/-- A typical chart with the code c is live. -/
theorem live_of (hW : Mass) (hc : c.Separable) {P : ℝ} (hP : 1 < P) {m : MosaicMarks} {x : PalmSample} (h : Draft c P m x)
    (hx : codeAt c P m x = c) : Live c P m x := ⟨h.whole hx, hW c hc P hP m x h hx⟩

/-- **The surgery from its pieces.** -/
theorem surgery_of (hW : Mass) (hR : Relist) (hE : Exchange) (hG : Typical) (hS : Settle) (hT : TwinDrafts) (hM : Matched)
    (hp : PortsSettle) (ht : TransportsSettle) : Surgery := by
  intro c hc bound P hP hlim
  obtain ⟨ok1, a1, b1⟩ := twin_charts hS hT hM hp ht c hc bound P hP hlim
  obtain ⟨ok2, a2, b2⟩ := hE c hc bound P hP hlim
  choose! V1 v1 v2 n1 v3 using b1
  choose! V2 w1 w2 n2 w3 using b2
  refine ⟨fun j k => ok1 j k ∧ ok2 j k, ⋃ s ∈ {s | Generic c s}, V1 s ∩ V2 s, a1.and a2,
    ⟨isOpen_biUnion fun s hs => (v1 s hs).inter (w1 s hs), fun R₀ hR => measure_mono_null (t := {s | ¬ Generic c s}) ?_ (hG c hc bound P hP hlim R₀ hR)⟩,
    fun s hs => ?_⟩
  · exact fun s hs hg => hs (mem_biUnion (show s ∈ {s | Generic c s} from hg) ⟨v2 s hg, w2 s hg⟩)
  obtain ⟨s₀, hs₀, hs⟩ := mem_iUnion₂.1 hs
  refine ⟨V1 s₀ ∩ V2 s₀, (v1 s₀ hs₀).inter (w1 s₀ hs₀), hs, max (n1 s₀) (n2 s₀), fun j hj k f o q m x hb hx hk => ⟨fun hpr j' hj' k' f' o' q' => ?_, fun n G hn he hG => ?_⟩⟩
  · obtain ⟨x₀, hx₀, d₀⟩ := draft_of (by linarith [hP j]) hx
    have F := full_of hx.1 hx₀
    have ek : keyOf c (P j) m x₀ = k := F.key_eq.symm.trans hk
    have es := spots_eq F
    obtain ⟨u', y, e1, e2, e3, e4, e5, e6⟩ := v3 s₀ hs₀ j (le_trans (le_max_left _ _) hj) m x₀ hb d₀ hx₀.1.1.2 (ek ▸ f) (ek ▸ o.1) (ek ▸ q.1)
      (es ▸ hpr) j' (le_trans (le_max_left _ _) hj') k' f' o'.1 q'.1
    refine ⟨u', spots c y (P j') (u', m.2), e1, e5, by rw [es, ← ek]; exact e6, ?_⟩
    have hy := live_of hW hc (hP j') e2 e3
    refine fun h0 => hy.2 (measure_mono_null (fun z hz => ?_) h0)
    have Fz := full_of hy.1 hz
    exact ⟨⟨hz.1, by rw [H22.cls_eq hz.2]; exact hy.2⟩, Fz.key_eq.symm.trans e4, (spots_eq Fz).symm⟩
  · -- one typical map with the lists G
    have h1 : ∃ x₁, Draft c (P j) m x₁ ∧ codeAt c (P j) m x₁ = c ∧ keyOf c (P j) m x₁ = k ∧ npMass c (P j) m x₁ n ≠ 0 ∧
        hidden c (P j) m x₁ = (layout c (P j) m x, (callers c).map G) := by
      rcases hG with rfl | ⟨y, hy, dy, hl, T, hT1, hT2⟩
      · obtain ⟨x₀, hx₀, d₀⟩ := draft_of (by linarith [hP j]) hx
        have F := full_of hx.1 hx₀
        exact ⟨x₀, d₀, hx₀.1.1.2, F.key_eq.symm.trans hk, same_npMass F n ▸ hn, F.hidden_eq.symm⟩
      · have F := full_of hx.1 hy
        obtain ⟨u, r1, r2, -, r3⟩ := hR c hc (P j) (hP j) m y dy G hl T hT1
        refine ⟨_, r1.draft, r3.trans hT2, r1.key.trans (F.key_eq.symm.trans hk), ?_, Prod.ext ?_ r2⟩
        · rw [r1.npMass, ← same_npMass F]; exact hn
        · exact r1.layout.trans F.layout_eq.symm
    obtain ⟨x₁, d1, d2, d3, d4, d5⟩ := h1
    obtain ⟨y, e1, e2, e3, e4, e5⟩ := w3 s₀ hs₀ j (le_trans (le_max_right _ _) hj) k f o.2 q.2 m x₁ hb d1 d2 d3 n d4 he
    exact ⟨y, ⟨live_of hW hc (hP j) e1 e2, e3, e4.trans d5, e5⟩, trivial⟩

#print axioms surgery_of
end CriticalFK.P1893
