import CriticalFK.P2040Arc

/-! P2040, part 3: **two mates jump alike at the end of an arc** (`positive`, `negative`), if components of what is left correspond (`Joint`); and `Joint` from equal pictures and equal ways at the
beginning of the arc (`joint_state`), or for a caller inside O (`joint_inner`). Deterministic. -/
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2040
open CriticalFK.I01
open K13 (Data)
open P1552
open P598 (Inside)

/-- The windows: P ⊂ O₁ ⊂ O₂ ⊂ O₃ ⊂ O ⊂ X, and W in X. -/
structure Wins (P O₁ O₂ O₃ O X W : Window) : Prop where
  h1 : Inside P O₁
  h2 : Inside O₁ O₂
  h3 : Inside O₂ O₃
  h4 : Inside O₃ O
  h5 : Inside O X
  h6 : onSphere W ⊆ onSphere X

/-- How the points of O ∪ W outside of O₃ hang together, outside of O₂, in what is left at the time a, without the large loops of a list. -/
def ways (O₁ O₂ O₃ O X W : Window) (D : Data) (n j : ℕ) (a : ℝ≥0) (𝒮 : Set (Set Sph)) : Set (Sph × Sph) :=
  Way ((onSphere O ∪ onSphere W) \ closure (onSphere O₃)) (rest O₁ O₂ X D n j a 𝒮 \ closure (onSphere O₂))

/-- One arc, and what is needed at its ends. -/
structure Joint (O₁ O X W : Window) (w : Full) (V : Visits) (n j : ℕ) (a u : ℝ≥0) (w' : Full) (V' : Visits) (m k : ℕ) (b γ : ℝ≥0) : Prop where
  arc : Arc O₁ O w V n j a u w' V' m k b γ
  comp : ∀ A, IsComp A (free w.2 n j u) → (A ∩ onSphere O).Nonempty →
    ∃ A', IsComp A' (free w'.2 m k γ) ∧ A' ∩ (onSphere O ∪ onSphere W) = A ∩ (onSphere O ∪ onSphere W)
  old : ∀ A ∈ loops w.2 n, ∀ A' ∈ loops w'.2 m, A' ∩ onSphere X = A ∩ onSphere X → (A ∩ onSphere X).Nonempty → A' ∈ found w'.2 m k b → A ∈ found w.2 n j a

section
variable {P O₁ O₂ O₃ O X W : Window} {w w' : Full} {V V' : Visits} {n j m k : ℕ} {a u b γ : ℝ≥0}

theorem Wins.oX (c : Wins P O₁ O₂ O₃ O X W) : onSphere O ⊆ onSphere X := on_mono c.h5
theorem Wins.o3 (c : Wins P O₁ O₂ O₃ O X W) : onSphere O₃ ⊆ onSphere O := on_mono c.h4
theorem Wins.o2 (c : Wins P O₁ O₂ O₃ O X W) : onSphere O₂ ⊆ onSphere O := (on_mono c.h3).trans c.o3
theorem Wins.o1 (c : Wins P O₁ O₂ O₃ O X W) : onSphere O₁ ⊆ onSphere O := (on_mono c.h2).trans c.o2
theorem Wins.o0 (c : Wins P O₁ O₂ O₃ O X W) : onSphere P ⊆ onSphere O := (on_mono c.h1).trans c.o1
theorem Wins.OW (c : Wins P O₁ O₂ O₃ O X W) : onSphere O ∪ onSphere W ⊆ onSphere X := union_subset c.oX c.h6

theorem cut_down {A A' S T : Set Sph} (h : A' ∩ T = A ∩ T) (hS : S ⊆ T) : A' ∩ S = A ∩ S := by
  rw [← inter_eq_right.2 hS, ← inter_assoc, ← inter_assoc, h]

/-- What is compared of two pieces. -/
def SamePiece (O W : Window) (B B' : Set Sph) : Prop := B' ∩ (onSphere O ∪ onSphere W) = B ∩ (onSphere O ∪ onSphere W)

/-- **Positive jumps.** -/
theorem Joint.positive (J : Joint O₁ O X W w V n j a u w' V' m k b γ) (c : Wins P O₁ O₂ O₃ O X W) (T : SameLoops O₁ O X w V w' V') (T' : SameLoops O₁ O X w' V' w V)
    (L : LoopFacts w V) (L' : LoopFacts w' V') (l' : Level w' V') {σ : S07.Side} (h0 : 0 < u) (h0' : 0 < γ) (hj : 0 < jump w.2 n j σ u) :
    0 < jump w'.2 m k σ γ ∧ SamePiece O W (piece w.2 n j σ u) (piece w'.2 m k σ γ) := by
  have h := J.arc
  have h1X := c.o1.trans c.oX
  have hA : piece w.2 n j σ u ∈ loops w.2 n := ⟨j, σ, u, h0, h.alive, hj, rfl⟩
  have hx := L.touch n h.left j σ u h0 h.alive hj.ne'
  have hu : u ∈ Icc a u := ⟨h.lt.le, le_rfl⟩
  obtain ⟨A', a1, a2, -, a4⟩ := h.twin T h1X hu hA hx
  have hxX := h1X (h.here u hu)
  have hne : (piece w.2 n j σ u ∩ onSphere X).Nonempty := meets_open (open_on X) ⟨_, hx, hxX⟩
  have hx' : track w'.2 m k γ ∈ closure A' := by rw [← h.point]; exact (closure_same (open_on X) a2 hxX).2 hx
  have new := L.new n h.left j σ u h0 h.alive hj
  have hfirst : ∀ v < γ, track w'.2 m k v ∉ closure A' := fun v hv hz => by
    rcases le_total v b with hvb | hvb
    · obtain ⟨-, x, x1, x2⟩ := J.old _ hA A' a1 a2 hne ⟨a1, v, hvb, hz⟩
      exact new x (x1.trans_lt h.lt) x2
    · obtain ⟨A, b1, b2, ⟨x, b3, b4, b5⟩, -⟩ := h.symm.twin T' h1X (v := v) ⟨hvb, hv.le⟩ a1 hz
      obtain rfl : A = piece w.2 n j σ u := loop_eq L h.left b1 hA (b2.trans a2) (by rw [b2, a2]; exact hne)
      refine new x (lt_of_le_of_ne b3.2 fun e => ?_) b5
      subst e
      exact hv.ne (l'.inj m h.right k (show ((v : ℝ≥0) : ℝ≥0∞) < life w'.2 m k from lt_trans (by exact_mod_cast hv) h.alive') h.alive' (b4.trans h.point))
  obtain ⟨τ, t1, t2⟩ := L'.first m h.right A' a1 k γ h0' h.alive' hx' hfirst
  obtain rfl := a4 j k σ τ u γ h0 h.alive hj rfl h0' h.alive' t1 t2
  refine ⟨t1, ?_⟩
  rw [SamePiece, t2]
  exact cut_down a2 c.OW

/-- **Negative jumps.** The side is read from a small loop, for which the positive jumps are used. -/
theorem Joint.negative (J : Joint O₁ O X W w V n j a u w' V' m k b γ) (c : Wins P O₁ O₂ O₃ O X W) (L : LoopFacts w V) (L' : LoopFacts w' V') (K : CutFacts w V) (K' : CutFacts w' V')
    (hP : track w.2 n j u ∈ onSphere P) {v₀ ρ₀ : ℝ≥0} (g1 : u < v₀) (g2 : (v₀ : ℝ≥0∞) < life w.2 n j) (g3 : γ < ρ₀) (g4 : (ρ₀ : ℝ≥0∞) < life w'.2 m k)
    (g5 : track w.2 n j v₀ = track w'.2 m k ρ₀) (g6 : track w.2 n j v₀ ∈ onSphere O)
    (mate : ∀ v : ℝ≥0, 0 < v → v < u → track w.2 n j v ∈ onSphere O → ∃ v' : ℝ≥0, 0 < v' ∧ v' < γ ∧ track w.2 n j v = track w'.2 m k v')
    (pos : ∀ (v v' : ℝ≥0) σ, 0 < v → v < u → 0 < v' → v' < γ → track w.2 n j v = track w'.2 m k v' → track w.2 n j v ∈ onSphere P → 0 < jump w.2 n j σ v →
      0 < jump w'.2 m k σ v' ∧ SamePiece O W (piece w.2 n j σ v) (piece w'.2 m k σ v'))
    {σ : S07.Side} (h0 : 0 < u) (h0' : 0 < γ) (hj : jump w.2 n j σ u < 0) :
    jump w'.2 m k σ γ < 0 ∧ SamePiece O W (piece w.2 n j σ u) (piece w'.2 m k σ γ) := by
  have h := J.arc
  have hO := c.o0 hP
  have hx := L.touch n h.left j σ u h0 h.alive hj.ne
  obtain ⟨k1, k2⟩ := K.cut n h.left j σ u h0 h.alive hj
  obtain ⟨A', a1, a2⟩ := J.comp _ k1 (meets_open (open_on O) ⟨_, hx, hO⟩)
  have a3 := cut_down a2 (subset_union_left (s := onSphere O))
  have hx' : track w'.2 m k γ ∈ closure A' := by rw [← h.point]; exact (closure_same (open_on O) a3 hO).2 hx
  have hz' : track w'.2 m k ρ₀ ∉ closure A' := by rw [← g5]; exact fun hh => k2 v₀ g1 g2 ((closure_same (open_on O) a3 g6).1 hh)
  obtain ⟨τ, t1, t2⟩ := K'.conv m h.right k A' γ ρ₀ h0' g3 g4 a1 hx' hz'
  obtain ⟨v, v1, v2, v3, v4, v5⟩ := K.mark n h.left j σ u h0 h.alive hj (onSphere P) (open_on P) hP
  have hv : (v : ℝ≥0∞) < life w.2 n j := lt_trans (by exact_mod_cast v2) h.alive
  have hvP : track w.2 n j v ∈ onSphere P := v4 (L.touch n h.left j σ v v1 hv v3.ne')
  obtain ⟨v', w1, w2, w3⟩ := mate v v1 v2 (c.o0 hvP)
  have hv' : (v' : ℝ≥0∞) < life w'.2 m k := lt_trans (by exact_mod_cast w2) h.alive'
  obtain ⟨p1, p2⟩ := pos v v' σ v1 v2 w1 w2 w3 hvP v3
  have e : piece w'.2 m k σ v' = piece w.2 n j σ v := small_same (X := O) L L' h.left h.right ⟨j, σ, v, v1, hv, v3, rfl⟩ ⟨k, σ, v', w1, hv', p1, rfl⟩
    (cut_down p2 subset_union_left) (v4.trans c.o0)
  obtain rfl := K'.side m h.right k τ σ v' γ w1 w2 h.alive' t1 p1 (v5.mono fun z hz => by
    rw [e, t2]; exact ⟨hz.1, (closure_same (open_on O) a3 (c.o0 (v4 hz.1))).2 hz.2⟩)
  exact ⟨t1, by rw [SamePiece, t2]; exact a2⟩

/-! ### Joints -/

theorem mem_free (hau : a ≤ u) {z : Sph} : z ∈ free w.2 n j u ↔ z ∈ region w.2 n ∧ z ∉ hull w.2 n j a ∧ z ∉ track w.2 n j '' Icc a u ∧
    ¬∃ A ∈ touched w.2 n j a u, z ∈ closure A := by
  have h2 : track w.2 n j '' Iic u = track w.2 n j '' Iic a ∪ track w.2 n j '' Icc a u := by rw [← image_union, Iic_union_Icc_eq_Iic hau]
  unfold free hull
  rw [found_split hau, h2, biUnion_union]
  simp only [Set.mem_sdiff, mem_union, not_or, mem_iUnion₂, exists_prop]
  tauto

theorem Arc.free_same (h : Arc O₁ O w V n j a u w' V' m k b γ) (T : SameLoops O₁ O X w V w' V') (T' : SameLoops O₁ O X w' V' w V) (L : LoopFacts w V) (L' : LoopFacts w' V')
    (h1X : onSphere O₁ ⊆ onSphere X) (e1 : region w.2 n ∩ onSphere X = region w'.2 m ∩ onSphere X) (e2 : hull w.2 n j a ∩ onSphere X = hull w'.2 m k b ∩ onSphere X) :
    free w.2 n j u ∩ onSphere X = free w'.2 m k γ ∩ onSphere X := by
  ext z
  refine and_congr_left fun hz => ?_
  rw [mem_free h.lt.le, mem_free h.lt'.le, h.track_eq]
  have q1 : z ∈ region w.2 n ↔ z ∈ region w'.2 m := by have := Set.ext_iff.1 e1 z; simpa only [mem_inter_iff, hz, and_true] using this
  have q2 : z ∈ hull w.2 n j a ↔ z ∈ hull w'.2 m k b := by have := Set.ext_iff.1 e2 z; simpa only [mem_inter_iff, hz, and_true] using this
  rw [q1, q2, show (∃ A ∈ touched w.2 n j a u, z ∈ closure A) ↔ ∃ A ∈ touched w'.2 m k b γ, z ∈ closure A from ⟨h.big_iff T h1X hz, h.symm.big_iff T' h1X hz⟩]

/-- **Equal pictures and equal ways at the beginning** give a joint. -/
theorem joint_state (h : Arc O₁ O w V n j a u w' V' m k b γ) (c : Wins P O₁ O₂ O₃ O X W) (T : SameLoops O₁ O X w V w' V') (T' : SameLoops O₁ O X w' V' w V)
    (L : LoopFacts w V) (L' : LoopFacts w' V') (K : CutFacts w V) (K' : CutFacts w' V') (ei : info O₁ O₂ X w.2 n j a = info O₁ O₂ X w'.2 m k b)
    (ew : ways O₁ O₂ O₃ O X W w.2 n j a = ways O₁ O₂ O₃ O X W w'.2 m k b) : Joint O₁ O X W w V n j a u w' V' m k b γ := by
  have h1X := c.o1.trans c.oX
  have h2X := c.o2.trans c.oX
  have e1 : region w.2 n ∩ onSphere X = region w'.2 m ∩ onSphere X := congrArg Prod.fst ei
  have e2 : hull w.2 n j a ∩ onSphere X = hull w'.2 m k b ∩ onSphere X := congrArg (fun p => p.2.1) ei
  have eS : small O₂ w.2 n j a u = small O₂ w'.2 m k b γ := (h.small_le T L L' h1X h2X).antisymm (h.symm.small_le T' L' L h1X h2X)
  have eL : large O₂ X w.2 n j a u = large O₂ X w'.2 m k b γ := (h.large_le T L L' h1X h2X).antisymm (h.symm.large_le T' L' L h1X h2X)
  have f := free_eq (O₂ := O₂) L h.left h1X h.lt.le h.here
  have f' := free_eq (O₂ := O₂) L' h.right h1X h.lt'.le h.symm.here
  rw [← eS, ← eL] at f'
  have same : free w.2 n j u ∩ (onSphere O ∪ onSphere W) = free w'.2 m k γ ∩ (onSphere O ∪ onSphere W) := cut_down (h.free_same T T' L L' h1X e1 e2) c.OW
  have eR := congrFun ew (large O₂ X w.2 n j a u)
  have hs := (small_sub c.h2 h.here).trans (subset_closure (s := onSphere O₂))
  have hCD : closure (onSphere O₂) ⊆ closure (onSphere O₃) := (closure_on c.h3).trans subset_closure
  refine ⟨h, fun A hA hm => ?_, fun A hA A' hA' e hne hf => ?_⟩
  · obtain ⟨z, hz, hzO⟩ := hm
    have zF := hA.sub hz
    have zF' : z ∈ free w'.2 m k γ := (same.subset ⟨zF, Or.inl hzO⟩).1
    refine ⟨_, ⟨z, zF', rfl⟩, ?_⟩
    rw [hA.eq_of_mem hz]
    have g1 := glue_sub (W := onSphere W) (K.isOpen n h.left j u h.alive) (open_on O) isClosed_closure hCD (closure_on c.h4) hs f f' same
      (fun y hy y' hy' hl => (eR.subset (show (y, y') ∈ _ from ⟨hy, hy', hl⟩)).2.2) hzO zF
    have g2 := glue_sub (W := onSphere W) (K'.isOpen m h.right k γ h.alive') (open_on O) isClosed_closure hCD (closure_on c.h4) hs f' f same.symm
      (fun y hy y' hy' hl => (eR.symm.subset (show (y, y') ∈ _ from ⟨hy, hy', hl⟩)).2.2) hzO zF'
    exact Subset.antisymm (fun y hy => ⟨g2 hy, hy.2⟩) fun y hy => ⟨g1 hy, hy.2⟩
  · obtain ⟨z, hz⟩ := hne
    have hz' : z ∈ hull w'.2 m k b := Or.inr (mem_iUnion₂.2 ⟨A', hf, subset_closure (e.symm.subset hz).1⟩)
    rcases (e2.symm.subset ⟨hz', hz.2⟩).1 with ⟨v, hv, rfl⟩ | hh
    · exact absurd hz.1 (L.off n h.left A hA j v (lt_of_le_of_lt (by exact_mod_cast (show v ≤ a from hv).trans h.lt.le) h.alive))
    · obtain ⟨B, hB, hzB⟩ := mem_iUnion₂.1 hh
      by_cases hAB : A = B
      · exact hAB ▸ hB
      · exact absurd hzB (disjoint_left.1 (L.apart n h.left A hA B hB.1 hAB) (subset_closure hz.1))

/-- **A caller inside O**, from its source on. -/
theorem joint_inner (h : Arc O₁ O w V n j 0 u w' V' m k 0 γ) (c : Wins P O₁ O₂ O₃ O X W) (T : SameLoops O₁ O X w V w' V') (T' : SameLoops O₁ O X w' V' w V)
    (L : LoopFacts w V) (L' : LoopFacts w' V') (hi : S11.InternalCaller (K13.caller w.2.1 n) (points O)) : Joint O₁ O X W w V n j 0 u w' V' m k 0 γ := by
  have h1X := c.o1.trans c.oX
  have hs := h.look.2 (Or.inl hi)
  have hi' : S11.InternalCaller (K13.caller w'.2.1 m) (points O) := by unfold S11.InternalCaller; rw [← hs.1]; exact hi
  have r1 := L.reg n h.left O c.h5.1 hi
  have r2 := L'.reg m h.right O c.h5.1 hi'
  have e1 : region w.2 n = region w'.2 m := by rw [r1, r2, hs.1]
  have hc : closure (region w.2 n) ⊆ onSphere O := by
    rw [r1]; exact closure_on ⟨c.h5.1.of_isClosed_subset isClosed_closure (hi.trans subset_closure), hi⟩
  have hcA : ∀ A ∈ loops w.2 n, closure A ⊆ onSphere X := fun A hA => ((closure_mono (L.sub n h.left A hA).2.2).trans hc).trans c.oX
  have t0 : ∀ z, z ∉ track w.2 n j '' Icc 0 u → z ∉ track w.2 n j '' Iic 0 := fun z hz ⟨v, hv, e⟩ => hz ⟨v, ⟨zero_le, (show v ≤ 0 from hv).trans zero_le⟩, e⟩
  have f0 : ∀ {w : Full} {n j : ℕ} {u : ℝ≥0}, 0 ≤ u → found w.2 n j u = touched w.2 n j 0 u := fun {w n j u} hu => by
    ext A; exact ⟨fun ⟨h1, v, h2, h3⟩ => ⟨h1, v, ⟨zero_le, h2⟩, h3⟩, fun ⟨h1, v, h2, h3⟩ => ⟨h1, v, h2.2, h3⟩⟩
  have i0 : ∀ u : ℝ≥0, Iic u = Icc 0 u := fun u => by ext v; exact ⟨fun h => ⟨zero_le, h⟩, fun h => h.2⟩
  have eT : touched w.2 n j 0 u = touched w'.2 m k 0 γ := by
    ext A
    constructor
    · rintro ⟨hA, v, hv, ht⟩
      obtain ⟨A', b1, b2, ⟨v', b3, -, b4⟩, -⟩ := h.twin T h1X hv hA ht
      obtain rfl := small_same L L' h.left h.right hA b1 b2 (hcA A hA)
      exact ⟨b1, v', b3, b4⟩
    · rintro ⟨hA, v, hv, ht⟩
      obtain ⟨A', b1, b2, ⟨v', b3, -, b4⟩, -⟩ := h.symm.twin T' h1X hv hA ht
      obtain rfl := small_same L L' h.left h.right b1 hA b2.symm (hcA A' b1)
      exact ⟨b1, v', b3, b4⟩
  have eF : free w.2 n j u = free w'.2 m k γ := by
    unfold free hull
    rw [f0 zero_le, f0 zero_le, eT, e1, i0, i0, h.track_eq]
  refine ⟨h, fun A hA _ => ⟨A, eF ▸ hA, rfl⟩, fun A hA A' hA' e hne hf => ?_⟩
  obtain rfl := small_same L L' h.left h.right hA hA' e (hcA A hA)
  obtain ⟨-, v, hv, ht⟩ := hf
  obtain rfl : v = 0 := le_antisymm hv zero_le
  exact ⟨hA, 0, le_rfl, by rw [h.start]; exact ht⟩

end
end CriticalFK.P2040
