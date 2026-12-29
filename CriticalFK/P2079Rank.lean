import CriticalFK.P2079Table

/-! P2079, part 7: from some size on the entry number T + n is the child of rank n of all sweeps together (`sweep_rank`). -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2079
open S08 I01 P1153 P1374 P1160 P1823 P1866
open P2036 (nd)
open P873 (child)
open P1996 (HasRank Spot Located kindAt IsSpan refinedCell limitOf cutTime kidsIn)

variable {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω} {c : FiniteChartCode} {b : Fin c.blocks} {z : Ω × MosaicMarks}

variable {q : Fin (compiledLayout c b).sweeps.length → Spot} {i : Fin (compiledLayout c b).sweeps.length → ℕ} {n : Fin (compiledLayout c b).sweeps.length → S12.Address}
  {t u : Fin (compiledLayout c b).sweeps.length → MosaicTime} {f h : Fin (compiledLayout c b).sweeps.length → ℕ → ℕ} {K : S12.Address → ℕ → ℕ → ℕ} {σ : S12.Address → ℕ → ℝ≥0}

/-- The rank at one size, for the steps of the table. -/
theorem size_rank (Q : Table x c b z q i n t u f h) {j : ℕ} {δ : ℝ} {B : Fin (compiledLayout c b).sweeps.length → ℕ} {C : Fin (compiledLayout c b).sweeps.length → FanCaller (ST1.representative (x.primary.finite j z.1).2.1.1.1)}
    (ev : ∀ r, requestStep (x.primary.finite j z.1) (x.primary.scale j) (mosaicRequests c.key.requests) z.2 (n r) (t r) = f r j ∧
      requestStep (x.primary.finite j z.1) (x.primary.scale j) (mosaicRequests c.key.requests) z.2 (n r) (u r) = h r j ∧
      mosaicCaller (x.primary.finite j z.1) (n r) = finiteCaller (x.primary.finite j z.1) (q r).1 ∧ h r j ≤ (requestTrace (x.primary.finite j z.1) (q r).1).length)
    (H : ∀ r, Seen x z.1 K (q r).1 δ (B r) j (C r)) {F : Finset (Fin (compiledLayout c b).sweeps.length × ℕ)} {r₀ : Fin (compiledLayout c b).sweeps.length} {m₀ : ℕ}
    (hF : ∀ p, p ∈ F ↔ p.2 ≤ B p.1 ∧ (q p.1).2.1 < σ (q p.1).1 p.2 ∧ σ (q p.1).1 p.2 < (q p.1).2.2) (hp₀ : (r₀, m₀) ∈ F)
    (h1 : ∀ p : Fin (compiledLayout c b).sweeps.length × ℕ, p.2 ≤ B p.1 → (f p.1 j ≤ K (q p.1).1 p.2 j ↔ (q p.1).2.1 < σ (q p.1).1 p.2)) (h2 : ∀ p : Fin (compiledLayout c b).sweeps.length × ℕ, p.2 ≤ B p.1 → (K (q p.1).1 p.2 j < h p.1 j ↔ σ (q p.1).1 p.2 < (q p.1).2.2))
    (hbig : δ * x.primary.scale j ≤ cnt x z.1 j (child (q r₀).1 m₀)) (inj : ∀ p ∈ F, ∀ p' ∈ F, cnt x z.1 j (child (q p.1).1 p.2) = cnt x z.1 j (child (q p'.1).1 p'.2) → p = p') :
    blockEntry c b (x.primary.finite j z.1) (x.primary.scale j) z.2 ((compiledLayout c b).terminals.length + (F.filter fun p => cnt x z.1 j (child (q r₀).1 m₀) < cnt x z.1 j (child (q p.1).1 p.2)).card) =
      finiteCaller (x.primary.finite j z.1) (child (q r₀).1 m₀) :=
  by
  have key := finite_rank (b := b) (y := x.primary.finite j z.1) (P := x.primary.scale j) (m := z.2) (i := i) (n := n) (t := t) (u := u) (a := fun r => (q r).1) (f := fun r => f r j) (h := fun r => h r j) Q.req Q.pos ev (C := C) (fun r => (H r).call) F
    (A := fun p => child (q p.1).1 p.2) (K := fun p => K (q p.1).1 p.2 j) (sz := fun p => cnt x z.1 j (child (q p.1).1 p.2)) hp₀
    (fun p hp => by
      obtain ⟨g0, g1, g2⟩ := (hF p).1 hp
      obtain ⟨e, q1, q2, -, q3⟩ := (H p.1).kid p.2 g0
      exact ⟨(h1 p g0).2 g1, (h2 p g0).2 g2, e, q1, q2, q3⟩)
    (fun r I e he hle l1 l2 => by
      obtain ⟨m, g, hK⟩ := (H r).big I e he (hbig.trans (Nat.cast_le.2 hle))
      exact ⟨m, (hF _).2 ⟨g, (h1 (r,m) g).1 (l1.trans_eq hK.symm), (h2 (r,m) g).1 (hK.trans_lt l2)⟩, hK⟩)
    inj
  convert key

theorem order_family {ω : Ω} (S : P1860.Fit x ω) {ι : Type} (G : Finset ι) (w : ι → S12.Address) (h : ∀ i ∈ G, ∀ B, per x ω (w i) = per x ω B → w i = B) :
    ∀ᶠ j in atTop, ∀ i ∈ G, ∀ i' ∈ G, (cnt x ω j (w i) < cnt x ω j (w i') ↔ per x ω (w i) < per x ω (w i')) := by
  refine (order_ev S (G.image w) fun A hA B _ e => ?_).mono fun j hj i hi i' hi' => hj _ (Finset.mem_image_of_mem w hi) _ (Finset.mem_image_of_mem w hi')
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hA
  exact h i hi B e

/-- **Rank among the children of all sweeps.** -/
theorem sweep_rank (R : Ready x c z) (T : Steps x z.1 K σ) (Q : Table x c b z q i n t u f h) {d : S12.Address} {N : ℕ}
    (hd : HasRank (surfaceInput x z.1) (⋃ r, kidsIn (surfaceInput x z.1) (q r)) d N) :
    ∀ᶠ j in atTop, blockEntry c b (x.primary.finite j z.1) (x.primary.scale j) z.2 ((compiledLayout c b).terminals.length + N) = finiteCaller (x.primary.finite j z.1) d := by
  have S := R.fit
  have hD : ∀ A, A ∈ (⋃ r, kidsIn (surfaceInput x z.1) (q r)) ↔ ∃ r m, A = child (q r).1 m ∧ (q r).2.1 < σ (q r).1 m ∧ σ (q r).1 m < (q r).2.2 := fun A => by
    simp only [mem_iUnion, in_eq S T, mem_ofPred_eq]
  obtain ⟨r₀, m₀, rfl, hs₀, ht₀⟩ := (hD d).1 hd.1
  have hp := T.pos (q r₀).1 m₀
  choose B hB hseen using fun r => seen_ev S R.good T (q r).1 (half_pos hp)
  let G : Finset (Fin (compiledLayout c b).sweeps.length × ℕ) := Finset.univ ×ˢ Finset.range (∑ r, B r + 1)
  have hG : ∀ p : Fin (compiledLayout c b).sweeps.length × ℕ, p.2 ≤ B p.1 → p ∈ G := fun p hp => by
    have := Finset.single_le_sum (f := B) (fun _ _ => Nat.zero_le _) (Finset.mem_univ p.1)
    simp only [G, Finset.mem_product, Finset.mem_univ, Finset.mem_range, true_and]; omega
  let F : Finset (Fin (compiledLayout c b).sweeps.length × ℕ) := G.filter fun p => p.2 ≤ B p.1 ∧ (q p.1).2.1 < σ (q p.1).1 p.2 ∧ σ (q p.1).1 p.2 < (q p.1).2.2
  have hF : ∀ p, p ∈ F ↔ p.2 ≤ B p.1 ∧ (q p.1).2.1 < σ (q p.1).1 p.2 ∧ σ (q p.1).1 p.2 < (q p.1).2.2 := fun p =>
    ⟨fun h => (Finset.mem_filter.1 h).2, fun h => Finset.mem_filter.2 ⟨hG p h.1, h⟩⟩
  have hp₀ : (r₀, m₀) ∈ F := (hF _).2 ⟨hB _ _ (half_lt_self hp), hs₀, ht₀⟩
  have hinj : ∀ p ∈ F, ∀ p' ∈ F, per x z.1 (child (q p.1).1 p.2) = per x z.1 (child (q p'.1).1 p'.2) → p = p' := by
    rintro ⟨r, m⟩ h1 ⟨r', m'⟩ h2 e
    obtain ⟨e1, e2⟩ := child_both (child_alone S e)
    obtain ⟨-, g1, g2⟩ := (hF _).1 h1
    obtain ⟨-, g3, g4⟩ := (hF _).1 h2
    dsimp only at e1 e2 g1 g2 g3 g4
    subst e2
    exact Prod.ext (windows_apart R T Q e1 g1 g2 g3 g4) rfl
  have hn := rank_card S hd F (fun p => child (q p.1).1 p.2) hinj (fun p hp => (hD _).2 ⟨p.1, p.2, rfl, ((hF p).1 hp).2⟩)
    (fun A hA h3 => by
      obtain ⟨r, m, rfl, g⟩ := (hD A).1 hA
      exact ⟨(r, m), (hF _).2 ⟨hB r m (by linarith), g⟩, rfl⟩)
  have E1 : ∀ᶠ j in atTop, ∀ r, ∃ C, Seen x z.1 K (q r).1 (per x z.1 (child (q r₀).1 m₀) / 2) (B r) j C := eventually_all.2 hseen
  have E2 : ∀ᶠ j in atTop, ∀ p ∈ G, (f p.1 j ≤ K (q p.1).1 p.2 j ↔ (q p.1).2.1 < σ (q p.1).1 p.2) := (eventually_all_finset G).2 fun p _ => right_ev S T (Q.first p.1) p.2
  have E3 : ∀ᶠ j in atTop, ∀ p ∈ G, (K (q p.1).1 p.2 j < h p.1 j ↔ σ (q p.1).1 p.2 < (q p.1).2.2) := (eventually_all_finset G).2 fun p _ => left_ev S T (Q.last p.1) p.2
  have E4 : ∀ᶠ j in atTop, ∀ p ∈ G, ∀ p' ∈ G, (cnt x z.1 j (child (q p.1).1 p.2) < cnt x z.1 j (child (q p'.1).1 p'.2) ↔ per x z.1 (child (q p.1).1 p.2) < per x z.1 (child (q p'.1).1 p'.2)) :=
    order_family S G (fun p => child (q p.1).1 p.2) fun p _ B e => child_alone S e
  have E5 : ∀ᶠ j in atTop, per x z.1 (child (q r₀).1 m₀) / 2 * x.primary.scale j ≤ cnt x z.1 j (child (q r₀).1 m₀) := by
    refine (((P1860.perim_limit S.sam.fine (child (q r₀).1 m₀)).eventually_const_lt (half_lt_self hp)).and (S.sam.fine.base.scale.eventually_gt_atTop 0)).mono fun j hj => ?_
    exact ((lt_div_iff₀ hj.2).1 hj.1).le
  refine (E1.and (E2.and (E3.and (E4.and (E5.and Q.ev))))).mono fun j ⟨H, h1, h1', h2, hbig, ev⟩ => ?_
  choose C H using H
  have hord : ∀ p ∈ F, ∀ p' ∈ F, (cnt x z.1 j (child (q p.1).1 p.2) < cnt x z.1 j (child (q p'.1).1 p'.2) ↔ per x z.1 (child (q p.1).1 p.2) < per x z.1 (child (q p'.1).1 p'.2)) :=
    fun p hp p' hp' => h2 p (hG p ((hF p).1 hp).1) p' (hG p' ((hF p').1 hp').1)
  have key := size_rank Q (fun r => (ev r).2) H hF hp₀ (fun p g => h1 p (hG p g)) (fun p g => h1' p (hG p g)) hbig
    (fun p hp p' hp' e => hinj p hp p' hp' (le_antisymm (not_lt.1 fun h => (((hord p' hp' p hp).2 h).ne e.symm)) (not_lt.1 fun h => ((hord p hp p' hp').2 h).ne e)))
  have e : (F.filter fun p => cnt x z.1 j (child (q r₀).1 m₀) < cnt x z.1 j (child (q p.1).1 p.2)) = F.filter fun p => per x z.1 (child (q r₀).1 m₀) < per x z.1 (child (q p.1).1 p.2) :=
    Finset.filter_congr fun p hp => hord (r₀,m₀) hp₀ p hp
  rw [e, hn] at key
  exact key

end CriticalFK.P2079
