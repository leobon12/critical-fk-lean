import CriticalFK.P1434Tree
import CriticalFK.P526Life

/-! P1434: the transfer of marked nodes from the disk to the sphere (after `P526Life`, with an
arbitrary mark in place of a short word). -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal Classical
namespace CriticalFK.P1434
open I01 hiding centralFlags CentralFlag centralStart
open P526 (rootCode central_transfer)

/-- A marked trunk of small band is a marked code in one of the two root disks. -/
theorem marked_trunk {n K : ℕ} {A : ℕ → Set F14.Word} (x : FiniteSample n)
    (hx : ∃ z ∈ P1259.sphereBalancedCodes x, (originalTrunk x.1 z).band ≤ K ∧
      (S19.balancedSegment z.1).word ∈ A z.1.perimeter) :
    ∃ j, rootCode j x.1.1 x.2 ∈ MarkCode A (Real.exp (-(K+1:ℝ)) * S03.B (n+1)) := by
  obtain ⟨z, hz, hb, hl⟩ := hx
  obtain ⟨r, hr, hz⟩ := List.mem_flatMap.mp hz
  obtain ⟨hz, hpos⟩ := List.mem_filter.mp hz
  have hpos : 0 < z.1.perimeter := of_decide_eq_true hpos
  have hbit := P1259.centralStart_false x
  obtain ⟨pair, hp⟩ := P505.embeddedCut_exists P505.ring_law (markedLoop ⟨n, x, P1259.centralStart x⟩) hbit
  obtain ⟨g1, g2⟩ := P1253.embeddedCut_geometry _ hbit hp
  have he : P1259.rootBalancedCodes x = [(diskCode pair.1.filling.2 (P1259.tape true x.2), pair.1),
      (diskCode pair.2.filling.2 (P1259.tape false x.2), pair.2)] := by
    unfold P1259.rootBalancedCodes; dsimp only; rw [hp]; rfl
  have hp' : embeddedCut (P1259.loopOf x.1.1 (P1259.startOf x.1.1 x.2)) = some pair := hp
  have key : ∀ j, r.1 = rootCode j x.1.1 x.2 → P1253.Good r →
      rootCode j x.1.1 x.2 ∈ MarkCode A (Real.exp (-(K+1:ℝ)) * S03.B (n+1)) := by
    intro j hj hg
    have h0 : 0 < r.1.perimeter := by
      rcases Nat.eq_zero_or_pos r.1.perimeter with h | h
      · exact absurd (P1253.nodes_zero _ r hg.wf h z hz) hpos.ne'
      · exact h
    refine ⟨z.1, ?_, ?_, ?_⟩
    · rw [← hj, ← P1259.nodes_codes _ r hg h0]
      exact List.mem_map_of_mem hz
    · rw [mul_comm]; exact P1259.level_of_band (P1259.B_nonneg _) hpos hb
    · exact hl
  rw [he] at hr
  rcases List.mem_cons.mp hr with rfl | hr
  · have d := P503.DiskEncoding_of.1 _ pair.1.filling.2 (P1259.tape true x.2)
    refine ⟨true, key true ?_ ⟨d.1, d.2.1, g1⟩⟩
    have s : P1259.side true (P1259.loopOf x.1.1 (P1259.startOf x.1.1 x.2)) = pair.1.filling := by
      simp [P1259.side, hp']
    rw [rootCode, s]
  · obtain rfl := List.mem_singleton.mp hr
    have d := P503.DiskEncoding_of.1 _ pair.2.filling.2 (P1259.tape false x.2)
    refine ⟨false, key false ?_ ⟨d.1, d.2.1, g2⟩⟩
    have s : P1259.side false (P1259.loopOf x.1.1 (P1259.startOf x.1.1 x.2)) = pair.2.filling := by
      simp [P1259.side, hp']
    rw [rootCode, s]

/-- Rare marks of critical disks are rare in the recursion from a central loop. -/
theorem transfer_central (hE : P1259.CentralExists) (hL : S19.L10_7) {A : ℝ → ℕ → ℕ → Set F14.Word}
    (h3 : ∀ a b w η : ℝ, 0 < a → a ≤ b → 0 < w → 0 < η → ∃ ρ > 0, ∀ᶠ n in atTop, ∀ p,
      S19.PerimeterWindow a b n p →
        diskLaw p {x | diskCode x.1 x.2 ∈ MarkCode (A ρ n) (w * S03.B n)} ≤ ENNReal.ofReal η) :
    ∀ K : ℕ, ∀ η > 0, ∃ ρ > 0, ∀ᶠ n in atTop,
      finiteLaw n {x | ∃ z ∈ P1259.sphereBalancedCodes x, (originalTrunk x.1 z).band ≤ K ∧
        (S19.balancedSegment z.1).word ∈ A ρ (n+1) z.1.perimeter} ≤ ENNReal.ofReal η := by
  intro K η hη
  obtain ⟨m₀, hm⟩ := hE (η/2) (half_pos hη)
  set m := m₀ + 1
  obtain ⟨R, hR, h1⟩ := central_transfer hL m (Nat.succ_pos _)
  have h1m : (1:ℝ) ≤ (m:ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
  obtain ⟨ρ, hρ, h2⟩ := h3 (1 / ((m:ℝ)+1)) ((m:ℝ)+1) (Real.exp (-(K+1:ℝ))) (η/(4*R))
    (by positivity) (((div_le_one (by linarith)).2 h1m).trans h1m) (Real.exp_pos _) (by positivity)
  refine ⟨ρ, hρ, ?_⟩
  filter_upwards [hm, h1, (tendsto_add_atTop_nat 1).eventually h2] with n hm h1 h2
  have := P502.seedsLaw_probability
  have hmono : ∀ y : ST1.Sample (ST4.size n), P1259.centralFlags y.1 m = [] → P1259.centralFlags y.1 m₀ = [] := by
    intro y h
    simp only [P1259.centralFlags, Finset.toList_eq_nil, Finset.filter_eq_empty_iff, Finset.mem_univ,
      true_implies] at h ⊢
    exact fun t ht => h ⟨ht.1, P1259.window_mono m₀.le_succ ht.2.1, P1259.window_mono m₀.le_succ ht.2.2⟩
  set Q := MarkCode (A ρ (n+1)) (Real.exp (-(K+1:ℝ)) * S03.B (n+1))
  have hsub : {x : FiniteSample n | ∃ z ∈ P1259.sphereBalancedCodes x, (originalTrunk x.1 z).band ≤ K ∧
      (S19.balancedSegment z.1).word ∈ A ρ (n+1) z.1.perimeter} ⊆ ({y | P1259.centralFlags y.1 m₀ = []} ×ˢ univ) ∪
      ({x | P1259.centralFlags x.1.1 m ≠ [] ∧ rootCode true x.1.1 x.2 ∈ Q} ∪
        {x | P1259.centralFlags x.1.1 m ≠ [] ∧ rootCode false x.1.1 x.2 ∈ Q}) := by
    intro x hx
    by_cases h : P1259.centralFlags x.1.1 m = []
    · exact Or.inl ⟨hmono x.1 h, trivial⟩
    · obtain ⟨j, hj⟩ := marked_trunk x hx
      cases j
      · exact Or.inr (Or.inr ⟨h, hj⟩)
      · exact Or.inr (Or.inl ⟨h, hj⟩)
  have hr : ∀ j, finiteLaw n {x | P1259.centralFlags x.1.1 m ≠ [] ∧ rootCode j x.1.1 x.2 ∈ Q} ≤
      ENNReal.ofReal (η/4) := fun j => by
    refine (h1 Q j _ h2).trans ?_
    rw [← ENNReal.ofReal_mul hR.le]
    exact ENNReal.ofReal_le_ofReal (le_of_eq (by field_simp))
  have h0 : finiteLaw n ({y | P1259.centralFlags y.1 m₀ = []} ×ˢ univ) ≤ ENNReal.ofReal (η/2) := by
    rw [finiteLaw, Measure.prod_prod, measure_univ, mul_one]; exact hm
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans
    ((add_le_add h0 ((measure_union_le _ _).trans (add_le_add (hr true) (hr false)))).trans ?_))
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by linarith)

/-- Marks of small word mass. -/
theorem marks_central (hE : P1259.CentralExists) (hP : S19.P10_6) (hL : S19.L10_7)
    {A₀ : ℝ → ℕ → Set F14.Word}
    (h3 : ∀ θ > 0, ∃ ρ > 0, ∀ᶠ p : ℕ in atTop,
      (∑' w : F14.Word, if w ∈ A₀ ρ p then S19.wordMass p w else 0) ≤ ENNReal.ofReal θ) :
    ∀ K : ℕ, ∀ η > 0, ∃ ρ > 0, ∀ᶠ n in atTop,
      finiteLaw n {x | ∃ z ∈ P1259.sphereBalancedCodes x, (originalTrunk x.1 z).band ≤ K ∧
        (S19.balancedSegment z.1).word ∈ A₀ ρ z.1.perimeter} ≤ ENNReal.ofReal η := by
  refine transfer_central hE hL (A := fun ρ _ => A₀ ρ) fun a b w η ha hab hw hη => ?_
  obtain ⟨ρ, hρ, h⟩ := tree_marks hP h3 ha hab hw hη
  exact ⟨ρ, hρ, h.mono fun n h p hp => (disk_of_tree _ _ p).trans (h p hp)⟩

/-- No trunk of band at most `K` has a perimeter far above the unit. -/
theorem high_central (hE : P1259.CentralExists) (hP : S19.P10_6) (hL : S19.L10_7) :
    ∀ K : ℕ, ∀ η > 0, ∃ C > 0, ∀ᶠ n in atTop,
      finiteLaw n {x | ∃ z ∈ P1259.sphereBalancedCodes x, (originalTrunk x.1 z).band ≤ K ∧
        C * S03.B (n+1) < z.1.perimeter} ≤ ENNReal.ofReal η := by
  refine transfer_central hE hL (A := High) fun a b w η ha hab hw hη => ?_
  obtain ⟨C, hC, h⟩ := tree_high hP ha hab (fun n => w * S03.B n) hη
  exact ⟨C, hC, h.mono fun n h p hp => (disk_of_tree _ _ p).trans (h p hp)⟩

/-- The recursion of the definitions is the one of P1259. -/
theorem codes_eq {n : ℕ} (x : FiniteSample n) :
    I01.sphereBalancedCodes x = P1259.sphereBalancedCodes x := rfl

end CriticalFK.P1434
