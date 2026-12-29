import CriticalFK.P2024Window
import CriticalFK.P2024Place
import CriticalFK.P1996Parts
import CriticalFK.P1991Frame
import CriticalFK.P2079Table

/-! P2024, part 4 (deterministic): the two halves of `P1998.Gap2` for one pair of samples, from what each surface shows. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2024
open I01 P701 P1622 P1624 P598 P1998
open P1996 (limitOf)

section
variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {x : RawSurfaceData Ω} {y : RawSurfaceData Ω'} {L : BlockLimits Ω} {N : BlockLimits Ω'}
  {z a : ℂ} {K : Set ℂ} {U : Window} {e e' : LocalChartType} {q : (Ω × MosaicMarks) × (Ω' × MosaicMarks)}

/-- The refined pieces correspond. -/
theorem pieces_twin (hp : TwinPieces x y z a K U e e' q) (ha : a ≠ 0) (r : RefineCode) :
    limitOf MosaicPiece.part y e'.1 e'.2 q.2 r = P1991.move z a ha ⁻¹' limitOf MosaicPiece.part x e.1 e.2 q.1 r := by
  have h := hp.2.2.2.2.2.2.1 (Encodable.encode r)
  have e1 : ∀ {Ω : Type} [MeasurableSpace Ω] (x : RawSurfaceData Ω) (e : LocalChartType) (s : Ω × MosaicMarks), limitOf MosaicPiece.part x e.1 e.2 s r = pieceSet x e.1 e.2 s (Encodable.encode r) := fun x e s => by
    have h1 : refineCode (Encodable.encode r) = r := by unfold refineCode; rw [Encodable.encodek]; rfl
    unfold limitOf pieceSet; rw [h1]; cases r <;> rfl
  rw [P1991.move_coe, e1, e1]; exact h

/-- Names of one node. -/
theorem node_twin (hn : TwinNames L N e e' q) (i : ℕ) (b : S12.Address) {w} (h : trees L e.1 e.2 q.1 i b = .inr w) :
    ∃ w', trees N e'.1 e'.2 q.2 i b = .inr w' ∧ w'.2.1 = w.2.1 ∧ w'.2.2.1 = w.2.2.1 ∧ w'.2.2.2.1 = w.2.2.2.1 ∧ labels w' = labels w := by
  have h1 : (trees N e'.1 e'.2 q.2 i b).map id nodeNames = (trees L e.1 e.2 q.1 i b).map id nodeNames := hn.2 i b
  rw [h] at h1
  rcases h2 : trees N e'.1 e'.2 q.2 i b with u | w'
  · rw [h2] at h1; cases h1
  · rw [h2] at h1
    have h3 : nodeNames w' = nodeNames w := Sum.inr.inj h1
    have g : ∀ {γ : Type} (f : S12.PrimaryNode → γ), f (nodeNames w') = f (nodeNames w) := fun f => congrArg f h3
    exact ⟨w', rfl, g fun v => v.2.1, g fun v => v.2.2.1, g fun v => v.2.2.2.1, g labels⟩

theorem shown_pos {v : SurfaceInput} {n : Unit ⊕ S12.PrimaryNode} {d : S12.Address} (h : Shown v n d) : Pos v d ↔ nodePositive n := by
  obtain ⟨w, p, rfl, h1, h2⟩ := h
  have h3 : w.2.1 = p.2.1 := (Prod.mk.inj h2).1
  refine ⟨fun ⟨p', h4, h5⟩ => ?_, fun h4 => ⟨p, h1, h3.symm.trans h4⟩⟩
  cases Option.some.inj (h1.symm.trans h4); exact h3.trans h5

/-- Signs and directions of two places with the same names. -/
theorem shown_twin (hn : TwinNames L N e e' q) {v v' : SurfaceInput} {i : ℕ} {b d d' : S12.Address} (h : Shown v (trees L e.1 e.2 q.1 i b) d) (h' : Shown v' (trees N e'.1 e'.2 q.2 i b) d') :
    (Pos v' d' ↔ Pos v d) ∧ (Up v' d' ↔ Up v d) := by
  obtain ⟨w, p, h1, h2, h3⟩ := h
  obtain ⟨w', p', h1', h2', h3'⟩ := h'
  obtain ⟨w₂, g1, g2, g3, -⟩ := node_twin hn i b h1
  obtain rfl := Sum.inr.inj (h1'.symm.trans g1)
  have k1 : p'.2.1 = p.2.1 := (Prod.mk.inj h3').1.symm.trans (g2.trans (Prod.mk.inj h3).1)
  have k2 : p'.2.2.1 = p.2.2.1 := (Prod.mk.inj h3').2.symm.trans (g3.trans (Prod.mk.inj h3).2)
  constructor <;> constructor <;> rintro ⟨p₀, h4, h5⟩
  · cases Option.some.inj (h2'.symm.trans h4); exact ⟨p, h2, k1.symm.trans h5⟩
  · cases Option.some.inj (h2.symm.trans h4); exact ⟨p', h2', k1.trans h5⟩
  · cases Option.some.inj (h2'.symm.trans h4); exact ⟨p, h2, k2.symm.trans h5⟩
  · cases Option.some.inj (h2.symm.trans h4); exact ⟨p', h2', k2.trans h5⟩

theorem kept_twin (hn : TwinNames L N e e' q) {i : ℕ} {b : S12.Address} {w w' : S12.PrimaryNode} (hs : w'.2.2.2.1 = w.2.2.2.1) (hl : labels w' = labels w) {g₀ g : ℝ} {k : ℕ}
    (h : KeptLeft (trees L e.1 e.2 q.1 i) b w g₀ k g) : KeptLeft (trees N e'.1 e'.2 q.2 i) b w' g₀ k g := by
  obtain ⟨j, r, ⟨u, ρ, h1, h2, h3, h4⟩, h5, h6, h7⟩ := h
  obtain ⟨u', g1, -, -, g2, g3⟩ := node_twin hn i _ h1
  exact ⟨j, r, ⟨u', ρ, g1, g2.trans h2, by rw [g3]; exact h3, h4⟩, by rw [hl]; exact h5, by unfold past; rw [hs]; exact h6, h7⟩

/-- **First half.** -/
theorem node_order (ha : a ≠ 0) (hp : TwinPieces x y z a K U e e' q) (hn : TwinNames L N e e' q) (W : Walked (surfaceInput x q.1.1)) (W' : Walked (surfaceInput y q.2.1))
    (P : NodePlace x L e.1 e.2 q.1) (P' : NodePlace y N e'.1 e'.2 q.2) (Q : LabelOrder x L e.1 e.2 q.1) (Q' : LabelOrder y N e'.1 e'.2 q.2) (t : ℝ) : TwinNodeOrder x y L N t e e' q := by
  intro i b C C' ζ ζ' τ τ' σ σ' hr hr'
  obtain ⟨l, s, p, m, a1, a2, a3, a4, a5, a6, a7, a8⟩ := P i b C ζ τ σ hr
  obtain ⟨l', s', p', m', b1, b2, b3, b4, b5, b6, b7, b8⟩ := P' i b C' ζ' τ' σ' hr'
  obtain ⟨Z, c, hZ, w⟩ := W l p a1
  obtain ⟨Z', c', hZ', w'⟩ := W' l' p' b1
  obtain rfl : Z = s + ζ := ENNReal.coe_injective (hZ.symm.trans a3)
  obtain rfl : Z' = s' + ζ' := ENNReal.coe_injective (hZ'.symm.trans b3)
  have T := thread_of (own := univ) w a2 le_rfl a4.injOn (fun k _ => a6 k) (fun k hk => hr.inside k hk) fun j k' u h1 h2 _ => (a7 j k' u h1 h2).imp fun k h => ⟨mem_univ _, h⟩
  have T' := thread_of (own := univ) w' b2 le_rfl b4.injOn (fun k _ => b6 k) (fun k hk => hr'.inside k hk) fun j k' u h1 h2 _ => (b7 j k' u h1 h2).imp fun k h => ⟨mem_univ _, h⟩
  have hK : ∀ k ∈ (univ : Set ℕ), core .marks (surfaceInput y q.2.1) (kid l' (m' k)) = P1991.move z a ha ⁻¹' core .marks (surfaceInput x q.1.1) (kid l (m k)) := fun k _ => by
    rw [← (a8 k).1, ← (b8 k).1, pieces_twin hp ha]
  have hs := fun k => shown_twin hn (a8 k).2 (b8 k).2
  have h1 := T.sides T' _ hK (fun k _ => (hs k).1) fun k _ => (hs k).2
  -- two children with labels of the left side
  have hw : ∃ w₀, trees L e.1 e.2 q.1 i b = .inr w₀ := by
    rcases h : trees L e.1 e.2 q.1 i b with u | w₀
    · exfalso
      have h2 := hr.jump 0 (mem_univ _)
      have h3 := hr.size 0 (mem_univ _)
      rw [h] at h2
      have : (𝓝[<] τ 0).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, (hr.inside 0 (mem_univ _)).1⟩
      have h4 : ∀ u, nodePath (.inl () : Unit ⊕ S12.PrimaryNode) u = 0 := fun u => by
        ext i; fin_cases i <;> simp [nodePath, stepWordPath, GMCTilings.stepPath, F05.peelingTime]
      have h5 := tendsto_nhds_unique ((tendsto_const_nhds (x := (0 : EuclideanSpace ℝ (Fin 2)))).congr fun u => (h4 u).symm) h2
      rw [h4 (τ 0), eq_comm, sub_eq_self] at h5
      have h6 := congrArg (fun f : EuclideanSpace ℝ (Fin 2) => f (σ 0)) h5
      simp only [PiLp.single_apply, ite_true, PiLp.zero_apply, signed] at h6
      split_ifs at h6 <;> linarith
    · exact ⟨w₀, rfl⟩
  obtain ⟨w₀, hw⟩ := hw
  obtain ⟨w₁, hw', -, -, n1, n2⟩ := node_twin hn i b hw
  obtain ⟨⟨j₀, r₀, hf⟩, hQ⟩ := Q i b w₀ C ζ τ σ hw hr
  obtain ⟨⟨k, k', g, h, c1, c2, c3, c4⟩, hQ⟩ := hQ j₀ r₀ hf
  obtain ⟨d1, d2, d3, d4, d5, d6⟩ := hQ k k' g h c1 c2 c3 c4
  have e0 : past w₁ r₀ = past w₀ r₀ := by unfold past; rw [n1]
  obtain ⟨-, -, -, -, d5', -⟩ := ((Q' i b w₁ C' ζ' τ' σ' hw' hr').2 j₀ r₀ (by rw [n2]; exact hf)).2 k k' g h c1 (by rw [e0]; exact kept_twin hn n1 n2 c2) (by rw [e0]; exact kept_twin hn n1 n2 c3) c4
  have h2 := T.order T' _ hK (fun k _ => (hs k).1) ⟨k, mem_univ _, k', mem_univ _, fun h => d1 ((shown_pos (a8 k).2).1 h), add_lt_add_right d5 s, add_lt_add_right d5' s', fun u hu h3 => by
    obtain ⟨p₁, f1, -⟩ := born_kid (a6 k)
    obtain ⟨p₂, f2, -⟩ := born_kid (a6 k')
    refine w.late (m k) (m k') 0 _ _ p₁ p₂ p (by rw [← d3]; exact a6 k) (by rw [← d4]; exact a6 k') f1 f2 (neg_of f1 fun h => d1 ((shown_pos (a8 k).2).1 h)) (neg_of f2 fun h => d2 ((shown_pos (a8 k').2).1 h)) a1
      (add_lt_add_right d5 s) s u hu.1 hu.2 (fun r r1 r2 => ?_) h3
    obtain ⟨r, rfl⟩ := exists_add_of_le r1.le
    have := d6 r (lt_of_add_lt_add_left r2)
    rwa [a5, a5] at this⟩
  exact fun k hk => ⟨h1 k hk, fun j hj => by have := h2 k hk j hj; simpa only [add_le_add_iff_left] using this⟩

/-- Two times in a window are in order if a rational part separates them. -/
theorem cut_lt {ζ s t : ℝ≥0} (h0 : 0 < s) (h1 : t < ζ) : s < t ↔ ∃ u : ℚ, 0 < u ∧ u < 1 ∧ (s : ℝ) < u * ζ ∧ ¬ (t : ℝ) < u * ζ := by
  have hζ : (0 : ℝ) < ζ := NNReal.coe_pos.2 (h1.trans_le' zero_le)
  constructor
  · intro h
    have h2 : (s : ℝ) / ζ < t / ζ := div_lt_div_of_pos_right (NNReal.coe_lt_coe.2 h) hζ
    obtain ⟨u, h3, h4⟩ := exists_rat_btwn h2
    refine ⟨u, by exact_mod_cast (div_pos (NNReal.coe_pos.2 h0) hζ).trans h3, by exact_mod_cast h4.trans ((div_lt_one hζ).2 (NNReal.coe_lt_coe.2 h1)), (div_lt_iff₀ hζ).1 h3, not_lt.2 ((lt_div_iff₀ hζ).1 h4).le⟩
  · rintro ⟨u, -, -, h2, h3⟩
    exact NNReal.coe_lt_coe.1 (h2.trans_le (not_lt.1 h3))

/-- One sweep has one place. -/
theorem same_place {c : FiniteChartCode} {b : Fin c.blocks} {s : Ω × MosaicMarks} {k p p' : ℕ} (h : SweepAt c b k p) (h' : SweepAt c b k p') :
    limitOf MosaicPiece.part x c b s (.inr (p,0,1)) = limitOf MosaicPiece.part x c b s (.inr (p',0,1)) := by
  obtain ⟨i, n, t, u, h1, h2, h3⟩ := h
  obtain ⟨i', n', t', u', h1', h2', h3'⟩ := h'
  obtain rfl : i = i' := P878.rank_injective MosaicRequest.isSweep h2 h2' rfl rfl (Option.some.inj (h3.symm.trans h3'))
  unfold limitOf
  congr 1; funext j; congr 1
  show ((blockPiece c b _ _ _ p).map fun p => p.part 0 (min 1 1)).getD ∅ = ((blockPiece c b _ _ _ p').map fun p => p.part 0 (min 1 1)).getD ∅
  rw [P1996.piece_at h1 h2, P1996.piece_at h1' h2]

/-- **Second half.** -/
theorem sweep_order (ha : a ≠ 0) (hp : TwinPieces x y z a K U e e' q) (hn : TwinNames L N e e' q) (W : Walked (surfaceInput x q.1.1)) (W' : Walked (surfaceInput y q.2.1))
    (P : SweepPlace x L e.1 e.2 q.1) (P' : SweepPlace y N e'.1 e'.2 q.2) (Q : SweepShare x L e.1 e.2 q.1) (Q' : SweepShare y N e'.1 e'.2 q.2) (t : ℝ) : TwinSweepOrder x y L N t e e' q := by
  have real : ∀ {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω} {e : LocalChartType} {K : Set ℂ} {s : Ω × MosaicMarks}, GoodChart x e.1 e.2 K s → ∃ y P m, e.1.Realized y P m := fun h => by
    obtain ⟨n, hn⟩ := mem_iUnion.1 h.1
    obtain ⟨j, hj⟩ := Eventually.exists hn
    exact ⟨_, _, _, hj.2⟩
  have hx := real hp.2.2.2.1
  have hx' := real hp.2.2.2.2.1
  have hS := hp.2.2.1
  have hT := hS.2.2.2.2.2.1
  have pre : ∀ r r', limitOf MosaicPiece.part x e.1 e.2 q.1 r ⊆ limitOf MosaicPiece.part x e.1 e.2 q.1 r' ↔ limitOf MosaicPiece.part y e'.1 e'.2 q.2 r ⊆ limitOf MosaicPiece.part y e'.1 e'.2 q.2 r' := fun r r' => by
    rw [pieces_twin hp ha r, pieces_twin hp ha r', (P1991.move z a ha).surjective.preimage_subset_preimage_iff]
  have eqv : ∀ r r', limitOf MosaicPiece.part x e.1 e.2 q.1 r = limitOf MosaicPiece.part x e.1 e.2 q.1 r' ↔ limitOf MosaicPiece.part y e'.1 e'.2 q.2 r = limitOf MosaicPiece.part y e'.1 e'.2 q.2 r' := fun r r' => by
    rw [subset_antisymm_iff, subset_antisymm_iff, pre, pre]
  have place : ∀ {k p}, SweepAt e.1 e.2 k p → SweepAt e'.1 e'.2 k p := fun h => sweepAt_twin hx hx' hS.2.1 (fun p p' k k' l l' h1 h2 h3 h4 => by
    constructor
    · rintro rfl
      exact Q'.2 _ _ _ _ h3 h4 ((eqv _ _).1 (same_place h1 h2))
    · rintro rfl
      exact Q.2 _ _ _ _ h1 h2 ((eqv _ _).2 (same_place h3 h4))) h
  intro k r r' hk hk'
  obtain ⟨p, i, n, t₀, u₀, g1, g2, rfl⟩ := P2079.row_sweep hx (List.mem_of_getElem? hk)
  have hat : SweepAt e.1 e.2 k p := ⟨i, n, t₀, u₀, g1, g2, hk⟩
  have hat' := place hat
  have he : sweepOwn y e'.1 e'.2 q.2 k = sweepOwn x e.1 e.2 q.1 k := by
    ext j
    rw [Q.1 k p hat j, Q'.1 k p hat' j, hT, pre]
  refine ⟨he, fun C C' ζ ζ' τ τ' σ σ' hr hr' => ?_⟩
  obtain ⟨⟨l, s, w, m, a1, a2, a3, a4, a5, a6, a7⟩, a8⟩ := P k _ hk C ζ τ σ hr
  obtain ⟨⟨l', s', w', m', b1, b2, b3, b4, b5, b6, b7⟩, b8⟩ := P' k _ hk' C' ζ' τ' σ' hr'
  rw [he] at hr' b4 b5 b6 b7 b8
  obtain ⟨Z, c, hZ, w⟩ := W l w a1
  obtain ⟨Z', c', hZ', w'⟩ := W' l' w' b1
  rw [hZ, ENNReal.coe_le_coe] at a3
  rw [hZ', ENNReal.coe_le_coe] at b3
  have T := thread_of w a2 a3 a4 a5 hr.inside a6
  have T' := thread_of w' b2 b3 b4 b5 hr'.inside b6
  have hK : ∀ i ∈ sweepOwn x e.1 e.2 q.1 k, core .marks (surfaceInput y q.2.1) (kid l' (m' i)) = P1991.move z a ha ⁻¹' core .marks (surfaceInput x q.1.1) (kid l (m i)) := fun i hi => by
    rw [← (a7 i hi).1, ← (b7 i hi).1, pieces_twin hp ha]
  have hs := fun i hi => shown_twin hn (a7 i hi).2 (b7 i hi).2
  refine fun i hi => ⟨T.sides T' _ hK (fun i hi => (hs i hi).1) (fun i hi => (hs i hi).2) i hi, fun j hj => ?_⟩
  rw [← not_lt, ← not_lt, not_iff_not, cut_lt (hr.inside i hi).1 (hr.inside j hj).2, cut_lt (hr'.inside i hi).1 (hr'.inside j hj).2]
  refine exists_congr fun u => and_congr_right fun h1 => and_congr_right fun h2 => ?_
  rw [← a8 p hat u h1 h2 i hi, ← a8 p hat u h1 h2 j hj, ← b8 p hat' u h1 h2 i hi, ← b8 p hat' u h1 h2 j hj, pre, pre]

end
end CriticalFK.P2024
