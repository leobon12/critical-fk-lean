import CriticalFK.P2010Caller
import CriticalFK.P1172Fan

/-! P2010, gluing: `P1172.glue_level'` with the labels of the frontiers of the caller in the same frame. -/
noncomputable section
open Set Filter Topology Metric MeasureTheory
open scoped Classical
namespace CriticalFK.P2010
open S48 I01 S03 P658 P911 P660 P1172

variable {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] {T : TreeSpace Ω} {Φ : FanSpace T Z} {z : Z}

/-- `P1172.glue_level'` with the labels of the level. -/
theorem glue_seen (hcap : S48.CapSphere) (hmap : S48.LevelMap) (hlifts : S48.LevelLifts) (hhome : S48.NearHomeomorphism)
    (hnear : S48.LevelNear) (hS : LevelSweeps) (hRi : LevelRings) (hD : CallerDarts) (hR : P658.Regular Φ z) (hM : ModGood Φ z)
    {a : List ℕ} (hI : S07.IntrinsicClock (T.path (Φ.node z a))) {L : LevelData} {k : ℕ → ℕ} {x : ∀ n, FiniteSample (k n)} {c : ∀ n, FanCaller (ST1.representative (x n).1.1)}
    {r : ∀ n, DiskDart (L.x n).1.2 ≃ DiskDart (c n).disk.filling.2} (hv : ∀ n, P656.CallerValid (c n))
    (hr : ∀ n, IsReroot (L.x n).1 (c n).disk.filling (c n).sourceIndex (r n))
    (hsp : ∀ n, L.split n = callerSplit (x n) (c n)) (hw : ∀ n, L.word n = callerSteps (x n) (c n))
    (hL : Level T (Φ.node z a) L) (hcons : Consistent T (Φ.node z a) L) (e : ℕ)
    (hkid : ∀ i, ∀ ε > 0, ∀ᶠ n in atTop, ∃ c', descendCaller (x n) (c n) [i] = some c' ∧
      ∃ g, (L.pieces n)[L.step (bySize (Φ.path z a) i) n]? = some ⟨c'.disk.filling, g⟩ ∧ (∀ b, (c n).disk.dart (r n (g b)) = c'.disk.dart b) ∧
        ∃ F : Frame c'.disk.filling, FineH Φ z (a ++ [i]) e ε (x n) c' c'.disk.dart F
          (T.disk (T.shift (bySize (Φ.path z a) i) (Φ.node z a))))
    (J : ∀ n, JoinedDisk (L.x n).1.1 (L.x n).1.2) (hJ : ∀ n, (J n).Exact) :
    ∃ H : ∀ n, Frame (L.x n).1, (∀ n, (H n).cap = J n) ∧ ∀ ε > 0, ∀ᶠ n in atTop,
      SpatialNear ε (below Φ z a (e + 1)) (H n) (T.disk (Φ.node z a)) ∧
      (∀ (i : ℕ) (b : List ℕ), b.length ≤ e → (∀ j ∈ i :: b, (j:ℝ) < 1 / ε) →
        Under Φ z a ε (x n) (c n) (fun β => (c n).disk.dart (r n β)) (H n) (i :: b)) ∧
      (∀ b : List ℕ, b.length < e + 1 → (∀ j ∈ b, (j:ℝ) < 1 / ε) → ∀ m : ℕ, (m : ℝ) < 1 / ε →
        HeldAt Φ z a (x n) (c n) (fun β => (c n).disk.dart (r n β)) (H n) b m) ∧
      LevelSeen T (Φ.node z a) ε (L.x n) (L.split n) (L.word n) (H n) := by
  let f : ∀ n, DiskDart (L.x n).1.2 → TutteSide (ST1.representative (x n).1.1) := fun n β => (c n).disk.dart (r n β)
  have hf (n : ℕ) : Function.Injective (f n) := (hv n).1.comp (r n).injective
  obtain ⟨F, hF⟩ := choose_kids (s := bySize (Φ.path z a)) hcap hL (hR.2.2.2.2.2 a).1 (rank_piece hR a)
    (Q := fun ε i n P F => ∃ c', descendCaller (x n) (c n) [i] = some c' ∧
        FineH Φ z (a ++ [i]) e ε (x n) c' (f n ∘ P.dart) F (T.disk (T.shift (bySize (Φ.path z a) i) (Φ.node z a))))
    (fun h0 h ⟨c', h1, h2⟩ => ⟨c', h1, h2.mono h0 h⟩)
    (fun i ε hε => (hkid i ε hε).mono fun n ⟨c', h1, g, h2, h3, F, h4⟩ P hP _ => by
      obtain rfl := Option.some.inj (h2.symm.trans hP)
      refine ⟨F, c', h1, ?_⟩
      rw [show f n ∘ (⟨c'.disk.filling, g⟩ : Piece (L.x n).1).dart = c'.disk.dart from funext h3]
      exact h4)
  have hK : KidsNear T (Φ.node z a) L F (kidCells Φ z a e) := by
    refine ⟨?_, fun j hj ε hε => ?_⟩
    · rintro j K ⟨i, -, b, -, rfl⟩
      exact (view_good hR b (a ++ [i])).2.image_subset
    · obtain ⟨i, rfl⟩ := rank_of_piece hR hj
      filter_upwards [hF i ε hε] with n hn P hP hp
      obtain ⟨c', -, h⟩ := hn P hP hp
      exact spatialNear_sub (fun K hK => ⟨i, rfl, hK⟩) h.fine.space
  obtain ⟨G, hg⟩ := hmap Ω T _ L hL hcons F _ hK J hJ
  have hl := hlifts Ω T _ L hL F _ hK J hJ G hg
  obtain ⟨H, hH, hfollow⟩ := hhome (fun n => (L.x n).1) J (T.disk (Φ.node z a))
    hL.2.2.2.1.1 hL.1 (P491.size_pos hL) hJ G hg.1 hg.2.1 hl
  have hg' := P492.isLevelMap_transport hH hg
  obtain ⟨hs, ha⟩ := hnear Ω T _ L hL F _ hK H _ hg' hfollow
  refine ⟨H, hH, fun ε hε => ?_⟩
  have hpos (i : ℕ) : ∀ᶠ n in atTop, ∃ P, (L.pieces n)[L.step (bySize (Φ.path z a) i) n]? = some P ∧ 0 < P.filling.1 := by
    filter_upwards [hkid i 1 one_pos] with n ⟨c', _, g, h2, _, F, _⟩
    exact ⟨_, h2, P492.frame_perimeter_pos F⟩
  have hall : ∀ᶠ n in atTop, ∀ b' ∈ {b' : List ℕ | b'.length ≤ e + 1 ∧ ∀ j ∈ b', (j:ℝ) < 1 / ε}, b' ≠ [] →
      Under Φ z a ε (x n) (c n) (f n) (H n) b' := by
    refine (finite_addresses (e + 1) (1 / ε)).eventually_all.2 fun b' hb' => ?_
    cases b' with
    | nil => exact Eventually.of_forall fun _ h => (h rfl).elim
    | cons i b =>
      exact (address_near hcap hR hL hg' hfollow ha i e b (by simpa using hb'.1) (hpos i)
        (fun ε hε => (hF i ε hε).mono fun n hn P hP hp => (hn P hP hp).imp fun c' h => ⟨h.1, h.2.fine⟩) ε hε).mono fun _ h _ => h
  -- the estimates
  have hfin : {m : ℕ | (m : ℝ) < 1 / ε}.Finite := (finite_lt_nat ⌈1 / ε⌉₊).subset fun i hi => by
    exact_mod_cast (show (i:ℝ) < 1 / ε from hi).trans_le (Nat.le_ceil _)
  have hheld : ∀ᶠ n in atTop, ∀ b' ∈ {b' : List ℕ | b'.length ≤ e ∧ ∀ j ∈ b', (j:ℝ) < 1 / ε}, ∀ m ∈ {m : ℕ | (m : ℝ) < 1 / ε},
      HeldAt Φ z a (x n) (c n) (f n) (H n) b' m := by
    refine (finite_addresses e (1 / ε)).eventually_all.2 fun b' hb' => hfin.eventually_all.2 fun m _ => ?_
    cases b' with
    | nil =>
      have hN := hM.1 a hL.2.2.2.2.1 m
      filter_upwards [hS Ω T _ L hL F _ hK H _ hg' hfollow m _ (nodeS_pos ..) hN, hRi Ω T _ L hL F _ hK H _ hg' hfollow m _ (nodeS_pos ..) hN]
        with n h1 h2
      refine ⟨c n, rfl, fun B hB => ?_⟩
      rw [List.append_nil] at hB
      obtain ⟨h3, B', h4, h5⟩ := hD _ (x n) (c n) (hv n) (L.x n) (r n) (hr n) (L.pieces n) (by rw [← hsp n, ← hw n]; exact hL.2.1 n) _ _ B hB
      refine ⟨h3, ?_⟩
      rw [← hsp n, ← hw n] at h4
      have h6 : HeldIn (1 / (2 * ((m : ℝ) + 1))) (H n) id B' := h4.elim (h1 B') (h2 B')
      intro β β' hβ hβ' q hq q' hq'
      refine (h6 β β' (h5 β hβ) (h5 β' hβ') q hq q' hq').trans_le (one_div_le_one_div_of_le (by positivity) ?_)
      have : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg _
      linarith
    | cons i b =>
      set m' := carry T (Φ.node z a) (bySize (Φ.path z a) i) m
      obtain ⟨M, hM0, hbM, hmM⟩ : ∃ M : ℝ, 0 < M ∧ (∀ i ∈ b, (i:ℝ) < M) ∧ (m' : ℝ) < M := by
        refine ⟨(b.sum : ℝ) + m' + 1, by positivity, fun i hi => ?_, ?_⟩
        · have : (i : ℝ) ≤ b.sum := by exact_mod_cast List.le_sum_of_mem hi
          have := Nat.cast_nonneg (α := ℝ) m'
          linarith
        · have := Nat.cast_nonneg (α := ℝ) b.sum
          linarith
      have hMM : 1 / (1 / M) = M := one_div_one_div M
      filter_upwards [hpos i, hF i (1 / M) (by positivity), P491.child_cells_agree hL F H ha (rank_piece hR a i)
        (show (0:ℝ) < 1 / (16 * ((m : ℝ) + 1)) by positivity)] with n ⟨P, hP, hp⟩ g1 g2
      obtain ⟨c₁, hc₁, h1⟩ := g1 P hP hp
      have hb : b.length < e := by simpa using hb'.1
      exact held_cons hcap (hf n) hc₁ (hM.2 a i m) (h1.fine.sits b hb.le fun i hi => (hbM i hi).trans_eq hMM.symm)
        (h1.held b hb (fun i hi => (hbM i hi).trans_eq hMM.symm) m' (hmM.trans_eq hMM.symm)) (g2 P hP hp)
  filter_upwards [hs ε hε, hall, hheld, level_seen hL hI H hg' hfollow hε] with n h1 h2 h3 h4
  exact ⟨spatialNear_sub (lift_kidCells a e) h1, fun i b hb hl => h2 (i :: b) ⟨by simpa using hb, hl⟩ (List.cons_ne_nil _ _),
    fun b hb hl m hm => h3 b ⟨Nat.lt_succ_iff.1 hb, hl⟩ m hm, h4⟩

end CriticalFK.P2010
