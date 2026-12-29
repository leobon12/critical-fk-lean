import CriticalFK.P911Data
import CriticalFK.P911Choose
import CriticalFK.P492SampleStep
import CriticalFK.P492Addresses

/-! P911: one level of the gluing. From fine frames of the children to frames of the source-rooted fillings of the parents. -/
noncomputable section
open Set Filter Topology Metric MeasureTheory
open scoped Classical
namespace CriticalFK.P911
open S48 I01 S03 P491

variable {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] {T : TreeSpace Ω} {Φ : FanSpace T Z} {z : Z}
  {a : List ℕ} {L : LevelData} {k : ℕ → ℕ} {x : ∀ n, FiniteSample (k n)} {c : ∀ n, FanCaller (ST1.representative (x n).1.1)}
  {f : ∀ n, DiskDart (L.x n).1.2 → TutteSide (ST1.representative (x n).1.1)}

/-- One address below the child of rank `i`, seen in the parent. -/
theorem address_near (hcap : S48.CapSphere) (hR : P658.Regular Φ z) (hL : Level T (Φ.node z a) L)
    {F : ChildFrames L} {H : ∀ n, Frame (L.x n).1} {G : ∀ n, Cap (H n).cap → ℂ}
    (hG : IsLevelMap T (Φ.node z a) L (fun n => (H n).cap) F G) (hH : FramesFollow H G)
    (hA : ChildAgree T (Φ.node z a) L (fun n => (H n).cap) F (fun n u => plane ((H n).place u)))
    (i e : ℕ) (b : List ℕ) (hb : b.length ≤ e) {y : LoopDisk}
    (hkid : ∀ᶠ n in atTop, ∃ P, (L.pieces n)[L.step (bySize (Φ.path z a) i) n]? = some P ∧ 0 < P.filling.1)
    (hF : ∀ ε > 0, ∀ᶠ n in atTop, ∀ P (hP : (L.pieces n)[L.step (bySize (Φ.path z a) i) n]? = some P) (hp : 0 < P.filling.1),
      ∃ c', descendCaller (x n) (c n) [i] = some c' ∧
        Fine Φ z (a ++ [i]) e ε (x n) c' (f n ∘ P.dart) (F n _ P hP hp) y) :
    ∀ ε > 0, ∀ᶠ n in atTop, Under Φ z a ε (x n) (c n) (f n) (H n) (i :: b) := by
  intro ε hε
  have hj := rank_piece hR a i
  obtain ⟨δ₁, hδ₁, h1⟩ := spatial_chart (T.shut (Φ.node z a) (bySize (Φ.path z a) i)) (rank_closed hR a i)
    (view_compact hR (a ++ [i]) b) hε
  obtain ⟨δ₂, hδ₂, h2⟩ := uniform_chart (T.shut (Φ.node z a) (bySize (Φ.path z a) i)) (show 0 < ε / 3 by positivity)
  obtain ⟨δ₃, hδ₃, h3⟩ := uniform_some (show 0 < ε / 3 by positivity)
  obtain ⟨M, hM, hbM⟩ : ∃ M : ℝ, 0 < M ∧ ∀ i ∈ b, (i:ℝ) < M := by
    refine ⟨(b.sum : ℝ) + 1, by positivity, fun i hi => ?_⟩
    have := List.le_sum_of_mem hi
    exact_mod_cast Nat.lt_succ_of_le this
  have hδ : 0 < min (min δ₁ δ₂) (1 / M) := lt_min (lt_min hδ₁ hδ₂) (by positivity)
  filter_upwards [hkid, hF _ hδ, child_cells_agree hL F H hA hj hδ₁, hG.2.2.2.1 δ₃ hδ₃, hH (ε / 3) (by positivity),
    matched_flag_close hcap hL F H G hG hH hj (ε / 3) (by positivity)] with n ⟨P, hP, hp⟩ g2 g3 g4 g5 g6
  obtain ⟨c', hc', hf⟩ := g2 P hP hp
  obtain ⟨c'', hc'', g, hg, S⟩ := hf.sits b hb fun i hi => (hbM i hi).trans_le (by
    rw [le_one_div hM hδ]; exact min_le_right _ _)
  have hE := explores_embedding (hL.2.1 n) (List.mem_of_getElem? hP)
  refine ⟨c'', ?_, P.dart ∘ g, hg, S.emb.comp hE, ?_, fun h => (h (List.cons_ne_nil _ _)).elim, ?_⟩
  · rw [show i :: b = [i] ++ b from rfl, P910.descend_append, hc']; exact hc''
  · intro β q hq
    obtain ⟨u, hu, hd⟩ := g3 P hP hp (g β) q hq
    obtain ⟨v, hv, hv'⟩ := S.near β u hu
    exact h1 q (P492.frame_dart_closed hcap (H n) _ hq) u (P492.frame_dart_closed hcap _ _ hu) hd
      ⟨v, hv, hv'.trans_le ((min_le_left _ _).trans (min_le_left _ _))⟩
  · intro _ β hβ t ht p p' hq hq'
    rcases g4 t with hs | ⟨j', hj', P', hP', hp', t₁, htt⟩
    · have hq := (frame_side_iff hcap (size_pos hL n) (H n) _).2 hq
      have hq' := (frame_side_iff hcap (size_pos hL n) (H n) _).2 hq'
      have hc := h3 _ ((hG.1 n).2 hq) _ ((hG.1 n).2 hq') (hs p p' hq hq')
      have hd' := dist_triangle4 ((H n).place (spot (H n).cap t p)) (OnePoint.some (G n (spot (H n).cap t p)))
        (OnePoint.some (G n (spot (H n).cap t p'))) ((H n).place (spot (H n).cap t p'))
      have heq := g5 _ hq'
      rw [dist_comm] at heq
      linarith [g5 _ hq]
    · obtain ⟨α, hα, he, hb'⟩ := sameFlag_base P' (explores_embedding (hL.2.1 n) (List.mem_of_getElem? hP'))
        (F n _ P' hP' hp') (H n) htt ht
      have hidx := same_index (hL.2.1 n) hP hP' he
      revert hP' hp' t₁
      rw [← hidx]
      intro hP' hp' t₁ htt hb'
      obtain rfl := Option.some.inj (hP.symm.trans hP')
      obtain rfl : g β = α := hE.inj he
      have hdeep : b ≠ [] := fun h0 => (inner_iff _).1 hα (S.top (not_not.2 h0) β hβ)
      have hsm := S.rim hdeep β hβ t₁ hb'
      obtain ⟨q, rfl⟩ := samePoint_surj t₁ t p
      obtain ⟨q', rfl⟩ := samePoint_surj t₁ t p'
      have k1 := g6 P hP hp t₁ t htt q
      have k2 := g6 P hP hp t₁ t htt q'
      obtain ⟨u, hu, -⟩ := htt
      have k3 := fun q => P492.frame_dart_closed hcap (F n _ P hP hp) u ⟨_, flag_cell _ hu q, rfl⟩
      have k4 := h2 _ (k3 q) _ (k3 q') ((hsm q q' (k3 q) (k3 q')).trans_le ((min_le_left _ _).trans (min_le_right _ _)))
      rw [dist_comm] at k2
      exact (dist_triangle4 _ _ _ _).trans_lt ((add_lt_add (add_lt_add k1 k4) k2).trans_eq (by ring))

theorem rank_of_piece (hR : P658.Regular Φ z) {j : ℕ} (hj : (T.piece (Φ.node z a) j).isSome) :
    ∃ i, bySize (Φ.path z a) i = j := by
  apply (hR.2.2.2.2.2 a).2.2 j
  have h := (P492.piece_isSome_iff (hR.1 a) j).1 hj
  cases he : S07.jumpEnumeration (Φ.path z a) j with
  | some _ => rfl
  | none =>
    have : S07.jumpSize (T.path (Φ.node z a)) j = 0 := by
      have he' : S07.jumpEnumeration (T.path (Φ.node z a)) j = none := he
      simp [S07.jumpSize, he']
    exact absurd h (by rw [this]; exact lt_irrefl _)

theorem glue_level (hcap : S48.CapSphere) (hmap : S48.LevelMap) (hlifts : S48.LevelLifts) (hhome : S48.NearHomeomorphism)
    (hnear : S48.LevelNear) (hR : P658.Regular Φ z) (hL : Level T (Φ.node z a) L) (hcons : Consistent T (Φ.node z a) L) (e : ℕ)
    (hkid : ∀ i, ∀ ε > 0, ∀ᶠ n in atTop, ∃ c', descendCaller (x n) (c n) [i] = some c' ∧
      ∃ g, (L.pieces n)[L.step (bySize (Φ.path z a) i) n]? = some ⟨c'.disk.filling, g⟩ ∧ (∀ b, f n (g b) = c'.disk.dart b) ∧
        ∃ F : Frame c'.disk.filling, Fine Φ z (a ++ [i]) e ε (x n) c' c'.disk.dart F
          (T.disk (T.shift (bySize (Φ.path z a) i) (Φ.node z a))))
    (J : ∀ n, JoinedDisk (L.x n).1.1 (L.x n).1.2) (hJ : ∀ n, (J n).Exact) :
    ∃ H : ∀ n, Frame (L.x n).1, (∀ n, (H n).cap = J n) ∧ ∀ ε > 0, ∀ᶠ n in atTop,
      SpatialNear ε (below Φ z a (e + 1)) (H n) (T.disk (Φ.node z a)) ∧
      ∀ (i : ℕ) (b : List ℕ), b.length ≤ e → (∀ j ∈ i :: b, (j:ℝ) < 1 / ε) → Under Φ z a ε (x n) (c n) (f n) (H n) (i :: b) := by
  obtain ⟨F, hF⟩ := choose_kids (s := bySize (Φ.path z a)) hcap hL (hR.2.2.2.2.2 a).1 (rank_piece hR a)
    (Q := fun ε i n P F => ∃ c', descendCaller (x n) (c n) [i] = some c' ∧
        Fine Φ z (a ++ [i]) e ε (x n) c' (f n ∘ P.dart) F (T.disk (T.shift (bySize (Φ.path z a) i) (Φ.node z a))))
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
      exact spatialNear_sub (fun K hK => ⟨i, rfl, hK⟩) h.space
  obtain ⟨G, hg⟩ := hmap Ω T _ L hL hcons F _ hK J hJ
  have hl := hlifts Ω T _ L hL F _ hK J hJ G hg
  obtain ⟨H, hH, hfollow⟩ := hhome (fun n => (L.x n).1) J (T.disk (Φ.node z a))
    hL.2.2.2.1.1 hL.1 (size_pos hL) hJ G hg.1 hg.2.1 hl
  have hg' := P492.isLevelMap_transport hH hg
  obtain ⟨hs, ha⟩ := hnear Ω T _ L hL F _ hK H _ hg' hfollow
  refine ⟨H, hH, fun ε hε => ?_⟩
  have hall : ∀ᶠ n in atTop, ∀ b' ∈ {b' : List ℕ | b'.length ≤ e + 1 ∧ ∀ j ∈ b', (j:ℝ) < 1 / ε}, b' ≠ [] →
      Under Φ z a ε (x n) (c n) (f n) (H n) b' := by
    refine (finite_addresses (e + 1) (1 / ε)).eventually_all.2 fun b' hb' => ?_
    cases b' with
    | nil => exact Eventually.of_forall fun _ h => (h rfl).elim
    | cons i b =>
      refine (address_near hcap hR hL hg' hfollow ha i e b (by simpa using hb'.1) ?_ (hF i) ε hε).mono fun _ h _ => h
      filter_upwards [hkid i 1 one_pos] with n ⟨c', _, g, h2, _, F, _⟩
      exact ⟨_, h2, P492.frame_perimeter_pos F⟩
  filter_upwards [hs ε hε, hall] with n h1 h2
  exact ⟨spatialNear_sub (lift_kidCells a e) h1, fun i b hb hl => h2 (i :: b) ⟨by simpa using hb, hl⟩ (List.cons_ne_nil _ _)⟩

#print axioms glue_level
end CriticalFK.P911
