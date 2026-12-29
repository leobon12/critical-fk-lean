import CriticalFK.P491Follow

/-! Transfer of flags through the finitely many retained child charts. -/
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ENNReal NNReal Classical
namespace CriticalFK.P491
open S48

variable {Ω : Type} [MeasurableSpace Ω] {T : TreeSpace Ω} {ω : Ω} {L : LevelData}

lemma frame_pos {D : S08.Filling} (F : Frame D) : 0 < D.1 := by
  obtain ⟨i, -, -⟩ := F.exact.2.2.2.2
  simpa using Nat.zero_lt_of_lt i.isLt

lemma map_closed (hL : Level T ω L) {j : ℕ} (hj : (T.piece ω j).isSome) :
    MapsTo (T.map ω j) (closedBall 0 1) (closedBall 0 1) := by
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 hj
  have h := (hL.2.2.2.1.2.2.2.2.2.2.2.2.2.1 j c hc).2.1
  have he : closure (ball (0 : ℂ) 1) = closedBall 0 1 := closure_ball _ (by norm_num)
  simpa only [he] using h.closure_of_continuousOn (by rw [he]; exact ext_continuous _)

lemma uniform_chart (φ : S07.ClosureMap) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ u ∈ closedDisc, ∀ v ∈ closedDisc, dist u v < δ →
      dist (OnePoint.some (ext φ (plane u)) : ST3.Sphere)
        (OnePoint.some (ext φ (plane v))) < ε := by
  apply Metric.uniformContinuousOn_iff.1 _ ε hε
  apply ((isCompact_closedBall (0 : ℂ) 1).image OnePoint.continuous_coe).uniformContinuousOn_of_continuous
  apply OnePoint.continuous_coe.comp_continuousOn
  apply (ext_continuous φ).comp _ (fun _ => plane_mem)
  intro z hz
  exact (P192.planeValue_continuousAt (by
    obtain ⟨w, _, rfl⟩ := hz
    exact OnePoint.coe_ne_infty w)).continuousWithinAt

lemma samePoint_twice {m n : ℕ+} (t : ST1.Flag m) (t' : ST1.Flag n) (p : ST1.Triangle) :
    samePoint t t' (samePoint t t' p) = p := by
  unfold samePoint
  split_ifs
  · rfl
  · exact swapCorners_involutive p

lemma samePoint_surj {m n : ℕ+} (t : ST1.Flag m) (t' : ST1.Flag n) :
    Function.Surjective (samePoint t t') := fun p => ⟨samePoint t t' p, samePoint_twice t t' p⟩

lemma matched_flag_close (hcap : S48.CapSphere) (hL : Level T ω L)
    (F : ChildFrames L) (H : ∀ n, Frame (L.x n).1)
    (G : ∀ n, Cap (H n).cap → ℂ)
    (hG : IsLevelMap T ω L (fun n => (H n).cap) F G) (hH : FramesFollow H G)
    {j : ℕ} (hj : (T.piece ω j).isSome) :
    ∀ ε > 0, ∀ᶠ n in atTop, ∀ P (h : (L.pieces n)[L.step j n]? = some P) (hp : 0 < P.filling.1),
      ∀ t t', SameFlag (H n).cap P (F n _ P h hp).cap t t' → ∀ p,
        dist ((H n).place (spot (H n).cap t' (samePoint t t' p)))
          (OnePoint.some (T.map ω j (plane ((F n _ P h hp).place (spot (F n _ P h hp).cap t p))))) < ε := by
  intro ε hε
  obtain ⟨δ, hδ, hd⟩ := uniform_some (show 0 < ε / 2 by positivity)
  filter_upwards [hG.2.2.1 j hj δ hδ, hH (ε / 2) (by positivity)] with n hn hn' P hP hp t t' htt p
  obtain ⟨a, ha, ha'⟩ := htt
  have hs := ((hcap _ (size_pos hL n)).2 (H n).cap (H n).exact).2.1
    (P.dart a) (flag_cell _ ha' (samePoint t t' p))
  have hs' := cell_disc hcap (frame_pos (F n _ P hP hp)) (F n _ P hP hp) a
    ⟨_, flag_cell _ ha p, rfl⟩
  have he := hd _ ((hG.1 n).2 hs) _ (map_closed hL hj (plane_mem hs'))
    ((hn P hP hp).1 t t' ⟨a, ha, ha'⟩ p)
  exact lt_of_le_of_lt (dist_triangle _ (OnePoint.some (G n (spot (H n).cap t' (samePoint t t' p)))) _)
    (by linarith [hn' _ hs])

lemma matched_flag_near (hcap : S48.CapSphere) (hL : Level T ω L)
    (F : ChildFrames L) (𝒦 : ℕ → Set (Set ℂ)) (hK : KidsNear T ω L F 𝒦)
    (H : ∀ n, Frame (L.x n).1) (G : ∀ n, Cap (H n).cap → ℂ)
    (hG : IsLevelMap T ω L (fun n => (H n).cap) F G) (hH : FramesFollow H G)
    {j : ℕ} (hj : (T.piece ω j).isSome) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ P (h : (L.pieces n)[L.step j n]? = some P) (hp : 0 < P.filling.1),
      ∀ t t', SameFlag (H n).cap P (F n _ P h hp).cap t t' →
      (∀ p q, dist ((H n).place (spot (H n).cap t' p)) ((H n).place (spot (H n).cap t' q)) < ε) ∨
      InsideOne ε (liftFamily T ω 𝒦) (range (fun p => (H n).place (spot (H n).cap t' p)) ∩ closedDisc) := by
  obtain ⟨δ, hδ, hd⟩ := uniform_chart (T.shut ω j) (show 0 < ε / 3 by positivity)
  filter_upwards [hK.2 j hj δ hδ, matched_flag_close hcap hL F H G hG hH hj
    (ε / 3) (by positivity)] with n hn hn' P hP hp t t' htt
  obtain ⟨a, ha, ha'⟩ := htt
  have hdisc : ∀ p, (F n _ P hP hp).place (spot (F n _ P hP hp).cap t p) ∈ closedDisc :=
    fun p => cell_disc hcap (frame_pos (F n _ P hP hp)) (F n _ P hP hp) a
      ⟨_, flag_cell _ ha p, rfl⟩
  have he := hn' P hP hp t t' ⟨a, ha, ha'⟩
  rcases (hn P hP hp).2.1 t with hs | ⟨K, hKj, hKi⟩
  · left
    intro p q
    obtain ⟨p, rfl⟩ := samePoint_surj t t' p
    obtain ⟨q, rfl⟩ := samePoint_surj t t' q
    have hc := hd _ (hdisc p) _ (hdisc q) (hs p q (hdisc p) (hdisc q))
    have ht := dist_triangle4 ((H n).place (spot (H n).cap t' (samePoint t t' p)))
      (OnePoint.some (T.map ω j (plane ((F n _ P hP hp).place (spot (F n _ P hP hp).cap t p)))))
      (OnePoint.some (T.map ω j (plane ((F n _ P hP hp).place (spot (F n _ P hP hp).cap t q)))))
      ((H n).place (spot (H n).cap t' (samePoint t t' q)))
    have heq := he q
    rw [dist_comm] at heq
    dsimp only [TreeSpace.map, StepData.map, TreeSpace.step] at hc he heq ht ⊢
    linarith [he p]
  · right
    refine ⟨T.map ω j '' K, ⟨j, hj, K, hKj, rfl⟩, ?_⟩
    rintro z ⟨⟨p, rfl⟩, hz⟩
    obtain ⟨p, rfl⟩ := samePoint_surj t t' p
    obtain ⟨u, hu, hpu⟩ := hKi _ ⟨⟨p, rfl⟩, hdisc p⟩
    have hc := hd _ (hdisc p) _ ⟨u, hK.1 j K hKj hu, rfl⟩ hpu
    refine ⟨T.map ω j u, ⟨u, hu, rfl⟩, ?_⟩
    have ht := dist_triangle ((H n).place (spot (H n).cap t' (samePoint t t' p)))
      (OnePoint.some (T.map ω j (plane ((F n _ P hP hp).place (spot (F n _ P hP hp).cap t p)))))
      (OnePoint.some (T.map ω j u))
    change dist _ (OnePoint.some (T.map ω j u)) < ε / 3 at hc
    dsimp only [TreeSpace.map, StepData.map, TreeSpace.step] at hc he ht ⊢
    linarith [he p]

lemma flags_follow (hcap : S48.CapSphere) (hL : Level T ω L)
    (F : ChildFrames L) (𝒦 : ℕ → Set (Set ℂ)) (hK : KidsNear T ω L F 𝒦)
    (H : ∀ n, Frame (L.x n).1) (G : ∀ n, Cap (H n).cap → ℂ)
    (hG : IsLevelMap T ω L (fun n => (H n).cap) F G) (hH : FramesFollow H G) :
    ∀ ε > 0, ∀ᶠ n in atTop, FlagsNear ε (liftFamily T ω 𝒦) (H n) := by
  intro ε hε
  obtain ⟨δ, hδ, hd⟩ := uniform_some (show 0 < ε / 3 by positivity)
  obtain ⟨N, hN⟩ := hG.2.2.2.2.2.2 δ hδ
  have hfin : {j | j < N ∧ (T.piece ω j).isSome}.Finite :=
    (finite_Iio N).subset (fun _ h => h.1)
  have hall := hfin.eventually_all.2 (fun j hj =>
    matched_flag_near hcap hL F 𝒦 hK H G hG hH hj.2 hε)
  filter_upwards [hG.2.2.2.1 δ hδ, hN, hall, hH (ε / 3) (by positivity)] with n hn hnN hnall hnH
  have hsmall : ∀ t, (∀ p q, spot (H n).cap t p ∈ capSide (H n).cap →
      spot (H n).cap t q ∈ capSide (H n).cap →
      dist (G n (spot (H n).cap t p)) (G n (spot (H n).cap t q)) < δ) →
      ∀ p q, (H n).place (spot (H n).cap t p) ∈ closedDisc →
      (H n).place (spot (H n).cap t q) ∈ closedDisc →
      dist ((H n).place (spot (H n).cap t p)) ((H n).place (spot (H n).cap t q)) < ε := by
    intro t ht p q hp hq
    have hp' := (frame_side_iff hcap (size_pos hL n) (H n) _).2 hp
    have hq' := (frame_side_iff hcap (size_pos hL n) (H n) _).2 hq
    have hc := hd _ ((hG.1 n).2 hp') _ ((hG.1 n).2 hq') (ht p q hp' hq')
    have hd' := dist_triangle4 ((H n).place (spot (H n).cap t p))
      (OnePoint.some (G n (spot (H n).cap t p)))
      (OnePoint.some (G n (spot (H n).cap t q))) ((H n).place (spot (H n).cap t q))
    have heq := hnH _ hq'
    rw [dist_comm] at heq
    linarith [hnH _ hp']
  intro t'
  rcases hn t' with hs | ⟨j, hj, P, hP, hp, t, htt⟩
  · exact Or.inl (hsmall t' hs)
  · by_cases he : ∃ i < N, (T.piece ω i).isSome ∧ L.step i n = L.step j n
    · obtain ⟨i, hi, his, he⟩ := he
      have hh := hnall i ⟨hi, his⟩
      rw [he] at hh
      rcases hh P hP hp t t' htt with hs | hs
      · exact Or.inl (fun p q _ _ => hs p q)
      · exact Or.inr hs
    · left
      apply hsmall
      intro p q _ _
      obtain ⟨a, ha, ha'⟩ := htt
      apply hnN (L.step j n) P hP
      · intro i hi his heq
        exact he ⟨i, hi, his, heq⟩
      · exact flag_cell _ ha' p
      · exact flag_cell _ ha' q

end CriticalFK.P491
