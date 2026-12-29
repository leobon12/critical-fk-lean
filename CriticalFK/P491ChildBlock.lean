import CriticalFK.P491Blocks
import CriticalFK.P491LimitTail
import CriticalFK.P491SmallLoops

/-! A fixed child supplies a partial matching in the parent's chart and perimeter units. -/
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped Classical
namespace CriticalFK.P491
open S48 ST3

variable {Ω : Type} [MeasurableSpace Ω] {T : TreeSpace Ω} {ω : Ω} {L : LevelData}

def childTargets (hL : Level T ω L) (j : PresentJump T ω) : Set (Occurrence (T.disk ω).2) :=
  range fun i => limitLoops hL (.inr ⟨j,i⟩)

def childSources (hL : Level T ω L) {n : ℕ} {k : ℕ} {P : Piece (L.x n).1}
    (h : (L.pieces n)[k]? = some P) (F : Frame P.filling) (H : Frame (L.x n).1) :
    Set (S09.SourceLoop (capSample H.cap)) :=
  childLoop P (explores_embedding (hL.2.1 n) (List.mem_of_getElem? h)) F H ''
    {i | i ≠ capLoop F.cap}

lemma child_target_injective (hL : Level T ω L) (j : PresentJump T ω) :
    Function.Injective (fun i => limitLoops hL (.inr ⟨j,i⟩)) := by
  intro a b he
  exact eq_of_heq (Sigma.mk.inj (Sum.inr.inj ((limitLoops hL).injective he))).2

lemma chart_family_lift {𝒦 : ℕ → Set (Set ℂ)} (j : PresentJump T ω) :
    (fun K => ext (T.shut ω j) '' K) '' 𝒦 j ⊆ liftFamily T ω 𝒦 := by
  rintro _ ⟨K,hK,rfl⟩
  exact ⟨j,j.property,K,hK,rfl⟩

lemma child_block (hcap : CapSphere) (hL : Level T ω L)
    (F : ChildFrames L) (𝒦 : ℕ → Set (Set ℂ)) (hK : KidsNear T ω L F 𝒦)
    (H : ∀ n, Frame (L.x n).1) (G : ∀ n, Cap (H n).cap → ℂ)
    (hG : IsLevelMap T ω L (fun n => (H n).cap) F G) (hH : FramesFollow H G)
    (j : PresentJump T ω) {τ δ ε : ℝ} (hτ : 0 < τ) (hδ : 0 < δ) (hε : 0 < ε)
    (hbound : τ + 2*δ ≤ ε) :
    ∀ᶠ n in atTop, ∀ P (h : (L.pieces n)[L.step j n]? = some P) (hp : 0 < P.filling.1),
      Nonempty (LoopBlock (H n) (T.disk ω) (liftFamily T ω 𝒦)
        (childSources hL h (F n _ P h hp) (H n)) (childTargets hL j) τ δ ε) := by
  obtain ⟨d,hj⟩ := Option.isSome_iff_exists.mp j.property
  obtain ⟨C,hC,hCb⟩ := child_cut_bound hL j hτ
  obtain ⟨κ₀,hκ₀,hsmall⟩ := chart_loopSmall (T.shut ω j) hτ
  obtain ⟨κ₁,hκ₁,hchart⟩ := chart_occurrence_uniform (T.shut ω j)
    (level_map_injective hL j.property) (show 0 < δ/2 by positivity)
  obtain ⟨κ₂,hκ₂,hprod⟩ := perimeter_product_error (piece_perimeter_pos hL.2.2.2.1 hj) hC hε
  let κ := min κ₀ (min κ₁ κ₂)
  have hκ : 0 < κ := lt_min hκ₀ (lt_min hκ₁ hκ₂)
  have hκ0 : κ ≤ κ₀ := min_le_left _ _
  have hκ1 : κ ≤ κ₁ := (min_le_right _ _).trans (min_le_left _ _)
  have hκ2 : κ ≤ κ₂ := (min_le_right _ _).trans (min_le_right _ _)
  filter_upwards [hK.2 j j.property κ hκ,level_piece_ratio hL hj hκ₂,
    child_loops_follow hcap hL F H G hG hH j.property (show 0 < δ/2 by positivity)]
    with n hn hratio hfollow P h hp
  obtain ⟨P',hP',_,hratio⟩ := hratio
  have heP : P' = P := Option.some.inj (hP'.symm.trans h)
  subst P'
  let F' := F n _ P h hp
  let hP := explores_embedding (hL.2.1 n) (List.mem_of_getElem? h)
  let f := childLoop P hP F' (H n)
  let g := fun i => limitLoops hL (.inr ⟨j,i⟩)
  let M := LoopMatching.of_near (hn P h hp).2.2
  have hreg := hL.2.2.2.2.1 j.val
  have hne (i : M.source) : i.val ≠ capLoop F'.cap := fun he => M.nonseam (he ▸ i.property)
  have hc (i : M.source) :
      dLoop (loopOf ((H n).tour (f i.val))) (occurrenceLoop (g (M.matching i).val)) < δ := by
    have hh := hchart (F'.tour i.val) (frame_trace_disc hcap F' (hne i))
      (occurrenceLoop (M.matching i).val) (occurrenceLoop (g (M.matching i).val))
      (hreg.2.2.2.2.1.1 _) (hL.2.2.2.1.1.2.2.2.2.1.1 _) (hreg.2.2.2.2.2 _)
      (limitLoops_child hL j _ hj).1 ((M.near i).1.trans_le hκ1)
    have hh' := hfollow P h hp i.val (hne i)
    exact (dist_triangle _ (loopOf (chartTour (T.shut ω j) (F'.tour i.val)
      (frame_trace_disc hcap F' (hne i)))) _).trans_lt
        (by change dLoop _ _ + dLoop _ _ < δ; linarith)
  have hper (i : M.source) (hl : τ ≤ (occurrenceLoop (g (M.matching i).val)).diameter) :
      |(S03.bluePerimeter (ST1.representative (H n).cap.sample.1) (f i.val) : ℝ) / L.size n -
        cutLength (T.disk ω).1.1 (occurrenceLoop (g (M.matching i).val))| < ε ∧
      |(S03.redPerimeter (ST1.representative (H n).cap.sample.1) (f i.val) : ℝ) / L.size n -
        cutLength (T.disk ω).1.1 (occurrenceLoop (g (M.matching i).val))| < ε := by
    rw [(limitLoops_child hL j _ hj).2]
    have hb := hprod _ _ _ (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hratio
      ((M.near i).2.1.trans_le hκ2) (hCb _ hl)
    have hr := hprod _ _ _ (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hratio
      ((M.near i).2.2.trans_le hκ2) (hCb _ hl)
    rw [← perimeter_rescale hp] at hb hr
    rcases childLoop_perimeters P hP F' (H n) i.val (hne i) with ⟨eb,er⟩ | ⟨eb,er⟩
    · dsimp only [f]
      rw [← eb,← er]; exact ⟨hb,hr⟩
    · dsimp only [f]
      rw [← er,← eb]; exact ⟨hr,hb⟩
  have hchartsmall (η : ParametrizedLoop) (hη : range η ⊆ closedDisc)
      (hs : LoopSmall κ (𝒦 j) (loopOf η)) :
      LoopSmall τ (liftFamily T ω 𝒦) (loopOf (chartTour (T.shut ω j) η hη)) := by
    have hs' : LoopSmall κ₀ (𝒦 j) (loopOf η) :=
      hs.imp (fun h => h.trans_le hκ0) (LoopMatching.inside_mono hκ0)
    exact (hsmall (𝒦 j) (hK.1 j) η hη hs').imp id (inside_family_mono (chart_family_lift j))
  let rel := fun a b => ∃ i : M.source, f i.val = a ∧ g (M.matching i).val = b ∧
    τ ≤ (occurrenceLoop b).diameter
  refine ⟨⟨rel,?_,?_,?_,?_,?_,?_,?_⟩⟩
  · rintro a b c ⟨i,hia,hic,_⟩ ⟨i',hba,hbc,_⟩
    have he := M.matching.injective (Subtype.ext (child_target_injective hL j (hic.trans hbc.symm)))
    exact hia.symm.trans ((congrArg (fun k : M.source => f k.val) he).trans hba)
  · rintro a b ⟨i,_,rfl,_⟩
    exact ⟨(M.matching i).val,rfl⟩
  · rintro a b ⟨i,rfl,_,_⟩
    exact childLoop_ne_seam P hP F' (H n) (hne i)
  · rintro a b ⟨i,_,_,hi⟩
    exact hi
  · rintro a b ⟨i,rfl,rfl,hi⟩
    exact ⟨hc i,hper i hi⟩
  · rintro a ⟨q,hq,rfl⟩ ha
    have hs : LoopSmall ε (liftFamily T ω 𝒦) (loopOf ((H n).tour (f q))) := by
      by_cases hm : q ∈ M.source
      · have ht : (occurrenceLoop (g (M.matching ⟨q,hm⟩).val)).diameter < τ := by
          by_contra ht
          exact ha ⟨g (M.matching ⟨q,hm⟩).val,⟨q,hm⟩,rfl,rfl,le_of_not_gt ht⟩
        exact loopSmall_near hδ.le hbound (hc ⟨q,hm⟩) (.inl ht)
      · have hh := hchartsmall (F'.tour q) (frame_trace_disc hcap F' hq)
          (by simpa only [LoopSmall,trace_loopOf] using M.source_small q hm hq)
        exact loopSmall_near hδ.le hbound ((hfollow P h hp q hq).trans (half_lt_self hδ)) hh
    simpa only [LoopSmall,trace_loopOf] using hs
  · rintro b ⟨q,rfl⟩ hb
    have hs : LoopSmall ε (liftFamily T ω 𝒦) (occurrenceLoop (g q)) := by
      by_cases hm : q ∈ M.target
      · left
        have ht : (occurrenceLoop (g q)).diameter < τ := by
          by_contra ht
          let i := M.matching.symm ⟨q,hm⟩
          have he : (M.matching i).val = q := congrArg Subtype.val (M.matching.apply_symm_apply ⟨q,hm⟩)
          exact hb ⟨f i.val,i,rfl,congrArg g he,le_of_not_gt ht⟩
        exact ht.trans_le (by linarith)
      · obtain ⟨η,hη,_,he,he'⟩ := limitLoops_child_tour hL j q
        have hh := hchartsmall η hη (he ▸ M.target_small q hm)
        rw [he'] at hh
        exact hh.imp (fun h => h.trans_le (by linarith)) (LoopMatching.inside_mono (by linarith))
    exact hs

end CriticalFK.P491
