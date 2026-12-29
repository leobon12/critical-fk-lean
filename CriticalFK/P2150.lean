import CriticalFK.P2150Chain
import CriticalFK.P2150Near
import CriticalFK.P2148
import CriticalFK.P1995Read

/-! P2150: **`P1548.Gap16`**: a tiling is asked for by a list of requests in normal form, and stays one when the marks which do not belong to π move a little. `listing`: names, cutoffs, bands and the order (passages and negative jumps, slices, terminals).
`tiles_of`: one input, deterministic up to the null set of seeds for which a moved mark is a birth. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2150
open I01 P1548
open K13 (Data Visit IsExploration jointInput)
open P598 (BornAt nodeAt kid)
open P1995 (mix)
open P2148 (Fine tt)

variable {v : I01.SurfaceInput} {Λ : List Part}

/-! ### The order -/

def ordered (Λ : List Part) : List Part := (Λ.filter fun P => cls P = 0) ++ ((Λ.filter fun P => cls P = 1) ++ Λ.filter fun P => cls P = 2)

theorem cls_cases (P : Part) : cls P = 0 ∨ cls P = 1 ∨ cls P = 2 := by cases P <;> simp [cls]

theorem ordered_perm (Λ : List Part) : (ordered Λ).Perm Λ := by
  unfold ordered
  induction Λ with
  | nil => exact .refl _
  | cons P Λ ih =>
    rcases cls_cases P with h | h | h <;> simp only [List.filter_cons, h, decide_true, ite_true, zero_ne_one, one_ne_zero, OfNat.zero_ne_ofNat, OfNat.ofNat_ne_zero, OfNat.one_ne_ofNat, OfNat.ofNat_ne_one, decide_false, ite_false, Bool.false_eq_true]
    · exact ih.cons P
    · exact List.perm_middle.trans (ih.cons P)
    · rw [← List.append_assoc]
      exact List.perm_middle.trans ((by rw [List.append_assoc]; exact ih : List.Perm _ _).cons P)

theorem ordered_sorted (Λ : List Part) : (ordered Λ).Pairwise fun P Q => cls P ≤ cls Q := by
  have one : ∀ n, (Λ.filter fun P => cls P = n).Pairwise fun P Q => cls P ≤ cls Q := fun n => by
    refine List.pairwise_of_forall_mem_list fun P hP Q hQ => ?_
    rw [of_decide_eq_true (List.mem_filter.1 hP).2, of_decide_eq_true (List.mem_filter.1 hQ).2]
  have key : ∀ {n P}, P ∈ (Λ.filter fun P => cls P = n) → cls P = n := fun {n P} hP => of_decide_eq_true (List.mem_filter.1 hP).2
  unfold ordered
  refine List.pairwise_append.2 ⟨one 0,List.pairwise_append.2 ⟨one 1,one 2,fun P hP Q hQ => ?_⟩,fun P hP Q hQ => ?_⟩
  · rw [key hP, key hQ]; decide
  · rw [key hP]; exact Nat.zero_le _

theorem index_pairwise {α : Type} {L : List α} (h : L.Nodup) : L.Pairwise fun P Q => L.idxOf P < L.idxOf Q :=
  List.pairwise_iff_getElem.2 fun i j hi hj hij => by rwa [h.idxOf_getElem i hi, h.idxOf_getElem j hj]

/-- **Names, cutoffs, bands.** -/
theorem listing (F : Base v) (H : Whole v Λ) : ∃ c, Good v Λ (ordered Λ) c ∧ ∀ k, (c.lo k : ℝ) < placeOf Λ k ∧ placeOf Λ k < c.hi k := by
  obtain ⟨N,κ,E,R,hN⟩ := naming F H
  have band : ∀ k, ∃ p : ℚ × ℚ, 0 ≤ p.1 ∧ p.1 < p.2 ∧ (p.1 : ℝ) < placeOf Λ k ∧ placeOf Λ k < p.2 := fun k => by
    obtain ⟨lo,h1,h2⟩ := exists_rat_btwn (place_pos H k)
    obtain ⟨hi,h3,-⟩ := exists_rat_btwn (lt_add_one (placeOf Λ k))
    exact ⟨(lo,hi),by exact_mod_cast h1.le,by exact_mod_cast h2.trans h3,h2,h3⟩
  choose p p1 p2 p3 using band
  have ix : ∀ a i, ∃ n : ℕ, CutAt Λ a i → ∃ P, (ordered Λ)[n]? = some P ∧ (P = .bridge a i ∨ ∃ e f, P = .slice a i e f) := fun a i => by
    by_cases h : CutAt Λ a i
    · obtain ⟨P,hP,h⟩ := h
      obtain ⟨n,hn⟩ := List.mem_iff_getElem?.1 ((ordered_perm Λ).mem_iff.2 hP)
      exact ⟨n,fun _ => ⟨P,hn,h⟩⟩
    · exact ⟨0,fun h' => absurd h' h⟩
  choose ix hix using ix
  exact ⟨⟨N,κ,E,R,ix,fun k => (p k).1,fun k => (p k).2⟩,⟨F,H,hN,ordered_perm Λ,ordered_sorted Λ,hix,fun k => ⟨p1 k,p2 k⟩⟩,p3⟩

/-! ### One input -/

theorem births_countable (F : Base v) : {x : ℝ | ∃ a i k τ, BornAt v a i k τ ∧ x = (τ : ℝ)}.Countable := by
  have e : {x : ℝ | ∃ a i k τ, BornAt v a i k τ ∧ x = (τ : ℝ)} = ⋃ a : S12.Address, ⋃ i : ℕ, {x : ℝ | ∃ k τ, BornAt v a i k τ ∧ x = (τ : ℝ)} := by ext x; simp
  rw [e]
  refine countable_iUnion fun a => countable_iUnion fun i => Set.Subsingleton.countable ?_
  rintro _ ⟨k,τ,h,rfl⟩ _ ⟨k',τ',h',rfl⟩
  rw [F.tree.once _ _ _ _ _ _ h h']

theorem mv_fix {g : ℕ → ℝ} {P : Part} (h : ∀ k x φ, P.Uses k x φ → g k = φ) : mv g P = P := by
  have stp : ∀ e : Stop, (∀ k τ, e = .mark k τ → g k = τ) → stopMv g e = e := fun e he => by
    cases e with
    | mark k τ => simp only [stopMv, he k τ rfl, Real.toNNReal_coe]
    | _ => rfl
  have ct : ∀ e : Cut, (∀ k τ, e = .mark k τ → g k = τ) → cutMv g e = e := fun e he => by
    cases e with
    | mark k τ => simp only [cutMv, he k τ rfl]
    | _ => rfl
  cases P with
  | sweep a e f => rw [mv, stp e fun k τ he => h k _ _ ⟨τ,.inl he,rfl,rfl⟩, stp f fun k τ he => h k _ _ ⟨τ,.inr he,rfl,rfl⟩]
  | rest a e => rw [mv, stp e fun k τ he => h k _ _ ⟨τ,he,rfl,rfl⟩]
  | bridge a i => rfl
  | slice a i e f => rw [mv, ct e fun k τ he => h k _ _ ⟨.inl he,rfl⟩, ct f fun k τ he => h k _ _ ⟨.inr he,rfl⟩]
  | central e f => rw [mv, ct e fun k τ he => h k _ _ ⟨.inl he,rfl⟩, ct f fun k τ he => h k _ _ ⟨.inr he,rfl⟩]

theorem stop_mark (H : Whole v Λ) {a : S12.Address} {k : ℕ} {τ : ℝ≥0} (h : StopIn Λ a (.mark k τ)) : (Stop.mark k τ).At v a τ := by
  rcases h with ⟨P,hP,⟨f,rfl⟩ | ⟨e,rfl⟩ | rfl⟩ | ⟨i,h,-⟩
  · obtain ⟨s,t,-,-,h1,h2,-⟩ := H.proper _ hP; exact h1.1 ▸ h1
  · obtain ⟨s,t,-,-,h1,h2,-⟩ := H.proper _ hP; exact h2.1 ▸ h2
  · obtain ⟨s,-,-,h1,-⟩ := H.proper _ hP; exact h1.1 ▸ h1
  · cases h

theorem tiles_of {r : Full} {V : S12.Address → Visit} (h : Fine (tt r) V) {π ρ : List Part} (h1 : Fits r π) (h2 : Tiling r π ρ) :
    ∃ (h : ℕ) (J l : List ℕ) (w₀ : Seeds) (V : Set Seeds), Line h J ∧ (∀ key, w₀ key ∈ Ioo (0 : ℝ) 1) ∧
      V ∈ 𝓝 w₀ ∧ ∀ᵐ w ∂seedsLaw, mix (tags π) w₀ w ∈ V → Tiles r h (mix (tags π) w₀ w,l) J π := by
  have F : Base r.1.1 := base_of h
  have H := whole_of h1 h2
  obtain ⟨c,G,hc⟩ := listing F H
  set Λ := π ++ ρ with hΛ
  set L := ordered Λ with hL
  set l := L.map c.rank
  have nd : L.Nodup := (ordered_perm Λ).nodup_iff.2 H.nodup
  have hq : mosaicRequests (Encodable.encode (L.map c.req)) = L.map c.req := by unfold mosaicRequests; rw [Encodable.encodek]; rfl
  have at' : ∀ {P}, P ∈ Λ → L[L.idxOf P]? = some P := fun {P} hP => by
    have := List.idxOf_lt_length_iff.2 ((ordered_perm Λ).mem_iff.2 hP)
    rw [List.getElem?_eq_getElem this, List.getElem_idxOf]
  have hb : ∀ k, (0 : ℝ) < c.hi k - c.lo k := fun k => sub_pos.2 (by exact_mod_cast (G.band k).2)
  -- places from seeds
  let g : Seeds → ℕ → ℝ := fun w k => (c.lo k : ℝ) + ((c.hi k : ℝ) - c.lo k) * w (4,[],k)
  let w₀ : Seeds := fun key => if key.1 = 4 ∧ key.2.1 = [] then (placeOf Λ key.2.2 - c.lo key.2.2) / ((c.hi key.2.2 : ℝ) - c.lo key.2.2) else 1 / 2
  have hw₀ : ∀ key, w₀ key ∈ Ioo (0 : ℝ) 1 := fun key => by
    simp only [w₀]
    split_ifs
    · exact ⟨div_pos (sub_pos.2 (hc _).1) (hb _),(div_lt_one (hb _)).2 (sub_lt_sub_right (hc _).2 _)⟩
    · norm_num
  have g₀ : g w₀ = placeOf Λ := funext fun k => by
    simp only [g, w₀, and_self, ite_true]
    rw [mul_div_cancel₀ _ (hb k).ne']; ring
  have cg : Continuous g := continuous_pi fun k => by fun_prop
  have near : ∀ᶠ w in 𝓝 w₀, ((∀ a k τ, StopIn Λ a (.mark k τ) → ∀ i k', ¬ BornAt r.1.1 a i k' (g w k).toNNReal) → Close r.1.1 Λ (g w)) ∧
      ∀ P ∈ ρ, ∀ b e f, ArcOf P b e f → ∃ y ∈ arc r b (cutMv (g w) e).pos (cutMv (g w) f).pos, ∀ Q ∈ π, (∃ d, Q.home = some d ∧ Behind b d) → y ∉ bulk r.1.1 Q := by
    have t : Tendsto g (𝓝 w₀) (𝓝 (placeOf Λ)) := g₀ ▸ cg.tendsto w₀
    exact t.eventually ((close_near F H).and (loose_near h h1 h2))
  refine ⟨Encodable.encode (L.map c.req),π.map fun P => L.idxOf P,l,w₀,_,?_,hw₀,near,?_⟩
  · -- the order of the block
    have p1 : (π.filter fun P => cls P = 1).Pairwise fun P Q => L.idxOf P < L.idxOf Q := by
      refine (index_pairwise nd).sublist ?_
      have s1 : (π.filter fun P => cls P = 1).Sublist (Λ.filter fun P => cls P = 1) := (List.sublist_append_left π ρ).filter _
      exact s1.trans ((List.sublist_append_left _ _).trans (List.sublist_append_right _ _))
    have p2 := List.pairwise_filter.1 p1
    have p3 : π.Nodup := (List.nodup_append.1 H.nodup).1
    unfold Line
    rw [List.pairwise_map]
    refine List.Pairwise.imp_of_mem ?_ (p2.and p3)
    rintro P Q hP hQ ⟨k1,k2⟩
    have hP := at' (List.mem_append_left ρ hP)
    have hQ := at' (List.mem_append_left ρ hQ)
    refine ⟨fun e => k2 (Option.some.inj (hP.symm.trans (e ▸ hQ))),fun q q' e1 e2 e3 e4 => ?_⟩
    rw [hq, G.at hP] at e1
    rw [hq, G.at hQ] at e2
    cases e1; cases e2
    refine k1 ?_ ?_
    · cases P <;> first | rfl | cases e3
    · cases Q <;> first | rfl | cases e4
  -- almost all seeds
  have a1 : ∀ᵐ w ∂seedsLaw, ∀ k, mosaicTime (w,l) (.mark (c.lo k) (c.hi k) k) ∉ {x : ℝ | ∃ a i k τ, BornAt r.1.1 a i k τ ∧ x = (τ : ℝ)} :=
    ae_all_iff.2 fun k => P2068.mark_ae (births_countable F) l (G.band k).2 k
  filter_upwards [a1,P872.interior_ae] with w w1 w2 hV
  obtain ⟨n1,n2⟩ := hV
  set u := mix (tags π) w₀ w with hu
  have hin : ∀ k, u (4,[],k) ∈ Ioo (0 : ℝ) 1 := fun k => by
    rw [hu]; unfold mix; split_ifs
    · exact hw₀ _
    · exact w2 _
  have puts : Puts c L (g u) (u,l) := ⟨rfl,fun k => rfl,fun k => by
    have := hin k
    have h3 := hb k
    exact ⟨by simp only [g]; nlinarith [mul_pos h3 this.1],by simp only [g]; nlinarith [mul_lt_mul_of_pos_left this.2 h3]⟩⟩
  have old : ∀ k ∈ tags π, g u k = placeOf Λ k := fun k hk => by
    rw [← g₀]
    simp only [g, hu, mix, hk, and_self, ite_true]
  have new : ∀ k ∉ tags π, g u k = g w k := fun k hk => by
    simp only [g, hu, mix, hk, and_false, ite_false]
  have C : Close r.1.1 Λ (g u) := n1 fun a k τ hs i k' hB => by
    by_cases hk : k ∈ tags π
    · obtain ⟨P,hP,h3⟩ := hs.uses k τ rfl
      rw [old k hk, place_eq H hP h3, Real.toNNReal_coe] at hB
      exact (stop_mark H hs).2.2 _ _ hB
    · refine w1 k ⟨a,i,k',_,hB,?_⟩
      rw [Real.coe_toNNReal _ (G.pos puts k).le, new k hk]; rfl
  have hπ : ∀ P ∈ π, mv (g u) P = P := fun P hP => mv_fix fun k x φ hk => (old k ⟨P,hP,x,φ,hk⟩).trans (place_eq H (List.mem_append_left ρ hP) hk)
  refine ⟨by rw [hq]; exact G.shape puts,by rw [hq]; exact G.bands puts,by rw [hq]; exact G.normal,?_,⟨ρ.map (mv (g u)),ρ.map fun P => L.idxOf P,tiling_move F h1 h2 C hπ n2,?_,?_⟩,by rw [hq]; exact G.names,by rw [hq]; exact G.free,by rw [hq]; exact G.late⟩
  · unfold ReadsAll
    rw [hq, List.forall₂_map_left_iff]
    exact List.forall₂_same.2 fun P hP => by
      have := G.asks puts (at' (List.mem_append_left ρ hP))
      rwa [hπ P hP] at this
  · rw [hq, ← List.map_append, List.length_map]
    refine ((ordered_perm Λ).symm.map _).trans (.of_eq ?_)
    refine List.ext_getElem (by simp [hL]) fun i hi hi' => ?_
    rw [List.getElem_map, List.getElem_range]
    exact nd.idxOf_getElem i (by simpa using hi')
  · unfold ReadsAll
    rw [hq, List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    exact List.forall₂_same.2 fun P hP => G.asks puts (at' (List.mem_append_right π hP))

/-- **The task.** All hypotheses are named statements (those of `P2148.Gap14_of`). -/
theorem Gap16_of (hT : CriticalFK.S02.T1_1) (hC : CriticalFK.S02.CLE4SphereLaw) (h9 : CriticalFK.S08.P5_9) (h6 : CriticalFK.S10.P6_1) (hs : CriticalFK.S43.U6_1a_signs)
    (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) (h53 : CriticalFK.S07.P5_3) (h53' : CriticalFK.S44.P5_3) (h57 : CriticalFK.S07.P5_7_repaired)
    (mixed : CriticalFK.S44.P5_3_mixed) (dense : CriticalFK.S44.Q13_dense) (clock : CriticalFK.S44.Q17_clock) : CriticalFK.P1548.Gap16 := by
  intro Ω _ _ y hy q hq
  refine ⟨{r | ∃ V, Fine (tt r) V},P2148.fine_joint ⟨h53,h53',h57,mixed,dense,clock⟩ hT hC h9 h6 hs h1 h3 hy hq,?_⟩
  rintro r ⟨V,hV⟩ π ρ h4 h5
  exact tiles_of hV h4 h5

end CriticalFK.P2150
#print axioms CriticalFK.P2150.Gap16_of
#check (CriticalFK.P2150.Gap16_of : CriticalFK.S02.T1_1 → CriticalFK.S02.CLE4SphereLaw → CriticalFK.S08.P5_9 → CriticalFK.S10.P6_1 → CriticalFK.S43.U6_1a_signs → CriticalFK.S48.TreeExists →
  CriticalFK.S48.FanTheorem → CriticalFK.S07.P5_3 → CriticalFK.S44.P5_3 → CriticalFK.S07.P5_7_repaired → CriticalFK.S44.P5_3_mixed → CriticalFK.S44.Q13_dense → CriticalFK.S44.Q17_clock → CriticalFK.P1548.Gap16)
