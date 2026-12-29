import CriticalFK.P1494Arc

/-! P1494: the vertex list of a separator as a list of sites (dart, bit). The last site is changed so that the
half edge of EVERY site lies on the path; then the list can be carried by a partial isomorphism. -/
noncomputable section
open Set Function Topology
open scoped Classical
namespace CriticalFK.P1494
open ST1 S03 I01 P490 P1285 P1287 P1486

section Sites
variable {n : ℕ+} (M : Decorated n)

abbrev Site (n : ℕ+) := Dart n × Bool

def Adj (u v : Site n) : Prop :=
  if u.2 then v.2 = false ∧ V M u.1 = V M v.1 else if v.2 then u.1 = v.1 else V M (edgeFlip n u.1) = V M v.1

def tr (u v : Site n) : Set (FlagSphere M.1.val) := if u.2 = true ∨ v.2 = true then half M u.1 else edge M u.1

/-- The part of the primal edges which a list of sites draws. -/
def Tc : List (Site n) → Set (FlagSphere M.1.val)
  | [] => ∅
  | [_] => ∅
  | u :: v :: r => tr M u v ∪ Tc (v :: r)

theorem half_edge_sub (d : Dart n) : half M d ⊆ edge M d := subset_union_left
theorem half_tr (u v : Site n) : half M u.1 ⊆ tr M u v := by
  unfold tr; split_ifs; exacts [subset_rfl, half_edge_sub M _]

theorem Tc_snoc : ∀ (l : List (Site n)) (a b), Tc M (l ++ [a, b]) = Tc M (l ++ [a]) ∪ tr M a b
  | [], a, b => by simp [Tc]
  | [u], a, b => by simp [Tc]
  | u :: v :: l, a, b => by
    have := Tc_snoc (v :: l) a b
    simp only [List.cons_append, Tc] at this ⊢
    rw [this, union_assoc]

theorem Tc_cover : ∀ (l : List (Site n)) (a) (u), u ∈ l → half M u.1 ⊆ Tc M (l ++ [a])
  | [v], a, u, h => by
    obtain rfl := List.mem_singleton.1 h
    simp only [List.cons_append, List.nil_append, Tc, union_empty]; exact half_tr M u a
  | v :: w :: l, a, u, h => by
    simp only [List.cons_append, Tc]
    rcases List.mem_cons.1 h with rfl | h
    · exact (half_tr M u w).trans subset_union_left
    · exact (Tc_cover (w :: l) a u h).trans subset_union_right

theorem snoc_two {α : Type*} {l : List α} (h : 2 ≤ l.length) : ∃ l0 a b, l = l0 ++ [a, b] := by
  obtain ⟨l1, b, rfl⟩ := List.eq_nil_or_concat l |>.resolve_left (by rintro rfl; simp at h)
  rw [List.concat_eq_append, List.length_append] at h
  obtain ⟨l0, a, rfl⟩ := List.eq_nil_or_concat l1 |>.resolve_left (by rintro rfl; simp at h)
  exact ⟨l0, a, b, by simp⟩

theorem chain_snoc {l : List (Site n)} {a b : Site n} : (l ++ [a, b]).IsChain (Adj M) ↔ (l ++ [a]).IsChain (Adj M) ∧ Adj M a b := by
  rw [show l ++ [a, b] = (l ++ [a]) ++ [b] by simp, List.isChain_append]
  simp

theorem nodup_snoc {α : Type*} {l : List α} {a b : α} : (l ++ [a, b]).Nodup ↔ (l ++ [a]).Nodup ∧ b ∉ l ++ [a] := by
  rw [show l ++ [a, b] = (l ++ [a]) ++ [b] by simp, List.nodup_append]
  simp only [List.nodup_singleton, true_and, List.mem_singleton, forall_eq]
  exact and_congr_right fun _ => ⟨fun h hb => h b hb rfl, fun h x hx e => h (e ▸ hx)⟩

/-- **The last site can be changed** so that the half edges of all sites lie on the path. -/
theorem repair {l : List (Site n)} (h2 : 2 ≤ l.length) (hc : l.IsChain (Adj M)) (hn : l.Nodup) :
    ∃ l' : List (Site n), 2 ≤ l'.length ∧ l'.length ≤ l.length ∧ l'.IsChain (Adj M) ∧ l'.Nodup ∧ Tc M l' = Tc M l ∧
      ∀ u ∈ l', half M u.1 ⊆ Tc M l := by
  obtain ⟨l0, a, b, rfl⟩ := snoc_two h2
  obtain ⟨hc, hab⟩ := (chain_snoc M).1 hc
  obtain ⟨hn, hb⟩ := nodup_snoc.1 hn
  have ha : a ∉ l0 := fun h => (List.nodup_append.1 hn).2.2 a h a (by simp) rfl
  have cov : ∀ u ∈ l0 ++ [a], half M u.1 ⊆ Tc M (l0 ++ [a, b]) := by
    intro u hu
    have := Tc_cover M (l0 ++ [a]) b u hu
    simpa using this
  -- a new last site
  have new : ∀ c : Site n, c ∉ l0 ++ [a] → Adj M a c → Tc M (l0 ++ [a]) ∪ tr M a c = Tc M (l0 ++ [a, b]) →
      half M c.1 ⊆ Tc M (l0 ++ [a, b]) → ∃ l' : List (Site n), 2 ≤ l'.length ∧ l'.length ≤ (l0 ++ [a, b]).length ∧
        l'.IsChain (Adj M) ∧ l'.Nodup ∧ Tc M l' = Tc M (l0 ++ [a, b]) ∧ ∀ u ∈ l', half M u.1 ⊆ Tc M (l0 ++ [a, b]) := by
    intro c h1 h3 h4 h5
    refine ⟨l0 ++ [a, c], by simp, by simp, (chain_snoc M).2 ⟨hc, h3⟩, nodup_snoc.2 ⟨hn, h1⟩, (Tc_snoc M _ _ _).trans h4, ?_⟩
    intro u hu
    rw [show l0 ++ [a, c] = (l0 ++ [a]) ++ [c] by simp, List.mem_append, List.mem_singleton] at hu
    rcases hu with hu | rfl
    · exact cov u hu
    · exact h5
  -- no last site
  have drop : ∀ c ∈ l0, tr M a b ⊆ Tc M (l0 ++ [a]) → ∃ l' : List (Site n), 2 ≤ l'.length ∧ l'.length ≤ (l0 ++ [a, b]).length ∧
        l'.IsChain (Adj M) ∧ l'.Nodup ∧ Tc M l' = Tc M (l0 ++ [a, b]) ∧ ∀ u ∈ l', half M u.1 ⊆ Tc M (l0 ++ [a, b]) := by
    intro c h1 h3
    refine ⟨l0 ++ [a], ?_, by simp, hc, hn, ?_, cov⟩
    · have := List.length_pos_of_mem h1
      simp; omega
    · rw [Tc_snoc, union_eq_left.2 h3]
  have hT := Tc_snoc M l0 a b
  obtain ⟨d, ba⟩ := a
  cases ba with
  | true =>
    have e : ∀ c, tr M (d, true) c = half M d := fun c => by simp [tr]
    by_cases h1 : (d, false) ∈ l0 ++ [(d, true)]
    · have h1 : (d, false) ∈ l0 := by simpa using h1
      refine drop _ h1 ?_
      rw [e]; exact Tc_cover M l0 _ _ h1
    · exact new (d, false) h1 (by simp [Adj]) (by rw [hT, e, e]) (cov (d, true) (by simp))
  | false =>
    obtain ⟨e, bb⟩ := b
    cases bb with
    | true =>
      have : d = e := by simpa [Adj] using hab
      subst this
      exact new _ hb hab hT.symm (cov (d, false) (by simp))
    | false =>
      have e1 : tr M (d, false) (e, false) = edge M d := by simp [tr]
      have e2 : tr M (d, false) (edgeFlip n d, false) = edge M d := by simp [tr]
      have e3 : tr M (d, false) (d, true) = half M d := by simp [tr]
      have hf : half M (edgeFlip n d) ⊆ Tc M (l0 ++ [(d, false), (e, false)]) := by
        rw [hT, e1]; exact (subset_union_right : _ ⊆ edge M d).trans subset_union_right
      by_cases h1 : (edgeFlip n d, false) ∈ l0 ++ [(d, false)]
      · have h1 : (edgeFlip n d, false) ∈ l0 := by simpa [P1486.flip_ne] using h1
        have c1 := Tc_cover M l0 (d, false) _ h1
        by_cases h3 : (d, true) ∈ l0 ++ [(d, false)]
        · have h3 : (d, true) ∈ l0 := by simpa using h3
          refine drop _ h1 ?_
          rw [e1]; exact union_subset (Tc_cover M l0 _ _ h3) c1
        · refine new (d, true) h3 (by simp [Adj]) ?_ (cov (d, false) (by simp))
          rw [hT, e1, e3]
          refine Subset.antisymm (union_subset_union_right _ (half_edge_sub M d)) ?_
          refine union_subset subset_union_left (union_subset subset_union_right ?_)
          exact c1.trans subset_union_left
      · exact new _ h1 (by simp [Adj]) (by rw [hT, e1, e2]) hf

/-- In a circuit nothing has to be changed. -/
theorem circuit_cover {l : List (Site n)} (h2 : 2 ≤ l.length) (hh : l.head? = l.getLast?) :
    ∀ u ∈ l, half M u.1 ⊆ Tc M l := by
  obtain ⟨l0, a, b, rfl⟩ := snoc_two h2
  have cov : ∀ u ∈ l0 ++ [a], half M u.1 ⊆ Tc M (l0 ++ [a, b]) := by
    intro u hu
    have := Tc_cover M (l0 ++ [a]) b u hu
    simpa using this
  intro u hu
  rw [show l0 ++ [a, b] = (l0 ++ [a]) ++ [b] by simp, List.mem_append, List.mem_singleton] at hu
  rcases hu with hu | rfl
  · exact cov u hu
  · refine cov u ?_
    cases l0 with
    | nil => simpa using hh.symm
    | cons c l0 =>
      have : (c :: l0 ++ [a, u]).getLast? = some u := by
        rw [show c :: l0 ++ [a, u] = (c :: l0 ++ [a]) ++ [u] by simp]; exact List.getLast?_concat
      rw [this] at hh
      have : c = u := by simpa using hh
      simp [this]

theorem Tc_half : ∀ (l : List (Site n)) {z}, z ∈ Tc M l → ∃ d, half M d ⊆ Tc M l ∧ z ∈ half M d
  | u :: v :: r, z, h => by
    rcases h with h | h
    · by_cases hb : u.2 = true ∨ v.2 = true
      · have e : tr M u v = half M u.1 := by unfold tr; rw [ite_eq_left hb]
        rw [e] at h
        exact ⟨u.1, by rw [Tc, e]; exact subset_union_left, h⟩
      · have e : tr M u v = edge M u.1 := by unfold tr; rw [ite_eq_right hb]
        rw [e] at h
        rcases h with h | h
        · exact ⟨u.1, by rw [Tc, e]; exact (half_edge_sub M _).trans subset_union_left, h⟩
        · exact ⟨_, by rw [Tc, e]; exact (subset_union_right : _ ⊆ edge M u.1).trans subset_union_left, h⟩
    · obtain ⟨d, h1, h3⟩ := Tc_half (v :: r) h
      exact ⟨d, h1.trans subset_union_right, h3⟩

theorem Tc_ne {l : List (Site n)} (h2 : 2 ≤ l.length) : ∃ d, half M d ⊆ Tc M l := by
  match l, h2 with
  | u :: v :: r, _ => exact ⟨u.1, (half_tr M u v).trans subset_union_left⟩

/-- The point of a site. -/
def spt (u : Site n) : FlagSphere M.1.val := pt M (u.1, false) (triangleCorner (if u.2 then 1 else 0))

theorem V_half (d : Dart n) : V M d ∈ half M d := corner_side M _ (by decide)
theorem mid_half (d : Dart n) : mid M d ∈ half M d := corner_side M _ (by decide)

theorem edge_conn (d : Dart n) : IsPreconnected (edge M d) :=
  (segment_conn M (d, false) 2).union (mid M d) (mid_half M d) (mid_flip M d ▸ mid_half M _) (segment_conn M _ 2)

theorem Tc_conn : ∀ (l : List (Site n)) (u), (u :: l).IsChain (Adj M) → IsPreconnected (insert (spt M u) (Tc M (u :: l)))
  | [], u, _ => by simpa [Tc] using isPreconnected_singleton
  | v :: r, u, h => by
    obtain ⟨h1, h2⟩ := List.isChain_cons_cons.1 h
    have ih := Tc_conn r v h2
    have hu : spt M u ∈ tr M u v := by
      refine half_tr M u v ?_
      unfold spt; split_ifs
      · exact mid_half M _
      · exact V_half M _
    have hv : spt M v ∈ tr M u v := by
      obtain ⟨d, b⟩ := u; obtain ⟨e, c⟩ := v
      cases b <;> cases c <;> simp [Adj] at h1 <;> simp [spt, tr]
      · exact .inr ((h1 ▸ V_half M (edgeFlip n d) : V M e ∈ half M (edgeFlip n d)))
      · exact h1 ▸ mid_half M _
      · exact (h1 ▸ V_half M d : V M e ∈ half M d)
    have ht : IsPreconnected (tr M u v) := by
      unfold tr; split_ifs
      · exact segment_conn M _ 2
      · exact edge_conn M _
    have := ht.union _ hv (mem_insert _ _) ih
    convert this using 1
    rw [Tc]
    ext z; simp only [mem_insert_iff, mem_union]
    constructor
    · rintro (rfl | h | h)
      · exact .inl hu
      · exact .inl h
      · exact .inr (.inr h)
    · rintro (h | rfl | h)
      · exact .inr (.inl h)
      · exact .inr (.inl hv)
      · exact .inr (.inr h)

theorem Tc_pre {l : List (Site n)} (h2 : 2 ≤ l.length) (hc : l.IsChain (Adj M)) : IsPreconnected (Tc M l) := by
  match l, h2 with
  | u :: v :: r, _ =>
    have := Tc_conn M (v :: r) u hc
    rwa [insert_eq_of_mem] at this
    refine .inl (half_tr M u v ?_)
    unfold spt; split_ifs
    · exact mid_half M _
    · exact V_half M _

theorem Tc_closed : ∀ l : List (Site n), IsClosed (Tc M l)
  | [] => isClosed_empty
  | [_] => isClosed_empty
  | u :: v :: r => by
    refine IsClosed.union ?_ (Tc_closed (v :: r))
    unfold tr; split_ifs
    · exact segment_closed M _ 2
    · exact (segment_closed M _ 2).union (segment_closed M _ 2)

end Sites

section Carry
variable {n m : ℕ+} {M : Decorated n} {M' : Decorated m} {φ : FlagSphere M.1.val → FlagSphere M'.1.val} {σ : Dart n → Dart m}
  {R : Set (FlagSphere M.1.val)}

/-- Transport of half edges on `R`. -/
structure Carry (M : Decorated n) (M' : Decorated m) (φ : FlagSphere M.1.val → FlagSphere M'.1.val) (σ : Dart n → Dart m)
    (R : Set (FlagSphere M.1.val)) : Prop where
  pts : ∀ d, half M d ⊆ R → ∀ p, barycentric p 2 = 0 → φ (pt M (d, false) p) = pt M' (σ d, false) p
  flip : ∀ d, half M d ⊆ R → half M (edgeFlip n d) ⊆ R → σ (edgeFlip n d) = edgeFlip m (σ d)
  inj : ∀ d e, half M d ⊆ R → half M e ⊆ R → σ d = σ e → d = e

theorem Carry.half (h : Carry M M' φ σ R) {d} (hd : half M d ⊆ R) : φ '' half M d = half M' (σ d) := by
  change φ '' (pt M (d, false) '' _) = pt M' (σ d, false) '' _
  rw [image_image]; exact image_congr fun p hp => h.pts d hd p hp

theorem Carry.vert (h : Carry M M' φ σ R) {d} (hd : P1486.half M d ⊆ R) : φ (V M d) = V M' (σ d) :=
  h.pts d hd _ (by rw [bary_c, ite_eq_right (by decide)])

abbrev sm (σ : Dart n → Dart m) (u : Site n) : Site m := (σ u.1, u.2)

theorem Carry.list (h : Carry M M' φ σ R) : ∀ l : List (Site n), l.IsChain (Adj M) → (∀ u ∈ l, P1486.half M u.1 ⊆ R) → Tc M l ⊆ R →
    (l.map (sm σ)).IsChain (Adj M') ∧ Tc M' (l.map (sm σ)) = φ '' Tc M l
  | [], _, _, _ => by simp [Tc]
  | [_], _, _, _ => by simp [Tc]
  | u :: v :: r, hc, hu, hT => by
    obtain ⟨h1, h2⟩ := List.isChain_cons_cons.1 hc
    obtain ⟨i1, i2⟩ := h.list (v :: r) h2 (fun w hw => hu w (by simp [hw])) (subset_union_right.trans hT)
    have ha := hu u (by simp)
    have hb := hu v (by simp)
    have ht : tr M u v ⊆ R := subset_union_left.trans hT
    obtain ⟨d, b⟩ := u; obtain ⟨e, c⟩ := v
    have hf : b = false → c = false → P1486.half M (edgeFlip n d) ⊆ R := by
      rintro rfl rfl; exact (show _ ⊆ tr M (d, false) (e, false) by simp [tr]; exact subset_union_right).trans ht
    have h3 : Adj M' (σ d, b) (σ e, c) ∧ tr M' (σ d, b) (σ e, c) = φ '' tr M (d, b) (e, c) := by
      cases b <;> cases c <;> simp [Adj] at h1 <;> simp only [Adj, tr, Bool.false_eq_true, ite_false, ite_true, or_self, or_true, true_or]
      · have hf := hf rfl rfl
        refine ⟨?_, ?_⟩
        · rw [← h.flip d ha hf, ← h.vert hf, ← h.vert hb, h1]
        · change _ = φ '' (P1486.half M d ∪ P1486.half M (edgeFlip n d))
          rw [image_union, h.half ha, h.half hf, h.flip d ha hf]; rfl
      · exact ⟨congrArg σ h1, (h.half ha).symm⟩
      · exact ⟨⟨trivial, by rw [← h.vert ha, ← h.vert hb, h1]⟩, (h.half ha).symm⟩
    simp only [List.map_cons] at i1 i2 ⊢
    refine ⟨List.isChain_cons_cons.2 ⟨h3.1, i1⟩, ?_⟩
    rw [Tc, Tc, i2, image_union]
    exact congrArg (· ∪ _) h3.2

end Carry

section Codes
variable {n : ℕ} (s : ST1.Sample (ST4.size n))

abbrev cdS (u : Site (ST4.size n)) : ℕ := cd u.1 u.2
def ofCode (n j : ℕ) : Site (ST4.size n) := (siteDart n j, siteMidpoint j)

theorem ofCode_cd (u : Site (ST4.size n)) : ofCode n (cdS u) = u := Prod.ext (cd_spec u.1 u.2).1 (cd_spec u.1 u.2).2
theorem cdS_inj : Injective (cdS (n := n)) := fun u v h => by rw [← ofCode_cd u, ← ofCode_cd v, h]

theorem ofCode_inj {i j : ℕ} (hi : i < 4*(n+1)) (hj : j < 4*(n+1)) (h : ofCode n i = ofCode n j) : i = j := by
  let g : Site (ST4.size n) → Fin (4*(n+1)) := fun u => ⟨cdS u, cd_lt _ _⟩
  have hg : Injective g := fun u v h => cdS_inj (congrArg Fin.val h)
  have hs : Surjective g := by
    refine ((Fintype.bijective_iff_injective_and_card g).2 ⟨hg, ?_⟩).2
    rw [Fintype.card_fin, show Fintype.card (Site (ST4.size n)) = Fintype.card ((Fin (n+1) × Bool) × Bool) from
      Fintype.card_congr (Equiv.refl _)]
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]; omega
  obtain ⟨u, hu⟩ := hs ⟨i, hi⟩
  obtain ⟨v, hv⟩ := hs ⟨j, hj⟩
  have hu : cdS u = i := congrArg Fin.val hu
  have hv : cdS v = j := congrArg Fin.val hv
  rw [← hu, ← hv, ofCode_cd, ofCode_cd] at h
  rw [← hu, ← hv, h]

theorem adj_iff (i j : ℕ) : siteAdjacent s i j ↔ i < 4*(n+1) ∧ j < 4*(n+1) ∧ Adj (mp1 s) (ofCode n i) (ofCode n j) := by
  unfold siteAdjacent Adj ofCode
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  cases hi : siteMidpoint i <;> cases hj : siteMidpoint j <;> simp [V_iff, siteOrigin, -SimpleGraph.ConnectedComponent.eq]

theorem trace_code (i j : ℕ) : siteEdgeTrace s i j = pl s '' tr (mp1 s) (ofCode n i) (ofCode n j) := by
  unfold siteEdgeTrace tr ofCode
  cases hi : siteMidpoint i <;> cases hj : siteMidpoint j <;> simp [half_range]
  exact (congrArg₂ (· ∪ ·) (half_range _) (half_range _)).trans (image_union _ _ _).symm

theorem real_code : ∀ l : List ℕ, candidateRealTrace s l = pl s '' Tc (mp1 s) (l.map (ofCode n))
  | [] => by unfold candidateRealTrace; ext z; simp [Tc]
  | [u] => by rw [real_one]; simp [Tc]
  | u :: v :: r => by
    rw [real_cons, real_code (v :: r), trace_code, ← image_union]; rfl

theorem chain_code {l : List ℕ} (h2 : 2 ≤ l.length) (hc : l.IsChain (siteAdjacent s)) :
    (∀ i ∈ l, i < 4*(n+1)) ∧ (l.map (ofCode n)).IsChain (Adj (mp1 s)) := by
  constructor
  · intro i hi
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hi
    rw [List.isChain_iff_getElem] at hc
    by_cases h : k + 1 < l.length
    · exact (hc k h).1
    · have h1 := (hc (k-1) (by omega)).2.1
      simpa [show k - 1 + 1 = k by omega] using h1
  · rw [List.isChain_map]
    exact hc.imp fun a b h => ((adj_iff s a b).1 h).2.2

theorem chain_cd {l : List (Site (ST4.size n))} (hc : l.IsChain (Adj (mp1 s))) : (l.map cdS).IsChain (siteAdjacent s) := by
  rw [List.isChain_map]
  exact hc.imp fun a b h => (adj_iff s _ _).2 ⟨cd_lt _ _, cd_lt _ _, by rwa [ofCode_cd, ofCode_cd]⟩

theorem real_cd (l : List (Site (ST4.size n))) : candidateRealTrace s (l.map cdS) = pl s '' Tc (mp1 s) l := by
  rw [real_code, List.map_map, show ofCode n ∘ cdS = id from funext ofCode_cd, List.map_id]

end Codes
end CriticalFK.P1494
