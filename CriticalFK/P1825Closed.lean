import CriticalFK.P1825Compare
import CriticalFK.P1295Pass

/-! P1825: `Fit` is an open condition and `Matched` a closed one; both are monotone in the precision. -/
noncomputable section
open Set Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1825
open I01 P559
open P1294 (Labels nodeLife nodePath nodeLabels)
open P1295 (nodePerim)
open P1786 (anyLabels)

theorem open_value {X : Type*} [TopologicalSpace X] {f : X → Unit ⊕ ℝ} (hf : Continuous f) {U : Set ℝ} (hU : IsOpen U) :
    IsOpen {x | ∃ y, f x = .inr y ∧ y ∈ U} := by
  have : {x | ∃ y, f x = .inr y ∧ y ∈ U} = f ⁻¹' (Sum.inr '' U) := by
    ext x; simp only [mem_ofPred_eq, mem_preimage, mem_image]
    exact ⟨fun ⟨y, h1, h2⟩ => ⟨y, h2, h1.symm⟩, fun ⟨y, h1, h2⟩ => ⟨y, h2.symm, h1⟩⟩
  rw [this]
  exact (isOpenMap_inr _ hU).preimage hf

theorem open_fit {X : Type*} [TopologicalSpace X] {l lam : X → Labels} (hl : Continuous l) (hm : Continuous lam) (ε : ℝ) (w : Plan) :
    IsOpen {x | Fit ε (l x) (lam x) w} := by
  have hl' : ∀ n, Continuous fun x => l x n := fun n => (continuous_apply n).comp hl
  have hm' : ∀ n, Continuous fun x => lam x n := fun n => (continuous_apply n).comp hm
  have e : {x | Fit ε (l x) (lam x) w} = ({x | (w.map (·.2.1)).Pairwise (· < ·) ∧ (w.map (·.2.2)).Pairwise (· < ·)} ∩
      ⋂ s ∈ w.toFinset, ({x | (0 : ℝ) ≤ s.1.1 ∧ (s.1.2 : ℝ) ≤ 1 ∧ (s.1.2 : ℝ) - s.1.1 < ε} ∩
        ({x | ∃ y, l x s.2.1 = .inr y ∧ y ∈ Ioo (s.1.1 : ℝ) s.1.2} ∩ {x | ∃ y, lam x s.2.2 = .inr y ∧ y ∈ Ioo (s.1.1 : ℝ) s.1.2}))) ∩
      ((⋂ s ∈ w.toFinset, ⋂ j ∈ Finset.range s.2.2, {x | ∃ y, lam x j = .inr y ∧ y ∈ Iio (s.1.1 : ℝ) ∪ Ioi (s.1.2 : ℝ)}) ∩
      ⋂ s ∈ w.toFinset, ⋂ n ∈ Finset.range s.2.1, ({_x | ¬ ∀ s' ∈ w, s'.2.1 ≠ n} ∪ {x | ∃ y, l x n = .inr y ∧ y ∈ Ioi (1 - ε)})) := by
    ext x
    simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_union, List.mem_toFinset, Finset.mem_range, mem_Ioo, mem_Iio, mem_Ioi]
    constructor
    · intro h
      exact ⟨⟨⟨h.raw, h.hit⟩, fun s hs => ⟨⟨(h.win s hs).1, (h.win s hs).2.1, (h.win s hs).2.2.1⟩, (h.win s hs).2.2.2.1, (h.win s hs).2.2.2.2⟩⟩,
        fun s hs j hj => h.first s hs j hj, fun s hs n hn => (em _).symm.imp_right (h.rest s hs n hn)⟩
    · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4, h5⟩
      exact ⟨h1, h2, fun s hs => ⟨(h3 s hs).1.1, (h3 s hs).1.2.1, (h3 s hs).1.2.2, (h3 s hs).2.1, (h3 s hs).2.2⟩, h4,
        fun s hs n hn hne => (h5 s hs n hn).resolve_left fun h => h hne⟩
  rw [e]
  refine .inter (.inter isOpen_const (isOpen_biInter_finset fun s _ => isOpen_const.inter ((open_value (hl' _) isOpen_Ioo).inter
    (open_value (hm' _) isOpen_Ioo)))) (.inter (isOpen_biInter_finset fun s _ => isOpen_biInter_finset fun j _ =>
      open_value (hm' _) (isOpen_Iio.union isOpen_Ioi)) (isOpen_biInter_finset fun s _ => isOpen_biInter_finset fun n _ =>
        isOpen_const.union (open_value (hl' _) isOpen_Ioi)))

theorem Soft.mono {δ δ' : ℝ} {w : Plan} {v v' : S12.PrimaryNode} (h : Soft δ w v v') (hδ : δ ≤ δ') : Soft δ' w v v' where
  signs := h.signs
  source := h.source
  area := h.area
  perim := h.perim
  route s hs := h.route s (lt_of_le_of_lt (by gcongr) hs)
  labels s hs := by
    obtain ⟨x, y, h1, h2, h3⟩ := h.labels s hs
    exact ⟨x, y, h1, h2, h3.trans hδ⟩

theorem Matched.mono {κ κ' δ δ' : ℝ} {w : Plan} {T Q : S12.PrimaryInput} {a a' : S12.Address} (h : Matched κ δ w T Q a a')
    (hκ : κ' ≤ κ) (hδ : δ ≤ δ') : Matched κ' δ' w T Q a a' := by
  obtain ⟨h1, r, h2, h3, h4⟩ := h
  refine ⟨h1, r, h2, h3, fun n hn hn' => ?_⟩
  obtain ⟨v, v', e1, e2, e3, e4, e5, e6⟩ := h4 n hn hn'
  exact ⟨v, v', e1, e2, fun h => (e3 h).mono hδ, e4, fun h => hκ.trans (e5 h), hκ.trans e6⟩

/-- A closed relation between two nodes which are present. -/
theorem closed_nodes {R : S12.PrimaryNode → S12.PrimaryNode → Prop} (h : IsClosed {x : S12.PrimaryNode × S12.PrimaryNode | R x.1 x.2}) :
    IsClosed {x : (Unit ⊕ S12.PrimaryNode) × (Unit ⊕ S12.PrimaryNode) | ∃ v v', x.1 = .inr v ∧ x.2 = .inr v' ∧ R v v'} := by
  have : {x : (Unit ⊕ S12.PrimaryNode) × (Unit ⊕ S12.PrimaryNode) | ∃ v v', x.1 = .inr v ∧ x.2 = .inr v' ∧ R v v'} =
      Prod.map Sum.inr Sum.inr '' {x : S12.PrimaryNode × S12.PrimaryNode | R x.1 x.2} := by
    ext ⟨x, y⟩
    constructor
    · rintro ⟨v, v', h1, h2, h3⟩
      exact ⟨(v, v'), h3, Prod.ext h1.symm h2.symm⟩
    · rintro ⟨⟨v, v'⟩, h3, h4⟩
      exact ⟨v, v', (congrArg Prod.fst h4).symm, (congrArg Prod.snd h4).symm, h3⟩
  rw [this]
  exact (IsClosedEmbedding.inr.prodMap IsClosedEmbedding.inr).isClosedMap _ h

theorem continuous_perim' : Continuous fun v : S12.PrimaryNode => nodePerim (.inr v) :=
  P1295.continuous_nodePerim.comp continuous_inr

theorem closed_label (δ : ℝ) : IsClosed {x : (Unit ⊕ ℝ) × (Unit ⊕ ℝ) | ∃ a b, x.1 = .inr a ∧ x.2 = .inr b ∧ |a - b| ≤ δ} := by
  have : {x : (Unit ⊕ ℝ) × (Unit ⊕ ℝ) | ∃ a b, x.1 = .inr a ∧ x.2 = .inr b ∧ |a - b| ≤ δ} =
      Prod.map Sum.inr Sum.inr '' {x : ℝ × ℝ | |x.1 - x.2| ≤ δ} := by
    ext ⟨x, y⟩
    simp only [mem_ofPred_eq, mem_image, Prod.exists, Prod.map_apply, Prod.mk.injEq]
    exact ⟨fun ⟨v, v', h1, h2, h3⟩ => ⟨v, v', h3, h1.symm, h2.symm⟩, fun ⟨v, v', h3, h1, h2⟩ => ⟨v, v', h1.symm, h2.symm, h3⟩⟩
  rw [this]
  exact (IsClosedEmbedding.inr.prodMap IsClosedEmbedding.inr).isClosedMap _ (isClosed_le (by fun_prop) continuous_const)

theorem closed_soft (δ : ℝ) (w : Plan) : IsClosed {x : S12.PrimaryNode × S12.PrimaryNode | Soft δ w x.1 x.2} := by
  have cp : Continuous fun x : S12.PrimaryNode × S12.PrimaryNode => (nodePath x.1, nodePath x.2, nodeLife x.2) := by
    unfold nodePath nodeLife; fun_prop
  have cl : Continuous fun x : S12.PrimaryNode × S12.PrimaryNode => nodeLife x.1 := by unfold nodeLife; fun_prop
  have clab : ∀ m n, Continuous fun x : S12.PrimaryNode × S12.PrimaryNode => (nodeLabels x.1 m, nodeLabels x.2 n) := by
    intro m n; unfold nodeLabels; fun_prop
  have e : {x : S12.PrimaryNode × S12.PrimaryNode | Soft δ w x.1 x.2} =
      (({x | (x.1.2.1, x.1.2.2.1) = (x.2.2.1, x.2.2.2.1)} ∩ ({x | x.1.2.2.2.1 = 0} ∩ {x | x.2.2.2.2.1 = 0})) ∩
        ({x | nodeArea (.inr x.1) = nodeArea (.inr x.2)} ∩ {x | nodePerim (.inr x.1) = nodePerim (.inr x.2)})) ∩
      ((⋂ s : ℝ≥0, ({x | nodeLife x.1 ≤ (s : ℝ≥0∞) + ENNReal.ofReal δ} ∪ (fun x => (nodePath x.1, nodePath x.2, nodeLife x.2)) ⁻¹'
          {q | P1291.Agreeing s q})) ∩
        ⋂ s ∈ w.toFinset, (fun x => (nodeLabels x.1 s.2.1, nodeLabels x.2 s.2.2)) ⁻¹'
          {x | ∃ a b, x.1 = .inr a ∧ x.2 = .inr b ∧ |a - b| ≤ δ}) := by
    ext x
    simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_union, List.mem_toFinset, mem_preimage]
    constructor
    · intro h
      exact ⟨⟨⟨h.signs, h.source⟩, h.area, h.perim⟩, fun s => (le_or_gt _ _).imp_right (h.route s), h.labels⟩
    · rintro ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5, h6⟩
      exact ⟨h1, h2, h3, h4, fun s hs => (h5 s).resolve_left (not_le.2 hs), h6⟩
  rw [e]
  refine .inter (.inter (.inter (isClosed_eq (by fun_prop) (by fun_prop)) (.inter (isClosed_eq (by fun_prop) continuous_const)
    (isClosed_eq (by fun_prop) continuous_const))) (.inter (isClosed_eq ?_ ?_) (isClosed_eq ?_ ?_))) (.inter
      (isClosed_iInter fun s => (isClosed_le cl continuous_const).union ((P1291.isClosed_agreeing s).preimage cp))
      (isClosed_biInter fun s _ => (closed_label δ).preimage (clab _ _)))
  · exact P1295.continuous_nodeArea.comp (continuous_inr.comp continuous_fst)
  · exact P1295.continuous_nodeArea.comp (continuous_inr.comp continuous_snd)
  · exact continuous_perim'.comp continuous_fst
  · exact continuous_perim'.comp continuous_snd

theorem closed_matched (κ δ : ℝ) (w : Plan) (a a' : S12.Address) :
    IsClosed {x : S12.PrimaryInput × S12.PrimaryInput | Matched κ δ w x.1 x.2 a a'} := by
  -- levels above the length of a give one and the same condition
  let N (r n : ℕ) : Set (S12.PrimaryInput × S12.PrimaryInput) := {x | ∃ v v', x.1 (a.take n) = .inr v ∧ x.2 (a'.take n) = .inr v' ∧
      (n < r → Soft δ w v v') ∧ (r ≤ n → v.2 = v'.2) ∧ (n = r → κ ≤ v'.2.2.2.1) ∧ κ ≤ nodePerim (.inr v')}
  have hN : ∀ r n, IsClosed (N r n) := by
    intro r n
    refine (closed_nodes (R := fun v v' => (n < r → Soft δ w v v') ∧ (r ≤ n → v.2 = v'.2) ∧ (n = r → κ ≤ v'.2.2.2.1) ∧
      κ ≤ nodePerim (.inr v')) ?_).preimage (f := fun x : S12.PrimaryInput × S12.PrimaryInput => (x.1 (a.take n), x.2 (a'.take n))) (by fun_prop)
    refine .inter ?_ (.inter ?_ (.inter ?_ (isClosed_le continuous_const (continuous_perim'.comp continuous_snd))))
    · by_cases h : n < r
      · simp only [h, true_imp_iff]; exact closed_soft δ w
      · simp only [h, false_imp_iff]; exact isClosed_univ
    · by_cases h : r ≤ n
      · simp only [h, true_imp_iff]; exact isClosed_eq (by fun_prop) (by fun_prop)
      · simp only [h, false_imp_iff]; exact isClosed_univ
    · by_cases h : n = r
      · simp only [h, true_imp_iff]; exact isClosed_le continuous_const (by fun_prop)
      · simp only [h, false_imp_iff]; exact isClosed_univ
  have e : {x : S12.PrimaryInput × S12.PrimaryInput | Matched κ δ w x.1 x.2 a a'} =
      {_x | a'.length = a.length} ∩ ⋃ r ∈ Finset.Icc 1 (a.length + 1), ({_x | a'.drop r = a.drop r} ∩ ⋂ n ∈ Finset.Icc 1 a.length, N r n) := by
    ext x
    simp only [mem_ofPred_eq, mem_inter_iff, mem_iUnion, mem_iInter, Finset.mem_Icc]
    refine and_congr_right fun hl => ⟨fun ⟨r, h1, h2, h3⟩ => ?_, fun ⟨r, h1, h2, h3⟩ => ⟨r, h1.1, h2, fun n hn hn' => h3 n ⟨hn, hn'⟩⟩⟩
    by_cases hr : r ≤ a.length + 1
    · exact ⟨r, ⟨h1, hr⟩, h2, fun n hn => h3 n hn.1 hn.2⟩
    · refine ⟨a.length + 1, ⟨by omega, le_rfl⟩, by rw [List.drop_of_length_le (by omega), List.drop_of_length_le (by omega)], fun n hn => ?_⟩
      obtain ⟨v, v', e1, e2, e3, e4, e5, e6⟩ := h3 n hn.1 hn.2
      exact ⟨v, v', e1, e2, fun _ => e3 (by omega), fun h => by omega, fun h => by omega, e6⟩
  rw [e]
  exact isClosed_const.inter (isClosed_biUnion_finset fun r _ => isClosed_const.inter (isClosed_biInter fun n _ => hN r n))

end CriticalFK.P1825
