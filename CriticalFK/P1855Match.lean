import CriticalFK.P1855Nest
import CriticalFK.P1761Explored

/-! P1855, deterministic part 3: **what lies inside a disk is read from the callers inside** (`inside_same`), **what lies outside from the others**
(`outside_same`). No probability. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1855
open I01 K13 P1832

/-- What one needs of a single surface with its exploration: it realizes it, cells are nested, places are codes of closed sets, and positive
disks have a rim and a source which is not the touching point. -/
structure Typical (r : Tour) : Prop where
  shows : Realizes r.1 r.2
  nest : ∀ V, IsTour r.2 V → (∀ a, K13.core r.1 a = closure (cell r (V a))) → Nest r V
  coded : ∀ a i, r.1.2.2 a i = decide (placed r.1 a ∩ K13.ballUnion i).Nonempty
  pos : ∀ a p, a ≠ [] → a ≠ [0] → nodeAt r.1 a = some p → p.2.1 = true → 0 < P598.perimOf p ∧ sourceOf p ≠ 0

/-- The callers of r and r' for which P holds are linked, and new positive ones have the same bit. -/
def LinkedOn (r r' : Tour) (P : ℕ → Prop) : Prop :=
  ∀ n n', Lead r n → Lead r' n' → SameCaller r r' n n' → P n → Linked r r' n n' ∧ SameBit r r' n n'

variable {r r' : Tour} {V W : S12.Address → Visit}

theorem same_cell {X Y : Visit} (h : Same r r' X Y) : cell r X = cell r' Y := h.part

/-- **Inside.** If all callers which are parts of the disk of a are linked, everything strictly below a is the same. -/
theorem inside_same (hV : IsTour r.2 V) (hW : IsTour r'.2 W) (nV : Nest r V) (nW : Nest r' W) {a a' : S12.Address} (h0 : a ≠ []) (h0' : a' ≠ [])
    (fV : cell r (V a) = region r (V a).caller) (rV : interior (closure (cell r (V a))) = cell r (V a)) (hT : Twin r r' (V a) (W a'))
    (hL : ∀ n n', Lead r n → Lead r' n' → SameCaller r r' n n' → region r n ⊆ region r (V a).caller →
      Linked r r' n n' ∧ (region r n ≠ region r (V a).caller → SameBit r r' n n')) :
    ∀ e, Twin r r' (V (a ++ e)) (W (a' ++ e)) ∧ Linked r r' (V (a ++ e)).caller (W (a' ++ e)).caller ∧
      (e ≠ [] → Same r r' (V (a ++ e)) (W (a' ++ e))) := by
  intro e
  induction e using List.reverseRecOn with
  | nil =>
    simp only [List.append_nil]
    exact ⟨hT,(hL _ _ (visit_lead hV nV a) (visit_lead hW nW a') hT.caller Subset.rfl).1,fun h => absurd rfl h⟩
  | append_singleton e i ih =>
    obtain ⟨h1,h2,-⟩ := ih
    have k1 : kid (a ++ e) i = a ++ (e ++ [i]) := by rw [kid_of (by simp [h0]), List.append_assoc]
    have k2 : kid (a' ++ e) i = a' ++ (e ++ [i]) := by rw [kid_of (by simp [h0']), List.append_assoc]
    obtain ⟨j,hj,hX⟩ := hV.children (a ++ e) i
    obtain ⟨k,hk,hY⟩ := hW.children (a' ++ e) i
    rw [k1] at hX
    rw [k2] at hY
    have hr := region_below hV nV h0 fV rV (e ++ [i])
    have key : SameCaller r r' (V (a ++ (e ++ [i]))).caller (W (a' ++ (e ++ [i]))).caller →
        Linked r r' (V (a ++ (e ++ [i]))).caller (W (a' ++ (e ++ [i]))).caller ∧ ((V (a ++ (e ++ [i]))).fresh = true →
          SameBit r r' (V (a ++ (e ++ [i]))).caller (W (a' ++ (e ++ [i]))).caller) :=
      fun hs => (hL _ _ (visit_lead hV nV _) (visit_lead hW nW _) hs hr).imp_right fun h hf => h fun he => by
        rcases kid_cases hV (a ++ e) i with h5 | h5
        · rw [k1] at h5
          have h6 : cell r (V (a ++ (e ++ [i]))) = cell r (V a) := by
            rw [fV, ← he]; unfold cell; rw [h5.2.2.2.1]; rfl
          have h7 : Over a (a ++ (e ++ [i])) := by
            cases e with
            | nil => exact ⟨i,by rw [kid_of h0]; exact List.prefix_refl _⟩
            | cons k t => exact ⟨k,t ++ [i],by rw [kid_of h0]; simp⟩
          exact over_strict hV nV h7 h6.symm.subset
        · rw [k1, hf] at h5; cases h5.1
    have hs := child_step h1 h2 hj hk hX hY fun hf hc => (key hc).2 hf hc
    exact ⟨Same.twin hs,(key hs.caller).1,fun _ => hs⟩

/-- **Outside.** If all callers which are no parts of the disk of a are linked, everything which is not strictly below a is the same. -/
theorem outside_same (hV : IsTour r.2 V) (hW : IsTour r'.2 W) (nV : Nest r V) (nW : Nest r' W) {a : S12.Address} (h0 : a ≠ []) (h1 : a ≠ [0])
    (hroot : SameRoots r r') (hρ : r.2.2 = r'.2.2) (hL : LinkedOn r r' fun n => ¬region r n ⊆ cell r (V a))
    (hB : ∀ n n', Lead r n → Lead r' n' → region r n = cell r (V a) → SameBit r r' n n') :
    ∀ b, (a <+: b ∧ b ≠ a) ∨ (Same r r' (V b) (W b) ∧ (¬a <+: b → Linked r r' (V b).caller (W b).caller)) := by
  have link : ∀ b, ¬a <+: b → SameCaller r r' (V b).caller (W b).caller →
      Linked r r' (V b).caller (W b).caller ∧ SameBit r r' (V b).caller (W b).caller := fun b hb hs =>
    hL _ _ (visit_lead hV nV b) (visit_lead hW nW b) hs (region_off hV nV h0 h1 hb)
  have n0 : ¬a <+: ([] : S12.Address) := fun h => h0 (List.prefix_nil.1 h)
  have n1 : ¬a <+: [0] := fun h => by
    rcases List.prefix_cons_iff.1 h with h | ⟨t,rfl,ht⟩
    · exact h0 h
    · exact h1 (by rw [List.prefix_nil.1 ht])
  have hbit : (caller r.2.1 (rootCaller r.2.1 true)).interiorSide = (caller r'.2.1 (rootCaller r'.2.1 true)).interiorSide := by
    have hs := hroot true
    have := (link [] n0 (by rw [hV.blue.caller, hW.blue.caller]; exact hs)).2
    rw [hV.blue.caller, hW.blue.caller] at this
    exact this hs (hV.roots true).2.1
  refine address_cases _ (.inr ?_) (.inr ?_) fun b i ih => ?_
  · have hb := hV.blue
    rw [hbit, hρ] at hb
    have := enters_same hb hW.blue (hroot true)
    exact ⟨this,fun h => (link _ h this.caller).1⟩
  · have hb := hV.red
    rw [hbit, hρ] at hb
    have := enters_same hb hW.red (hroot false)
    exact ⟨this,fun h => (link _ h this.caller).1⟩
  · by_cases hs : a <+: kid b i ∧ kid b i ≠ a
    · exact .inl hs
    refine .inr ?_
    have hab : ¬a <+: b := fun hab => by
      have hb : b ≠ [] := fun e => h0 (List.prefix_nil.1 (e ▸ hab))
      refine hs ⟨hab.trans (by rw [kid_of hb]; exact List.prefix_append _ _),fun e => ?_⟩
      have h2 := hab.length_le
      rw [← e, kid_of hb, List.length_append, List.length_singleton] at h2
      omega
    obtain ⟨h2,h3⟩ := ih.resolve_left fun h => hab h.1
    obtain ⟨j,hj,hX⟩ := hV.children b i
    obtain ⟨k,hk,hY⟩ := hW.children b i
    have hσ : SameBit r r' (V (kid b i)).caller (W (kid b i)).caller := fun hc hk0 => by
      by_cases h4 : a <+: kid b i
      · have e : kid b i = a := by_contra fun h => hs ⟨h4,h⟩
        rcases kid_cases hV b i with h5 | h5
        · have h6 : region r (V (kid b i)).caller = cell r (V a) := by
            rw [← e]; unfold cell; rw [h5.2.2.2.1]; rfl
          exact hB _ _ (visit_lead hV nV _) (visit_lead hW nW _) h6 hc hk0
        · -- the caller is that of the parent
          have h7 := region_off hV nV h0 h1 hab
          rw [← h5.2.2.1] at h7
          exact (hL _ _ (visit_lead hV nV _) (visit_lead hW nW _) hc h7).2 hc hk0
      · exact (link _ h4 hc).2 hc hk0
    have := child_step (Same.twin h2) (h3 hab) hj hk hX hY fun _ => hσ
    exact ⟨this,fun h => (link _ h this.caller).1⟩

/-! ### From visits to what the surface shows -/

theorem node_inr {v : Input} {a : S12.Address} {p : S12.PrimaryNode} (h : nodeAt v a = some p) : v.1 a = .inr p := by
  unfold nodeAt at h
  cases h1 : v.1 a with
  | inl u => rw [h1] at h; cases h
  | inr q => rw [h1] at h; cases h; rfl

/-- What the exploration says about the address a. -/
def Told (r : Tour) (V : S12.Address → Visit) (a : S12.Address) : Prop :=
  (∃ p, nodeAt r.1 a = some p ∧ (V a).Shows r.2.1 a p) ∧ K13.core r.1 a = closure (cell r (V a)) ∧
    frame r.1.2.1.1.1 '' placed r.1 a = closure (cell r (V a))

theorem code_same {a b : S12.Address} (ha : Told r V a) (hb : Told r' W b) (h : cell r (V a) = cell r' (W b)) :
    P1586.coreCode r.1 a = P1586.coreCode r'.1 b := by
  funext i
  change decide (K13.core r.1 a ∩ _).Nonempty = decide (K13.core r'.1 b ∩ _).Nonempty
  rw [ha.2.1, hb.2.1, h]

/-- **Equal insides.** -/
theorem inside_eq {a a' : S12.Address} (h0 : a ≠ []) (h0' : a' ≠ []) (hV : ∀ b, Told r V b) (hW : ∀ b, Told r' W b)
    (h : ∀ e, Twin r r' (V (a ++ e)) (W (a' ++ e)) ∧ Linked r r' (V (a ++ e)).caller (W (a' ++ e)).caller ∧
      (e ≠ [] → Same r r' (V (a ++ e)) (W (a' ++ e)))) : P1761.inside a r.1 = P1761.inside a' r'.1 := by
  refine Prod.ext (funext fun e => ?_) (funext fun e => ?_)
  · by_cases he : e = []
    · subst he; simp only [P1761.inside, Function.update_self]
    · simp only [P1761.inside, Function.update_of_ne he]
      unfold P598.treeBelow
      rw [P1761.below_ne h0, P1761.below_ne h0']
      obtain ⟨p,hp,sp⟩ := (hV (a ++ e)).1
      obtain ⟨p',hp',sp'⟩ := (hW (a' ++ e)).1
      rw [node_inr hp, node_inr hp', Sum.map_inr, Sum.map_inr, node_step ((h e).2.2 he) (h e).2.1 sp sp']
  · by_cases he : e = []
    · subst he; simp only [P1761.inside, Function.update_self]
    · simp only [P1761.inside, Function.update_of_ne he]
      rw [P1761.below_ne h0, P1761.below_ne h0']
      exact code_same (hV _) (hW _) (h e).1.part

/-- Disks around z are read from sign and place of the visit. -/
theorem disk_iff (hT : Typical r) {b : S12.Address} (hV : Told r V b) (z : ℂ) (U : Window) : P1761.DiskAt z U r.1 b ↔
    b ≠ [] ∧ b ≠ [0] ∧ (V b).positive = true ∧ closure (cell r (V b)) ⊆ pt '' (U : Set ℂ) ∧
      ∃ δ : ℝ, 0 < δ ∧ ∀ y ∈ ({z} : Set ℂ), pt '' Metric.closedBall y δ ⊆ closure (cell r (V b)) := by
  obtain ⟨⟨p,hp,sp⟩,hc,-⟩ := hV
  have hc' : P598.core .marks r.1 b = closure (cell r (V b)) := hc
  have hs : p.2.1 = (V b).positive := congrArg Prod.fst sp.sign
  unfold P1761.DiskAt P1432.DiskAround
  rw [hc']
  constructor
  · rintro ⟨h1,h2,q,hq,h3,-,-,h4,h5⟩
    obtain rfl : p = q := Option.some.inj (hp.symm.trans hq)
    exact ⟨h1,h2,hs ▸ h3,h4,h5⟩
  · rintro ⟨h1,h2,h3,h4,h5⟩
    have h6 := hT.pos b p h1 h2 hp (hs.trans h3)
    exact ⟨h1,h2,p,hp,hs.trans h3,h6.1,h6.2,h4,h5⟩

/-- **Equal outsides.** -/
theorem outside_eq {a : S12.Address} (z : ℂ) (U : Window) (hT : Typical r) (hT' : Typical r') (hV : ∀ b, Told r V b) (hW : ∀ b, Told r' W b)
    (hu : r.1.2.1 = r'.1.2.1) (w : S10.WallSample)
    (h : ∀ b, (a <+: b ∧ b ≠ a) ∨ (Same r r' (V b) (W b) ∧ (¬a <+: b → Linked r r' (V b).caller (W b).caller))) :
    (P1761.DiskAt z U r.1 a ↔ P1761.DiskAt z U r'.1 a) ∧ P1761.outer z U a (r.1,w) = P1761.outer z U a (r'.1,w) := by
  have hd : ∀ b, ¬(a <+: b ∧ b ≠ a) → (P1761.DiskAt z U r.1 b ↔ P1761.DiskAt z U r'.1 b) := fun b hb => by
    obtain ⟨h1,-⟩ := (h b).resolve_left hb
    rw [disk_iff hT (hV b), disk_iff hT' (hW b), same_cell h1, h1.positive]
  have ha := (h a).resolve_left fun h => h.2 rfl
  refine ⟨hd a fun h => h.2 rfl,?_⟩
  refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)
  · change P1761.cutAt a r.1 = P1761.cutAt a r'.1
    refine Prod.ext (funext fun b => ?_) (Prod.ext hu (funext fun b => ?_))
    · change (if a <+: b then _ else r.1.1 b) = if a <+: b then _ else r'.1.1 b
      split_ifs with hb
      · rfl
      · obtain ⟨h1,h2⟩ := (h b).resolve_left fun h => hb h.1
        obtain ⟨p,hp,sp⟩ := (hV b).1
        obtain ⟨p',hp',sp'⟩ := (hW b).1
        rw [node_inr hp, node_inr hp']
        exact congrArg _ (Prod.ext (sp.birth.trans sp'.birth.symm) (node_step h1 (h2 hb) sp sp'))
    · change (if a <+: b then _ else r.1.2.2 b) = if a <+: b then _ else r'.1.2.2 b
      split_ifs with hb
      · rfl
      · obtain ⟨h1,-⟩ := (h b).resolve_left fun h => hb h.1
        have h3 : placed r.1 b = placed r'.1 b := by
          have e := (hV b).2.2.trans ((congrArg closure (same_cell h1)).trans (hW b).2.2.symm)
          rw [← hu] at e
          exact (frame r.1.2.1.1.1).injective.image_injective e
        funext i
        rw [hT.coded, hT'.coded, h3]
  · funext b
    change (if a <+: b ∧ b ≠ a then false else decide _) = if a <+: b ∧ b ≠ a then false else decide _
    split_ifs with hb
    · rfl
    · exact decide_eq_decide.2 (hd b hb)
  · change inputFields .marks (r.1,w) = inputFields .marks (r'.1,w)
    simp only [inputFields, hu]
  · exact code_same (hV a) (hW a) (same_cell ha.1)

end CriticalFK.P1855
#print axioms CriticalFK.P1855.inside_eq
#print axioms CriticalFK.P1855.outside_eq
