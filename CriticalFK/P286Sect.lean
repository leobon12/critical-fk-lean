import CriticalFK.P286Rest
import CriticalFK.P286Read
import MoT.S13R1G
import MoT.S13C2

/-! P286, 10: the two sectors of a chain with curves as a Borel function `SS`, and how it reads the part up to a label and the rest. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc MoT.Sk15 MoT.S15A4 MoT.S15B2
open scoped ENNReal NNReal Classical

namespace CriticalFK.P286

section Class
variable {X : Type} {f : X → ℝ≥0∞} {r s : RawChain X}

theorem fine_same (h : SameChain r s) (hr : Fine f r) : Fine f s := by
  obtain ⟨e, h1, h2⟩ := h.symm
  have hl : ∀ {t : RawChain X} (n : {n // (t n).isSome}), lab t n.1 = ((t n).get n.2).1 := fun {t} n => by
    obtain ⟨n, hn⟩ := n
    obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 hn
    simp [lab, hp]
  refine ⟨fun i j hi hj e' => ?_, fun i hi => ?_, fun i hi => ?_⟩
  · have a := h2 ⟨i, hi⟩ ⟨j, hj⟩
    have b := h2 ⟨j, hj⟩ ⟨i, hi⟩
    rw [← hl, ← hl, ← hl, ← hl] at a b
    have : lab r (e ⟨i, hi⟩).1 = lab r (e ⟨j, hj⟩).1 :=
      le_antisymm (not_lt.1 fun h => absurd (b.2 h) (by simp [e'])) (not_lt.1 fun h => absurd (a.2 h) (by simp [e']))
    exact congrArg Subtype.val (e.injective (Subtype.ext (hr.labels _ _ (e _).2 (e _).2 this)))
  · rw [show entry f s i = entry f r (e ⟨i, hi⟩).1 from entry_same f e h1 ⟨i, hi⟩]
    exact hr.size _ (e _).2
  · rw [show rawPre f s i = rawPre f r (e ⟨i, hi⟩).1 from rawPre_same f e h1 h2 ⟨i, hi⟩]
    exact hr.pre _ (e _).2

/-- The chains with a fine representation. -/
def FineC (f : X → ℝ≥0∞) (C : Chain X) : Prop := ∃ r, C = Chain.mk r ∧ Fine f r

theorem fineC_mk : FineC f (Chain.mk r) ↔ Fine f r :=
  ⟨fun ⟨_, h, h'⟩ => fine_same (Quotient.exact h).symm h', fun h => ⟨r, rfl, h⟩⟩

theorem fine_pick (hr : Fine f r) (p : ℕ → Prop) : Fine f (pick' p r) := by
  refine ⟨fun i j hi hj h => ?_, fun i hi => ?_, fun i hi => ?_⟩
  · have a := pick'_some.1 hi
    have b := pick'_some.1 hj
    rw [lab_pick a.2, lab_pick b.2] at h
    exact hr.labels i j a.1 b.1 h
  · have a := pick'_some.1 hi
    rw [entry_pick, ite_eq_left a.2]; exact hr.size i a.1
  · have a := pick'_some.1 hi
    refine lt_of_le_of_lt (ENNReal.tsum_le_tsum fun j => ?_) (hr.pre i a.1)
    rw [term_pick a.2]
    split_ifs with h1 h2 h2
    exacts [le_rfl, absurd h1.2 h2, zero_le, le_rfl]

variable [MeasurableSpace X]

theorem meas_fine (hf : Measurable f) : MeasurableSet {r : RawChain X | Fine f r} := by
  have e : {r : RawChain X | Fine f r} = (⋂ i, ⋂ j, {r | (r i).isSome → (r j).isSome → lab r i = lab r j → i = j}) ∩
      ((⋂ i, {r | (r i).isSome → 0 < entry f r i ∧ entry f r i < ⊤}) ∩ ⋂ i, {r | (r i).isSome → rawPre f r i < ⊤}) := by
    ext r
    simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter]
    exact ⟨fun h => ⟨h.labels, h.size, h.pre⟩, fun h => ⟨h.1, h.2.1, h.2.2⟩⟩
  rw [e]
  have him : ∀ {A B : Set (RawChain X)}, MeasurableSet A → MeasurableSet B → MeasurableSet {r | r ∈ A → r ∈ B} := fun {A B} hA hB => by
    have : {r | r ∈ A → r ∈ B} = Aᶜ ∪ B := by ext r; simp [imp_iff_not_or]
    rw [this]; exact hA.compl.union hB
  refine (MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => ?_).inter ((MeasurableSet.iInter fun i => ?_).inter (MeasurableSet.iInter fun i => ?_))
  · exact him (meas_isSome i) (him (meas_isSome j) (him (measurableSet_eq_fun (meas_lab i) (meas_lab j)) (MeasurableSet.const (i = j))))
  · exact him (meas_isSome i) ((measurableSet_lt measurable_const (meas_entry hf i)).inter (measurableSet_lt (meas_entry hf i) measurable_const))
  · exact him (meas_isSome i) (measurableSet_lt (meas_pre hf i) measurable_const)

theorem meas_fineC (hf : Measurable f) : MeasurableSet {C : Chain X | FineC f C} := by
  show MeasurableSet (Chain.mk ⁻¹' {C : Chain X | FineC f C})
  have : (Chain.mk ⁻¹' {C : Chain X | FineC f C}) = {r : RawChain X | Fine f r} := by ext r; exact fineC_mk
  rw [this]; exact meas_fine hf

variable [Inhabited X]

/-- The reading of a chain at the level `T`, jointly measurable. -/
def rd (f : X → ℝ≥0∞) (a : ℝ≥0∞ → ℝ≥0∞) (T : ℝ) (C : Chain X) : ℝ≥0∞ :=
  rawStrad f a (ENNReal.ofReal T) (canon fun j => Sk15.Chain.pick f (level j) C)

theorem meas_rd (hf : Measurable f) {a : ℝ≥0∞ → ℝ≥0∞} (ha : Measurable a) : Measurable fun q : ℝ × Chain X => rd f a q.1 q.2 := by
  have h1 : Measurable fun q : ℝ × Chain X => canon fun j => Sk15.Chain.pick f (level j) q.2 :=
    meas_canon.comp (measurable_pi_iff.2 fun j => (meas_chainPick hf _).comp measurable_snd)
  exact (meas_rawStrad hf ha).comp ((ENNReal.measurable_ofReal.comp measurable_fst).prodMk h1)

omit [MeasurableSpace X] [Inhabited X] in
theorem rd_mk (hr : Fine f r) (a : ℝ≥0∞ → ℝ≥0∞) (T : ℝ) : rd f a T (Chain.mk r) = rawStrad f a (ENNReal.ofReal T) r := by
  show Chain.strad f a (ENNReal.ofReal T) (Chain.mk (canon fun j => pick f (level j) r)) = _
  rw [hr.canon_eq]; rfl
end Class

variable {γ k : ℝ} {ws : Side → ℝ} {G : Set Curve} {r r' s : RawChain (Dec hWin 1)} {d : Side → CutData}

/-- Different labels, curves in `G`. -/
def Dom (G : Set Curve) (r : RawChain (Dec hWin 1)) : Prop :=
  S13C0.Labelled r ∧ ∀ j l h c, r j = some (l, h, c) → c ∈ (fun c : Fin 1 → Curve => c 0) ⁻¹' G

/-- Both sectors. -/
def SS (γ : ℝ) (G : Set Curve) (r : RawChain (Dec hWin 1)) : Chain (Bead γ) × Chain (Bead γ) :=
  if Dom G r then (sector γ 0 r, sector γ 1 r) else default

theorem good_walls (hG : ∀ c ∈ G, S12G.ChordGeom k ws c) {c : Fin 1 → Curve} (hc : c ∈ (fun c : Fin 1 → Curve => c 0) ⁻¹' G) (i : Fin 2) :
    S13C0.GoodWalls (walls i c) := S13C0.goodWalls_chord (hG _ hc).simple (fun s => (hG _ hc).order s) i

theorem meas_dom (hm : MeasurableSet G) : MeasurableSet {r | Dom G r} := by
  have him : ∀ {A B : Set (RawChain (Dec hWin 1))}, MeasurableSet A → MeasurableSet B → MeasurableSet {r | r ∈ A → r ∈ B} := fun {A B} hA hB => by
    have : {r | r ∈ A → r ∈ B} = Aᶜ ∪ B := by ext r; simp [imp_iff_not_or]
    rw [this]; exact hA.compl.union hB
  have e : {r | Dom G r} = (⋂ i, ⋂ j, {r | (r i).isSome → (r j).isSome → lab r i = lab r j → i = j}) ∩
      ⋂ j, (fun r : RawChain (Dec hWin 1) => r j) ⁻¹' (Option.some '' {p | p.2.2 0 ∈ Gᶜ})ᶜ := by
    ext r
    simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter, Dom, S13C0.Labelled]
    refine and_congr Iff.rfl (forall_congr' fun j => ⟨?_, fun h l h' c e => ?_⟩)
    · rintro h ⟨⟨l, h', c⟩, hp, e⟩
      exact hp (h l h' c e.symm)
    · by_contra hc
      exact h ⟨(l, h', c), hc, e.symm⟩
  rw [e]
  refine (MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => ?_).inter (MeasurableSet.iInter fun j => measurable_pi_apply j ?_)
  · exact him (meas_isSome i) (him (meas_isSome j) (him (measurableSet_eq_fun (meas_lab i) (meas_lab j)) (MeasurableSet.const (i = j))))
  · refine (MeasurableSpace.measurableSet_generateFrom (Or.inr ⟨_, ?_, rfl⟩)).compl
    exact hm.compl.preimage ((measurable_pi_apply 0).comp measurable_snd.snd)

theorem meas_SS (hm : MeasurableSet G) (hG : ∀ c ∈ G, S12G.ChordGeom k ws c) : Measurable (SS γ G) := by
  have h := fun i => S13C2.measurable_sector γ (hm.preimage (measurable_pi_apply (0 : Fin 1))) (fun c hc i => good_walls hG hc i) i
  refine measurable_of_restrict_of_restrict_compl (meas_dom hm) ?_ ?_
  · have e : Set.domRestrict {r | Dom G r} (SS γ G) = fun r => (MoT.sector γ 0 r.1, MoT.sector γ 1 r.1) := funext fun r => ite_eq_left r.2
    rw [e]; exact (h 0).prodMk (h 1)
  · have e : Set.domRestrict {r | Dom G r}ᶜ (SS γ G) = fun _ => default := funext fun r => ite_eq_right r.2
    rw [e]; exact measurable_const

/-- The list for a chain with good curves. -/
theorem Dom.sector (hG : ∀ c ∈ G, S12G.ChordGeom k ws c) (hr : Dom G r) (i : Fin 2) :
    (∃ d : CutData, d.Of γ half (walls i) r) ∧ ∀ d : CutData, d.Of γ half (walls i) r → MoT.sector γ i r = plainBeads γ d.out :=
  S13C0.sector_chain hr.1 i fun j l h c e => good_walls hG (hr.2 j l h c e) i

theorem Dom.cut (hG : ∀ c ∈ G, S12G.ChordGeom k ws c) (hr : Dom G r) : ∃ d, Anc.IsCut γ r d := by
  choose d hd using fun s : Side => (hr.sector (γ := γ) hG (sideOf s)).1
  exact ⟨d, hd⟩

theorem Dom.eq (hG : ∀ c ∈ G, S12G.ChordGeom k ws c) (hr : Dom G r) (hd : Anc.IsCut γ r d) :
    SS γ G r = (Chain.mk (RR γ (d .left)), Chain.mk (RR γ (d .right))) :=
  (ite_eq_left hr).trans (Prod.ext ((hr.sector hG 0).2 _ (hd .left)) ((hr.sector hG 1).2 _ (hd .right)))

theorem Dom.part (hr : Dom G r) {q : ℕ → Prop} (h : Part q r r') : Dom G r' := ⟨h.labelled hr.1, fun j l h' c e => by
  obtain ⟨-, l', e'⟩ := h.sub j l (h', c) e
  exact hr.2 j l' h' c e'⟩

theorem Dom.part_eq (hG : ∀ c ∈ G, S12G.ChordGeom k ws c) (hr : Dom G r) (hd : Anc.IsCut γ r d) {q : ℕ → Prop} (h : Part q r r') :
    SS γ G r' = (Chain.mk (pick' (fun m => q ((d .left).idx m)) (RR γ (d .left))), Chain.mk (pick' (fun m => q ((d .right).idx m)) (RR γ (d .right)))) := by
  have hr' := hr.part h
  refine (ite_eq_left hr').trans (Prod.ext ?_ ?_)
  · exact ((hr'.sector hG 0).2 _ (rest_of h (hd .left))).trans (beads_rest q _)
  · exact ((hr'.sector hG 1).2 _ (rest_of h (hd .right))).trans (beads_rest q _)

/-- The sectors do not see the enumeration. -/
theorem inv_SS (hG : ∀ c ∈ G, S12G.ChordGeom k ws c) : Inv (SS γ G) := fun r s h => by
  have hc := same_of_points h
  have key : ∀ {r s : RawChain (Dec hWin 1)}, Sk04.SamePoints r s → Dom G s → Dom G r := fun {r s} ⟨e, he⟩ hs => by
    have hv : ∀ n : {n // (r n).isSome}, r n.1 = s (e n).1 := fun n => by
      rw [← Option.some_get n.2, ← Option.some_get (e n).2, he n]
    refine ⟨fun i j hi hj hl => ?_, fun j l h c hj => ?_⟩
    · have a := hs.1 (e ⟨i, hi⟩).1 (e ⟨j, hj⟩).1 (e _).2 (e _).2 (by
        have h1 := hv ⟨i, hi⟩
        have h2 := hv ⟨j, hj⟩
        simp only [lab] at hl ⊢
        rw [← h1, ← h2]; exact hl)
      exact congrArg Subtype.val (e.injective (Subtype.ext a))
    · have hj' : (r j).isSome := by rw [hj]; rfl
      exact hs.2 (e ⟨j, hj'⟩).1 l h c ((hv ⟨j, hj'⟩).symm.trans hj)
  have hs : Sk04.SamePoints s r := by
    obtain ⟨e, he⟩ := h
    exact ⟨e.symm, fun n => by have := he (e.symm n); simp only [Equiv.apply_symm_apply] at this; exact this.symm⟩
  by_cases hd : Dom G r
  · have hd' := key hs hd
    have hb : beads γ r = beads γ s := Quotient.sound (S13R1.same_map _ hc)
    refine (ite_eq_left hd).trans (Eq.trans ?_ (ite_eq_left hd').symm)
    exact Prod.ext (S13R1.sector_congr hb hd.1 hd'.1 0 (fun j l h c e => good_walls hG (hd.2 j l h c e) 0) fun j l h c e => good_walls hG (hd'.2 j l h c e) 0)
      (S13R1.sector_congr hb hd.1 hd'.1 1 (fun j l h c e => good_walls hG (hd.2 j l h c e) 1) fun j l h c e => good_walls hG (hd'.2 j l h c e) 1)
  · exact (ite_eq_right hd).trans (ite_eq_right fun hd' => hd (key h hd')).symm

end CriticalFK.P286
