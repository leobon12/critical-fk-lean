import CriticalFK.S41Defs
import MoT.S04J0

/-! P467, part 1: the canonical list of a chain. `cl ℓ r` lists the entries of `r` by decreasing size `ℓ`; the label is the total size of the
entries before it. It is a Borel function of the list, sees only the ordered chain, and commutes with maps of the objects. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P467

variable {X Y : Type} (ℓ : X → ℝ≥0∞) (r : RawChain X)

/-- The number of entries which are larger than `a`. -/
def big (a : ℝ≥0∞) : ℝ≥0∞ := ∑' j, (r j).elim 0 fun p => if a < ℓ p.2 then 1 else 0
/-- The size of the entries with label below `t`. -/
def before (t : ℝ) : ℝ≥0∞ := ∑' j, (r j).elim 0 fun p => if p.1 < t then ℓ p.2 else 0
/-- The entry `n` has the rank `k`. -/
def At (k n : ℕ) : Prop := (r n).elim False fun p => big ℓ r (ℓ p.2) = k
/-- **The canonical list.** -/
def cl : RawChain X := fun k => if h : ∃! n, At ℓ r k n then (r h.choose).map fun p => ((before ℓ r p.1).toReal, p.2) else none

variable {ℓ r}

theorem at_some {k n : ℕ} {p : ℝ × X} (h : r n = some p) : At ℓ r k n ↔ big ℓ r (ℓ p.2) = k := by unfold At; rw [h]; rfl

theorem At.ex {k n : ℕ} (h : At ℓ r k n) : ∃ p, r n = some p ∧ big ℓ r (ℓ p.2) = k := by
  unfold At at h
  cases e : r n with
  | none => rw [e] at h; exact h.elim
  | some p => rw [e] at h; exact ⟨p, rfl, h⟩

theorem cl_eq {k n : ℕ} {p : ℝ × X} (h : r n = some p) (hn : At ℓ r k n) (hu : ∀ m, At ℓ r k m → m = n) :
    cl ℓ r k = some ((before ℓ r p.1).toReal, p.2) := by
  have H : ∃! n, At ℓ r k n := ⟨n, hn, hu⟩
  unfold cl
  rw [dite_eq_left H, hu _ H.choose_spec.1, h]; rfl

theorem cl_none {k : ℕ} (h : ¬ ∃! n, At ℓ r k n) : cl ℓ r k = none := dite_eq_right h

theorem cl_some {k : ℕ} {q : ℝ × X} (h : cl ℓ r k = some q) :
    ∃ n p, r n = some p ∧ At ℓ r k n ∧ (∀ m, At ℓ r k m → m = n) ∧ q = ((before ℓ r p.1).toReal, p.2) := by
  by_cases H : ∃! n, At ℓ r k n
  · obtain ⟨n, hn, hu⟩ := H
    obtain ⟨p, hp, -⟩ := hn.ex
    refine ⟨n, p, hp, hn, hu, ?_⟩
    rw [cl_eq hp hn hu] at h
    exact (Option.some.inj h).symm
  · rw [cl_none H] at h; exact absurd h (by simp)

/-! ## It sees only the ordered chain -/

theorem tsum_get {Z : Type} (t : ℕ → Option Z) (g : Z → ℝ≥0∞) : ∑' n, (t n).elim 0 g = ∑' n : {n // (t n).isSome}, g ((t n).get n.2) := by
  have h2 := tsum_subtype_eq_of_support_subset (s := {n | (t n).isSome}) (f := fun n => (t n).elim 0 g) fun n hn => by
    show (t n).isSome
    cases h : t n with
    | none => exact absurd (by simp [h]) (Function.mem_support.1 hn)
    | some p => rfl
  rw [← h2]
  refine tsum_congr fun n => ?_
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 (show (t n).isSome from n.2)
  have : (t n).get n.2 = p := Option.get_of_eq_some _ hp
  rw [this, hp]; rfl

theorem cl_same {s : RawChain X} (h : SameChain r s) : cl ℓ r = cl ℓ s := by
  obtain ⟨e, h1, h2⟩ := h
  have hb : ∀ a, big ℓ r a = big ℓ s a := fun a => by
    unfold big
    rw [tsum_get, tsum_get, ← e.tsum_eq]
    exact tsum_congr fun n => by rw [h1 n]
  have hs : ∀ n : {n // (r n).isSome}, before ℓ r ((r n).get n.2).1 = before ℓ s ((s (e n)).get (e n).2).1 := fun n => by
    unfold before
    rw [tsum_get, tsum_get, ← e.tsum_eq]
    exact tsum_congr fun m => by simp only [h1 m, h2 m n]
  have g : ∀ {t : RawChain X} {n : ℕ} (hn : (t n).isSome), t n = some ((t n).get hn) := fun hn => (Option.some_get hn).symm
  have ha : ∀ k (n : {n // (r n).isSome}), At ℓ r k n ↔ At ℓ s k (e n) := fun k n => by
    rw [at_some (g n.2), at_some (g (e n).2), hb, h1 n]
  have some_of : ∀ {t : RawChain X} {k n}, At ℓ t k n → (t n).isSome := fun h => by obtain ⟨p, hp, -⟩ := h.ex; rw [hp]; rfl
  funext k
  by_cases H : ∃! n, At ℓ r k n
  · obtain ⟨n, hn, hu⟩ := H
    let n' : {n // (r n).isSome} := ⟨n, some_of hn⟩
    rw [cl_eq (g n'.2) hn hu, cl_eq (g (e n').2) ((ha k n').1 hn) fun m hm => ?_, hs, h1]
    let m' : {n // (s n).isSome} := ⟨m, some_of hm⟩
    have h3 : At ℓ r k (e.symm m') := (ha k _).2 (by rw [Equiv.apply_symm_apply]; exact hm)
    have h4 : e.symm m' = n' := Subtype.ext (hu _ h3)
    have h5 : m' = e n' := by rw [← h4, Equiv.apply_symm_apply]
    exact congrArg Subtype.val h5
  · rw [cl_none H, cl_none]
    rintro ⟨m, hm, hu⟩
    let m' : {n // (s n).isSome} := ⟨m, some_of hm⟩
    refine H ⟨(e.symm m').1, (ha k _).2 (by rw [Equiv.apply_symm_apply]; exact hm), fun n hn => ?_⟩
    let n' : {n // (r n).isSome} := ⟨n, some_of hn⟩
    have h5 : e n' = m' := Subtype.ext (hu _ ((ha k n').1 hn))
    show n'.1 = _
    rw [← h5, Equiv.symm_apply_apply]

/-! ## Maps of the objects -/

theorem map_some {g : X → Y} {n : ℕ} {q : ℝ × Y} (h : r.map g n = some q) : ∃ p, r n = some p ∧ q = (p.1, g p.2) := by
  obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.1 (show (r n).map (fun p => (p.1, g p.2)) = some q from h)
  exact ⟨p, hp, rfl⟩

theorem map_eq {g : X → Y} {n : ℕ} {p : ℝ × X} (h : r n = some p) : r.map g n = some (p.1, g p.2) := by simp [RawChain.map, h]
theorem map_none {g : X → Y} {n : ℕ} (h : r n = none) : r.map g n = none := by simp [RawChain.map, h]

theorem elim_map {Z : Type} {g : X → Y} {n : ℕ} (c : Z) (f : ℝ × Y → Z) : (r.map g n).elim c f = (r n).elim c fun p => f (p.1, g p.2) := by
  cases h : r n with
  | none => rw [map_none h]; rfl
  | some p => rw [map_eq h]; rfl

theorem elim_congr {Z W : Type} {o : Option Z} {c : W} {f f' : Z → W} (h : ∀ z, o = some z → f z = f' z) : o.elim c f = o.elim c f' := by
  cases o with
  | none => rfl
  | some z => exact h z rfl

theorem cl_map {ℓ' : Y → ℝ≥0∞} {g : X → Y} (h : ∀ n p, r n = some p → ℓ' (g p.2) = ℓ p.2) : cl ℓ' (r.map g) = (cl ℓ r).map g := by
  have hb : ∀ a, big ℓ' (r.map g) a = big ℓ r a := fun a => tsum_congr fun n => by
    rw [elim_map]; exact elim_congr fun p hp => by simp only [h n p hp]
  have hs : ∀ a, before ℓ' (r.map g) a = before ℓ r a := fun a => tsum_congr fun n => by
    rw [elim_map]; exact elim_congr fun p hp => by simp only [h n p hp]
  have ha : ∀ k n, At ℓ' (r.map g) k n ↔ At ℓ r k n := fun k n => by
    cases e : r n with
    | none => unfold At; rw [map_none e, e]; exact Iff.rfl
    | some p => rw [at_some e, at_some (map_eq e), hb, h n p e]
  funext k
  by_cases H : ∃! n, At ℓ r k n
  · obtain ⟨n, hn, hu⟩ := H
    obtain ⟨p, hp, -⟩ := hn.ex
    rw [cl_eq (map_eq hp) ((ha k n).2 hn) fun m hm => hu m ((ha k m).1 hm), map_eq (cl_eq hp hn hu), hs]
  · rw [cl_none (by simpa only [ha] using H), map_none (cl_none H)]

/-! ## Measurability -/

section Meas
variable [MeasurableSpace X]

theorem measurable_elim₂ {Z W V : Type} [MeasurableSpace Z] [MeasurableSpace W] [MeasurableSpace V] {c : W → V} (hc : Measurable c) {f : Z × W → V}
    (hf : Measurable f) : Measurable fun q : Option Z × W => q.1.elim (c q.2) fun x => f (x, q.2) := by
  rcases isEmpty_or_nonempty Z with h | ⟨⟨z⟩⟩
  · have e : (fun q : Option Z × W => q.1.elim (c q.2) fun x => f (x, q.2)) = fun q => c q.2 := by
      funext ⟨o, w⟩; cases o with
      | none => rfl
      | some z => exact h.elim z
    rw [e]; exact hc.comp measurable_snd
  have h1 : Measurable fun o : Option Z => o.elim z id := S04J0.measurable_elim z measurable_id
  have h2 : Measurable fun o : Option Z => o.elim False fun _ => True := S04J0.measurable_elim False measurable_const
  have h3 : MeasurableSet {q : Option Z × W | q.1.elim False fun _ => True} := measurableSet_setOfPred.2 (h2.comp measurable_fst)
  have e : (fun q : Option Z × W => q.1.elim (c q.2) fun x => f (x, q.2)) =
      fun q => if q.1.elim False (fun _ => True) then f (q.1.elim z id, q.2) else c q.2 := by
    funext ⟨o, y⟩
    cases o <;> simp
  rw [e]
  exact Measurable.ite h3 (hf.comp ((h1.comp measurable_fst).prodMk measurable_snd)) (hc.comp measurable_snd)

theorem meas_elim {Ω W : Type} [MeasurableSpace Ω] [MeasurableSpace W] {Z : Type} [MeasurableSpace Z] {o : Ω → Option Z} (ho : Measurable o) {c : Ω → W}
    (hc : Measurable c) {f : Z × Ω → W} (hf : Measurable f) : Measurable fun ω => (o ω).elim (c ω) fun x => f (x, ω) :=
  (measurable_elim₂ hc hf).comp (ho.prodMk measurable_id)

variable (hℓ : Measurable ℓ)
include hℓ

theorem measurable_big : Measurable fun q : RawChain X × ℝ≥0∞ => big ℓ q.1 q.2 := by
  refine Measurable.tsum fun n => ?_
  refine meas_elim (f := fun x : (ℝ × X) × (RawChain X × ℝ≥0∞) => if x.2.2 < ℓ x.1.2 then (1 : ℝ≥0∞) else 0)
    ((measurable_pi_apply n).comp measurable_fst) measurable_const ?_
  exact Measurable.ite (measurableSet_lt measurable_snd.snd (hℓ.comp measurable_fst.snd)) measurable_const measurable_const

theorem measurable_before : Measurable fun q : RawChain X × ℝ => before ℓ q.1 q.2 := by
  refine Measurable.tsum fun n => ?_
  refine meas_elim (f := fun x : (ℝ × X) × (RawChain X × ℝ) => if x.1.1 < x.2.2 then ℓ x.1.2 else (0 : ℝ≥0∞))
    ((measurable_pi_apply n).comp measurable_fst) measurable_const ?_
  exact Measurable.ite (measurableSet_lt measurable_fst.fst measurable_snd.snd) (hℓ.comp measurable_fst.snd) measurable_const

theorem measurableSet_at (k n : ℕ) : MeasurableSet {r : RawChain X | At ℓ r k n} := by
  refine measurableSet_setOfPred.2 (meas_elim (f := fun x : (ℝ × X) × RawChain X => big ℓ x.2 (ℓ x.1.2) = k) (measurable_pi_apply n)
    measurable_const (measurableSet_setOfPred.1 ?_))
  exact measurableSet_eq_fun ((measurable_big hℓ).comp (measurable_snd.prodMk (hℓ.comp measurable_fst.snd))) measurable_const

/-- The rank `k` belongs to `n` only. -/
theorem measurableSet_only (k n : ℕ) : MeasurableSet {r : RawChain X | At ℓ r k n ∧ ∀ m, At ℓ r k m → m = n} := by
  refine (measurableSet_at hℓ k n).inter (?_ : MeasurableSet {r : RawChain X | ∀ m, At ℓ r k m → m = n})
  have e : {r : RawChain X | ∀ m, At ℓ r k m → m = n} = ⋂ m, ⋂ _ : m ≠ n, {r | At ℓ r k m}ᶜ := by
    ext r; simp only [mem_ofPred_eq, mem_iInter, mem_compl_iff]
    exact ⟨fun h m hm h1 => hm (h m h1), fun h m h1 => by_contra fun hm => h m hm h1⟩
  rw [e]
  exact MeasurableSet.iInter fun m => MeasurableSet.iInter fun _ => (measurableSet_at hℓ k m).compl

omit [MeasurableSpace X] hℓ in
/-- A function on a countable measurable partition. -/
theorem measurable_glue {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] {A : ℕ → Set Ω} (hA : ∀ n, MeasurableSet (A n)) {f : ℕ → Ω → Z}
    (hf : ∀ n, Measurable (f n)) {g u : Ω → Z} (hg : Measurable g) (h1 : ∀ n, ∀ ω ∈ A n, u ω = f n ω) (h0 : ∀ ω, (∀ n, ω ∉ A n) → u ω = g ω) :
    Measurable u := fun B hB => by
  have e : u ⁻¹' B = (⋃ n, A n ∩ f n ⁻¹' B) ∪ ((⋂ n, (A n)ᶜ) ∩ g ⁻¹' B) := by
    ext ω
    simp only [mem_preimage, mem_union, mem_iUnion, mem_inter_iff, mem_iInter, mem_compl_iff]
    constructor
    · intro h
      by_cases H : ∃ n, ω ∈ A n
      · obtain ⟨n, hn⟩ := H
        exact Or.inl ⟨n, hn, h1 n ω hn ▸ h⟩
      · exact Or.inr ⟨fun n hn => H ⟨n, hn⟩, h0 ω (fun n hn => H ⟨n, hn⟩) ▸ h⟩
    · rintro (⟨n, hn, h⟩ | ⟨hn, h⟩)
      · rw [h1 n ω hn]; exact h
      · rw [h0 ω hn]; exact h
  rw [e]
  exact (MeasurableSet.iUnion fun n => (hA n).inter (hf n hB)).union ((MeasurableSet.iInter fun n => (hA n).compl).inter (hg hB))

theorem measurable_cl : Measurable (cl ℓ) := by
  refine measurable_pi_iff.2 fun k => ?_
  refine measurable_glue (A := fun n => {r : RawChain X | At ℓ r k n ∧ ∀ m, At ℓ r k m → m = n}) (measurableSet_only hℓ k)
    (f := fun n r => (r n).elim none fun p => some ((before ℓ r p.1).toReal, p.2)) (fun n => ?_) (g := fun _ => none) measurable_const
    (fun n r hr => ?_) fun r hr => ?_
  · refine meas_elim (f := fun x : (ℝ × X) × RawChain X => some ((before ℓ x.2 x.1.1).toReal, x.1.2)) (measurable_pi_apply n) measurable_const ?_
    exact measurable_some.comp ((((measurable_before hℓ).comp (measurable_snd.prodMk measurable_fst.fst)).ennreal_toReal).prodMk measurable_fst.snd)
  · obtain ⟨p, hp, -⟩ := hr.1.ex
    rw [cl_eq hp hr.1 hr.2, hp]; rfl
  · exact cl_none fun ⟨n, h1, h2⟩ => hr n ⟨h1, h2⟩

end Meas

end CriticalFK.P467
