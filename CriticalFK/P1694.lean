import CriticalFK.P1694Labels
import CriticalFK.P1694Area
import CriticalFK.P1694Kids

/-! Each run is followed alone, along the ultrafilter V; route,
area, children and labels of an entry are explicit formulas in the tree t, the address a, the time θ of the stop and the set `After` of the later children.
Two runs have the same θ (`time_eq`) and the same later children (`after_iff`), so the formulas agree. -/
noncomputable section
open Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1694
open S08 I01 P1153 P1159 P1163 P560 P1696

theorem side_ext {w w' : S12.SidePath} (h : ∀ u, w u = w' u) : w = w' := by
  cases w; cases w'; congr; exact funext h

/-- Births of the entry. -/
theorem tree_ext {X X' : S12.PrimaryInput} (h0 : X [] = X' []) (h : ∀ r, subtree [r] X = subtree [r] X')
    (hb : ∀ l v, X l = .inr v → v.1 = Encodable.encode l) (hb' : ∀ l v, X' l = .inr v → v.1 = Encodable.encode l) : X = X' := by
  have key : ∀ {X : S12.PrimaryInput}, (∀ l v, X l = .inr v → v.1 = Encodable.encode l) → ∀ l n, rekey (Encodable.encode l) (rekey n (X l)) = X l := by
    intro X hb l n
    cases he : X l with
    | inl u => rfl
    | inr v => exact congrArg Sum.inr (Prod.ext (hb l v he).symm rfl)
  funext l
  cases l with
  | nil => exact h0
  | cons r l =>
    have h1 := congrArg (rekey (Encodable.encode (r :: l))) (congrFun (h r) l)
    simp only [subtree, below, List.cons_ne_nil, ite_false, List.singleton_append] at h1
    rwa [key hb, key hb'] at h1

theorem entry_births {c P x m t C} (h : Run c P x m t C) (b ι l v) (hv : C.2.2 b ι l = .inr v) : v.1 = Encodable.encode l := by
  let φ : Unit ⊕ S12.PrimaryNode → ℕ := Sum.elim (fun _ => Encodable.encode l) (fun v => v.1)
  have hφ : Continuous φ := continuous_const.sumElim continuous_fst
  have h1 := (hφ.tendsto _).comp ((tendsto_pi_nhds.1 (entry_lim h b ι)) l)
  rw [hv] at h1
  refine tendsto_nhds_unique h1 (tendsto_const_nhds.congr fun j => ?_)
  simp only [Function.comp]
  cases cutEntry c (x j) (P j) (m j) b ι with
  | none => rfl
  | some d =>
    simp only [Option.map_some, Option.getD_some, callerTree]
    cases descendCaller (x j).2.1 d l <;> rfl

/-- **`P560.Gap5` with the two clauses `full` and `alive`**. No hypotheses. -/
theorem Repaired_of : CriticalFK.P1694.Repaired := by
  intro _ c _ P x m P' x' m' t C C' hp r r' hC b ι hb
  obtain ⟨i, e, s, hreq, hread⟩ := read_both (r.real 0) hb
  have hn : e ∈ names c := P1578.names_of (List.mem_of_getElem? hreq) rfl .refl
  obtain ⟨a, v, hv, hs, hs'⟩ := common r r' hn
  have K : Ctx c P x m t C i e s a v := ⟨r, hp, hreq, hv, hs⟩
  have K' : Ctx c P' x' m' t C' i e s a v := ⟨r', hp, hreq, hv, hs'⟩
  by_cases hf : s = .start ∧ sourceOf (t a) ≠ 0
  · obtain ⟨q1, q2⟩ := fresh_entry K (fun x P m => (hread x P m).1) (fun x P m => (hread x P m).2) hf.1 hf.2
    obtain ⟨q1', q2'⟩ := fresh_entry K' (fun x P m => (hread x P m).1) (fun x P m => (hread x P m).2) hf.1 hf.2
    exact ⟨q1.trans q1'.symm, q2.trans q2'.symm⟩
  obtain ⟨θ, S⟩ := site_of K hb (fun x P m => (hread x P m).1) hf
  obtain ⟨θ', S'⟩ := site_of K' hb (fun x P m => (hread x P m).1) hf
  obtain rfl := time_eq K K' hC S.early S'.early S.time S'.time
  have hA : After c P x m e s a = After c P' x' m' e s a := funext fun k => propext (after_iff K K' hC k)
  obtain ⟨w, hw, -⟩ := S.root
  obtain ⟨w', hw', -⟩ := S'.root
  have p1 := route S hw
  have p2 := route S' hw'
  have hpath : path w = path w' := side_ext fun u => (p1 u).trans (p2 u).symm
  have halive : ∀ i, 0 < path v θ i := fun i => (hp.alive a v hv θ (by
    rw [← ENNReal.ofReal_coe_nnreal]
    exact (ENNReal.ofReal_lt_iff_lt_toReal θ.2 K.good.life_top).2 S.early) i).1
  have hu : 0 < path w 0 0 + path w 0 1 := by rw [p1 0, add_zero]; exact add_pos (halive 0) (halive 1)
  have hu' : 0 < path w' 0 0 + path w' 0 1 := hpath ▸ hu
  obtain ⟨l1, l2⟩ := S.labels hw hu
  obtain ⟨l1', l2'⟩ := S'.labels hw' hu'
  have hlab : w.2.2.2.2.2.2.2 = w'.2.2.2.2.2.2.2 := Prod.ext (funext fun j => by rw [l1, l1', hA, hpath]) (funext fun q => by rw [l2, l2', hA, hpath])
  obtain ⟨a1, a2, a3, a4, a5⟩ := S.head hw
  obtain ⟨b1, b2, b3, b4, b5⟩ := S'.head hw'
  have harea : w.2.2.2.2.2.1 = w'.2.2.2.2.2.1 := by
    have q1 := area S hw
    have q2 := area S' hw'
    rw [hA] at q1
    exact q1.trans q2.symm
  have hroot : w = w' := Prod.ext (a1.trans b1.symm) (Prod.ext (a2.trans b2.symm) (Prod.ext (a3.trans b3.symm) (Prod.ext (a4.trans b4.symm)
    (Prod.ext (a5.trans b5.symm) (Prod.ext harea (Prod.ext hpath hlab))))))
  refine ⟨?_, tree_ext (by rw [hw, hw', hroot]) (fun r => by rw [kids S, kids S', hA]) (entry_births S.ctx.run b ι) (entry_births S'.ctx.run b ι)⟩
  rw [S.mode (fun x P m => (hread x P m).2) hw, S'.mode (fun x P m => (hread x P m).2) hw', hroot]

/-- The link to the old text: `P560.Gap5` follows as soon as fine trees have the two clauses. The hypothesis is NOT proved here; it is `fun _ h =>
⟨h.extra.labels.full, h.extra.alive⟩` when the two fields are in `P560Runs.lean`. -/
theorem Gap5_of_clauses (h : ∀ t, P560.Fine t → Proper t) : CriticalFK.P560.Gap5 :=
  fun h1 c hc P x m P' x' m' t C C' r r' e => Repaired_of h1 c hc P x m P' x' m' t C C' (h t r.fine) r r' e

end CriticalFK.P1694
#print axioms CriticalFK.P1694.Repaired_of
#print axioms CriticalFK.P1694.Gap5_of_clauses
