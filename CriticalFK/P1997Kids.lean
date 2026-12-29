import CriticalFK.P1997Labels

/-! P1997: a child which is cut off after the stop, seen from two callers which are the same from there on. Its labels are numbered in the lists of the two stopped callers; the names below agree. Deterministic. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1997
open I01 P701 P598 P1996

theorem none_some (f g : S12.PrimaryNode → S12.PrimaryNode) (w : S12.PrimaryNode) : (named (.inl ())).map id f ≠ (named (.inr w)).map id g := by
  unfold named
  rw [Sum.map_inl, Sum.map_inl, Sum.map_inr, Sum.map_inr]
  exact Sum.inl_ne_inr

theorem named_inl (f : S12.PrimaryNode → S12.PrimaryNode) : (named (.inl ())).map id f = .inl () := by
  unfold named
  rw [Sum.map_inl, Sum.map_inl]

theorem zero_root {v : SurfaceInput} {d e : S12.Address} {c : S12.PrimaryNode} (h : nodeAt v d = some c) (hz : Zero (treeBelow d v.1) e) : sourceOf c = 0 := by
  have h1 := hz 0 (Nat.zero_le _)
  rw [List.take_zero, tree_some (w := c) (by rw [below_nil]; exact h)] at h1
  exact h1

theorem mode_old {c : S12.PrimaryNode} (h : sourceOf c = 0) : modeOf c = (false,signOf c,c.2.2.2.2.2.2.2.1,c.2.2.2.2.2.2.2.2) := by
  unfold modeOf; rw [ite_eq_right (not_not.2 h)]

/-- What the equality of the normalized trees says at one address. -/
theorem names_of {m m' : EntryMode} {T T' : S12.PrimaryInput} (ht : normalTree m T = normalTree m' T') (e : S12.Address) :
    (Zero T e ↔ Zero T' e) ∧ (¬ Zero T e → named (T e) = named (T' e)) ∧
    (Zero T e → m.1 = false → m'.1 = false → (named (T e)).map id (relabelNode (transmitted m.2.2.1)) = (named (T' e)).map id (relabelNode (transmitted m'.2.2.1))) := by
  have hZ : Zero T e ↔ Zero T' e := Zero.congr (fun e => by rw [← normal_source m, ht, normal_source]) e
  have hn := congrArg named (congrFun ht e)
  rw [normal_named, normal_named] at hn
  refine ⟨hZ, fun h => ?_, fun h h1 h2 => ?_⟩
  · rwa [ite_eq_right fun q => h q.2, ite_eq_right fun q => h (hZ.2 q.2)] at hn
  · rwa [ite_eq_left ⟨h1, h⟩, ite_eq_left ⟨h2, hZ.1 h⟩] at hn

section
variable {v v' : SurfaceInput} (hv : Tidy v) (hv' : Tidy v') {a a' : S12.Address} {s s' : ℝ≥0} {p p' : S12.PrimaryNode} (hp : nodeAt v a = some p) (hp' : nodeAt v' a' = some p')
  (hs : ∀ (k : Fin 2) (u : ℝ≥0), ((s + u : ℝ≥0) : ℝ≥0∞) < lifeOf p → sideOf p k (s + u) = sideOf p' k (s' + u)) (hk : ∀ k, kept p s k = kept p' s' k)

include hv hv' hp hp' hs hk in
/-- **Names below a child**, with the labels numbered by the lists of the stopped parents. -/
theorem kid_names {i i' : ℕ} {k : Fin 2} {u : ℝ≥0} (hu : 0 < u) (hb : BornAt v a i k (s + u)) (hb' : BornAt v' a' i' k (s' + u)) (hc : SameChild .marks v (kid a i) v' (kid a' i')) (e : S12.Address) :
    (Zero (treeBelow (kid a i) v.1) e ↔ Zero (treeBelow (kid a' i') v'.1) e) ∧
    (¬ Zero (treeBelow (kid a i) v.1) e → named (treeBelow (kid a i) v.1 e) = named (treeBelow (kid a' i') v'.1 e)) ∧
    (Zero (treeBelow (kid a i) v.1) e → (named (treeBelow (kid a i) v.1 e)).map id (relabelNode (left p s)) = (named (treeBelow (kid a' i') v'.1 e)).map id (relabelNode (left p' s'))) := by
  obtain ⟨c, c', hc1, hc2, hm, ht, -⟩ := hc
  obtain ⟨hZ, h1, h2⟩ := names_of ht e
  refine ⟨hZ, h1, fun h => ?_⟩
  have z1 : sourceOf c = 0 := zero_root hc1 h
  have z2 : sourceOf c' = 0 := zero_root hc2 (hZ.1 h)
  have hn := h2 h (by rw [mode_old z1]) (by rw [mode_old z2])
  rw [show (modeOf c).2.2.1 = c.2.2.2.2.2.2.2.1 by rw [mode_old z1], show (modeOf c').2.2.1 = c'.2.2.2.2.2.2.2.1 by rw [mode_old z2]] at hn
  clear h1 h2 ht hm
  cases e1 : nodeAt v (below' (kid a i) e) with
  | none =>
    cases e2 : nodeAt v' (below' (kid a' i') e) with
    | none => rw [tree_none e1, tree_none e2, named_inl, named_inl]
    | some w' => rw [tree_none e1, tree_some e2] at hn; exact absurd hn (none_some _ _ _)
  | some w =>
    cases e2 : nodeAt v' (below' (kid a' i') e) with
    | none => rw [tree_some e1, tree_none e2] at hn; exact absurd hn.symm (none_some _ _ _)
    | some w' =>
      rw [tree_some e1, tree_some e2] at hn ⊢
      have f1 := (hv.form _ _ e1).1
      have f2 := (hv'.form _ _ e2).1
      obtain ⟨g1, g2, g3, g4, -⟩ := (pulled_iff w w').1 hn
      rw [show w.2.2.2.2.2.2.2.1 = (ordered (labelOf w)).1 from congrArg Prod.fst f1, show w'.2.2.2.2.2.2.2.1 = (ordered (labelOf w')).1 from congrArg Prod.fst f2] at g4
      -- the labels of the two children among those of the parents
      have q1 (j : ℕ) := hv.passes a i k _ p c hp hc1 hb z1 j
      have q2 (j : ℕ) := hv'.passes a' i' k _ p' c' hp' hc2 hb' z2 j
      obtain ⟨p1, p2⟩ := pull_eq (label_below hk hu q1 q2 (label_key hp hs hk hb q1 q2)
        (fun j hr => label_one hv e1 fun h' => hr (label_up hv (kid_ne _ _) hc1 e w e1 h h'))
        (fun j hr => label_one hv' e2 fun h' => hr (label_up hv' (kid_ne _ _) hc2 e w' e2 (hZ.1 h) h')) g4)
      refine (pulled_iff w w').2 ⟨g1, g2, g3, ?_, ?_⟩
      · rw [show w.2.2.2.2.2.2.2.1 = (ordered (labelOf w)).1 from congrArg Prod.fst f1, show w'.2.2.2.2.2.2.2.1 = (ordered (labelOf w')).1 from congrArg Prod.fst f2, p1]
      · rw [show w.2.2.2.2.2.2.2.2 = (ordered (labelOf w)).2 from congrArg Prod.snd f1, show w'.2.2.2.2.2.2.2.2 = (ordered (labelOf w')).2 from congrArg Prod.snd f2, p2]
end

end CriticalFK.P1997
