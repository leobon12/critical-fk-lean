import CriticalFK.P1984Good
import CriticalFK.P1921Back

/-! P1984: the lists of the births, the marks and the hidden data are the same in both maps. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1984
open I01 S08 S03 P799 P873 P872 P865 P1893
open P1302 (callers childStep readsTarget entered stopStep)
open P1598 (rq pc Item)
open P1921 (ent)

variable {c : FiniteChartCode} {P : ℝ} {m : MosaicMarks} {x y : PalmSample} {a a' b : S12.Address} {R : List ℕ} {I : S12.Address → ℕ → Item}
  {Z : S12.Address → Filling}

namespace Game
variable (G : Game c P m x y R I Z) (K : Keep c P m x R I)
include G

theorem birth_kept (ha : a ∈ callers c) (h : poolBirth x a = a) : a ∈ callers (trim c x) :=
  (trim_callers G.whole).2 ⟨ha, fun hk => hk.2.2.2 h⟩

theorem ent_y (ha : a ∈ callers c) (h : poolBirth x a = a) {j : ℕ} (hj : j < H22.poolLen c x a) : ent y a j = ent x a j := by
  obtain ⟨d', hd', -, -, hf, -, hs, -⟩ := G.plays.2 a (G.birth_kept ha h)
  have hs := hs (hf.2 h)
  rw [print_list h, List.length_map, List.length_range] at hs
  have h2 := congrArg (·[j]?) hs
  unfold P1920.slotsOf at h2
  rw [List.getElem?_map, List.getElem?_map, List.getElem?_range hj, Option.map_some, Option.map_some] at h2
  rw [← Option.some.inj h2]
  unfold P1921.ent
  rw [hd']; rfl

theorem rim_y (ha : a ∈ callers c) : P1751.rimLen y a = P1751.rimLen x a ∨ poolBirth x a ≠ a := by
  by_cases h : poolBirth x a = a
  · left
    obtain ⟨d, hd⟩ := P1920.caller_some G.whole ha
    obtain ⟨d', hd'⟩ := G.caller ha
    have hs := G.size ha hd hd'
    obtain ⟨D, b, rfl⟩ := P1920.fresh_form hd ((fresh_birth G.bx hd).2 h)
    obtain ⟨D', b', rfl⟩ := P1920.fresh_form hd' ((fresh_birth (G.blue ▸ G.bx) hd').2 ((G.kin.birth ha).trans h))
    unfold P1751.rimLen
    rw [hd, hd']
    change (D'.boundary.rotate _).length = (D.boundary.rotate _).length
    rw [List.length_rotate, List.length_rotate, P656.boundary_length, P656.boundary_length]
    exact hs
  · exact .inr h

theorem len_y (b : S12.Address) : H22.poolLen c y b = H22.poolLen c x b := by
  unfold H22.poolLen
  congr 1
  refine List.filterMap_congr fun a ha => ?_
  rw [G.kin.birth ha]
  split_ifs with h
  · rw [G.kin.index ha (h.2.imp_right fun h1 h2 => h1 (h2.symm.trans h.1))]
  · rfl

theorem pool_y (ha : a ∈ callers c) : H22.pool c y a = H22.pool c x a := by
  by_cases h : poolBirth x a = a
  · rw [P1921.pool_some h, P1921.pool_some ((G.kin.birth ha).trans h), G.len_y, (G.rim_y ha).resolve_right (not_not.2 h)]
    congr 2
    exact List.map_congr_left fun j hj => G.ent_y ha h (List.mem_range.1 hj)
  · unfold H22.pool
    rw [ite_eq_right h, ite_eq_right (fun h' => h ((G.kin.birth ha).symm.trans h'))]

include K in
theorem hide : H22.hidden c P m y = H22.hidden c P m x := Prod.ext (G.layout K) (List.map_congr_left fun _ ha => G.pool_y ha)

theorem mark (b : BirthMark) (hb : b ∈ c.key.marks) : birthMarkValue y b = birthMarkValue x b := by
  obtain ⟨a, ha, hr, h1, h2⟩ := P1598.mark_source G.st.real hb
  obtain ⟨d, hd⟩ := P1920.caller_some G.whole ha
  have g1 := (P1598.birth_data G.st.real ha hd).1
  have g2 := birth_birth G.st ha hd
  obtain ⟨b, n⟩ := b
  dsimp only at h1 h2
  rw [← h1] at g1 g2
  obtain ⟨u, u', hu, hu', -, h3, -⟩ := G.kept (G.birth_kept g1 g2)
  rcases h2 with rfl | ⟨j, h2, rfl⟩
  · simp only [birthMarkValue, hu, hu']
    rw [h3 ((fresh_birth (G.blue ▸ G.bx) hu').2 ((G.kin.birth g1).trans g2))]
  · have h4 := G.ent_y g1 g2 (h1 ▸ P1920.index_lt hr h2)
    unfold P1921.ent at h4
    rw [hu, hu'] at h4
    simp only [birthMarkValue, hu, hu']
    exact congrArg Nat.cast h4

end Game
end CriticalFK.P1984
