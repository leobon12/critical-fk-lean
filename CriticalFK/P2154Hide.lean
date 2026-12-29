import CriticalFK.P2154Play

/-! P2154. The entered steps, the sizes, the targets and the lists of the two maps are the same (`P1984Good`, `P1984Hide`). -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2154
open I01 S08 S03 P799 P873 P872 P865 P1893 P1984
open P1302 (callers childStep readsTarget entered stopStep last_le_stop address_caller jump_facts)
open P1598 (rq pc Item birth_data caller_unique pc_mem pc_get pc_request mem_pc restOf termDisk code_rest state_exists start_pointed)
open P1980 (mapF lab)
open P1921 (ent Kin trace_eq kin_fresh kin_detached disk_inj)
open P2119 (Good seen)

variable {N : ℕ} {c : FiniteChartCode} {P : ℝ} {m : MosaicMarks} {x y : PalmSample} {a a' b : S12.Address}

variable {R : List ℕ} {I : S12.Address → ℕ → Item} {Z : S12.Address → Filling}

namespace Game
variable (G : Game c N P m x y R I Z)
include G

theorem entered_eq (a : S12.Address) : entered c y a = entered c x a := by
  unfold P1302.entered
  refine List.filterMap_congr fun b hb => ?_
  split_ifs with h
  · exact G.born hb h.1 h.2.1
  · rfl

theorem size (ha : a ∈ callers c) {d d'} (hd : mosaicCaller x a = some d) (hd' : mosaicCaller y a = some d') : d'.disk.filling.1 = d.disk.filling.1 := by
  obtain ⟨φ, hφ⟩ := G.kin.perm
  have := congrArg List.length (G.kin.img hφ ha hd hd').rim
  rwa [List.length_map, P656.boundary_length, P656.boundary_length] at this

/-- Every caller of the chart finds an allowed target in y, also the kept ones. -/
theorem aimed (F : P1920.Aimed (trim c x) y) : P1920.Aimed c y := by
  intro a ha d' hd' h
  by_cases hk : a ∈ callers (trim c x)
  · exact F a hk d' hd' h
  · have hk' : Kept c x a := by
      by_contra h'; exact hk ((trim_callers G.whole).2 ⟨ha, h'⟩)
    have hu : Uses c x a := .inr hk'.2.2.2
    obtain ⟨d, hd⟩ := P2119.caller_some G.whole ha
    obtain ⟨φ, hφ⟩ := G.kin.perm
    have J := G.kin.img hφ ha hd hd'
    rw [G.kin.index ha hu]
    refine G.aim a ha d hd ?_
    obtain ⟨t, h1, h2⟩ := h
    rw [J.elig] at h1
    obtain ⟨u, hu', rfl⟩ := List.mem_map.1 h1
    refine ⟨u, hu', fun h3 => h2 ?_⟩
    rw [J.active hu hd (G.kin.full a ha d hd), h3]

theorem birth_kept (ha : a ∈ callers c) (h : poolBirth x a = a) : a ∈ callers (trim c x) :=
  (trim_callers G.whole).2 ⟨ha, fun hk => hk.2.2.2 h⟩

theorem ent_y (ha : a ∈ callers c) (h : poolBirth x a = a) {j : ℕ} (hj : j < seen c N x a) : ent y a j = ent x a j := by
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
    obtain ⟨d, hd⟩ := P2119.caller_some G.whole ha
    obtain ⟨d', hd'⟩ := (caller G) ha
    have hs := G.size ha hd hd'
    obtain ⟨D, b, rfl⟩ := P1920.fresh_form hd ((fresh_birth G.bx hd).2 h)
    obtain ⟨D', b', rfl⟩ := P1920.fresh_form hd' ((fresh_birth (G.blue ▸ G.bx) hd').2 ((G.kin.birth ha).trans h))
    unfold P1751.rimLen
    rw [hd, hd']
    change (D'.boundary.rotate _).length = (D.boundary.rotate _).length
    rw [List.length_rotate, List.length_rotate, P656.boundary_length, P656.boundary_length]
    exact hs
  · exact .inr h

theorem len_y (b : S12.Address) : seen c N y b = seen c N x b := by
  unfold P2119.seen H22.poolLen
  congr 2
  refine List.filterMap_congr fun a ha => ?_
  rw [G.kin.birth ha]
  split_ifs with h
  · rw [G.kin.index ha (h.2.imp_right fun h1 h2 => h1 (h2.symm.trans h.1))]
  · rfl

omit G in
theorem pool_ent {z : PalmSample} (h : poolBirth z b = b) :
    P2119.pool c N z b = some (P1751.rimLen z b, (List.range (seen c N z b)).map (ent z b)) := by
  unfold P2119.pool; rw [ite_eq_left h]; rfl

theorem pool_y (ha : a ∈ callers c) : P2119.pool c N y a = P2119.pool c N x a := by
  by_cases h : poolBirth x a = a
  · rw [pool_ent h, pool_ent ((G.kin.birth ha).trans h), G.len_y, (G.rim_y ha).resolve_right (not_not.2 h)]
    congr 2
    exact List.map_congr_left fun j hj => G.ent_y ha h (List.mem_range.1 hj)
  · unfold P2119.pool
    rw [ite_eq_right h, ite_eq_right (fun h' => h ((G.kin.birth ha).symm.trans h'))]

end Game

end CriticalFK.P2154
