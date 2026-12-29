import CriticalFK.P1972Defs

/-! P1972: the correspondence of two maps whose cuts have the same disks, side tapes and runs. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1972
open I01 S03 S08 S48 P656 P659

variable {x y : PalmSample}

section descend
variable {S : Across x.2.1 y.2.1} {d : Cl x} {e : Cl y}

theorem Keyed.of (h : CallerRel S false d e) (hp : 0 < d.disk.filling.1) : Keyed S d.disk.key e.disk.key :=
  ⟨d.disk, e.disk, hp, h.disks, by simpa using h.blue, rfl, rfl⟩

theorem trace_step (h : List.Forall₂ (EventRel S false) (callerTrace x.2.1 d) (callerTrace y.2.1 e)) (j : ℕ) :
    ((callerTrace y.2.1 e)[j]?).map (·.step) = ((callerTrace x.2.1 d)[j]?).map (·.step) := by
  have := forall₂_get h j
  generalize (callerTrace x.2.1 d)[j]? = o at this ⊢
  generalize (callerTrace y.2.1 e)[j]? = o' at this ⊢
  cases this with
  | none => rfl
  | some h => exact congrArg some h.1.symm

theorem Pal.detached (hM : Marked S false) (h : Pal S d e) {a b} (ha : a ∈ callerTrace x.2.1 d) (hb : b ∈ callerTrace y.2.1 e)
    (he : EventRel S false a b) : Pal S (detachedCaller x.2.1 d a) (detachedCaller y.2.1 e b) := by
  have hp : 0 < d.disk.filling.1 := by
    by_contra h0
    rw [caller_trace_zero h.valid (by omega)] at ha; simp at ha
  have hr := detached_related hM h.rel hp he
  have hv := child_valid h.valid (P1596.detached_mem ha)
  have hv' := child_valid h.valid' (P1596.detached_mem hb)
  refine ⟨hr, hv, hv', detached_located h.loc ha, detached_located h.loc' hb, fun h0 => ?_, fun h0 => ?_⟩
  · have hf := hr.fresh
    have c1 : ∀ {z : PalmSample} (d : Cl z) (a), (detachedCaller z.2.1 d a).poolKey =
        if (detachedCaller z.2.1 d a).fresh = true then (detachedCaller z.2.1 d a).disk.key else d.poolKey := by
      intro z d a
      unfold detachedCaller
      cases a.step
      · dsimp only; split_ifs <;> simp_all [freshCaller]
      · simp [freshCaller]
    rw [c1, c1, hf]
    split_ifs
    · exact .of hr h0
    · exact h.pool hp
  · exact (hM.seeds _ _ hr.disks hr.blue h0).1

theorem descend_pal (hM : Marked S false) (hb : palmBlue y = palmBlue x) (a : S12.Address) :
    ∀ {d : Cl x} {e : Cl y}, Pal S d e → Option.Rel (Pal S) (descendMosaicCaller x d a) (descendMosaicCaller y e a) := by
  induction a with
  | nil => exact fun h => .some h
  | cons i a ih =>
    intro d e h
    have ht := h.rel.trace h.valid h.valid' h.loc h.loc'
    unfold descendMosaicCaller
    cases Encodable.decode (α := Bool × ℚ × ℕ) i with
    | none => exact .none
    | some q =>
      obtain ⟨face, cutoff, rank⟩ := q
      simp only [Option.bind_eq_bind, Option.bind_some]
      split_ifs with h0
      · exact .none
      · simp only [trace_step ht, hb, ht.length_eq.symm]
        cases (List.filter _ (List.range (callerTrace x.2.1 d).length))[rank]? with
        | none => exact .none
        | some j =>
          simp only [Option.bind_some]
          have h1 := forall₂_get ht j
          cases h2 : (callerTrace x.2.1 d)[j]? with
          | none =>
            rw [h2] at h1
            cases h3 : (callerTrace y.2.1 e)[j]? with
            | none => exact .none
            | some b => rw [h3] at h1; cases h1
          | some a' =>
            rw [h2] at h1
            cases h3 : (callerTrace y.2.1 e)[j]? with
            | none => rw [h3] at h1; cases h1
            | some b' =>
              rw [h3] at h1
              cases h1 with
              | some h1 => exact ih (h.detached hM (List.mem_of_getElem? h2) (List.mem_of_getElem? h3) h1)
end descend

/-- A larger relation with the same names. -/
theorem DiskRel.weak {S W : Across x.2.1 y.2.1} (h : ∀ a b, S.rel a b → W.rel a b) {D : Dk x} {E : Dk y}
    (hD : DiskRel S.rel D E) : DiskRel W.rel D E := ⟨hD.choose, fun a => h _ _ (hD.choose_spec a)⟩

theorem Pal.weak {S W : Across x.2.1 y.2.1} (h : ∀ a b, S.rel a b → W.rel a b) (hn : W.names = S.names) {d : Cl x} {e : Cl y}
    (hd : Pal S d e) : Pal W d e := by
  obtain ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8⟩, h9, h10, h11, h12, h13, h14⟩ := hd
  refine ⟨⟨DiskRel.weak h h1, h2, h3, h4, h5, hn ▸ h6, hn ▸ h7, h8⟩, h9, h10, h11, h12, fun h0 => ?_, h14⟩
  obtain ⟨D, E, g1, g2, g3⟩ := h13 h0
  exact ⟨D, E, g1, DiskRel.weak h g2, g3⟩

end CriticalFK.P1972
