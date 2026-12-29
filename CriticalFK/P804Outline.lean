import CriticalFK.P804Loops
import CriticalFK.P657Plan

/-! P804: assembly from the dart geometry of the finite trace. -/
noncomputable section
open scoped Classical
namespace CriticalFK.P804
open I01 S03 S08 S48 ST1 P490 P656 P659 P657

theorem sideData_separate {n : ℕ+} {M : Decorated n} {D E : EmbeddedDisk M}
    (A : SideData D) (B : SideData E)
    (hsep : ∀ a b, D.dart a ≠ E.dart b) {q r v : SeedKey}
    (hq : localKeys A.loopsMap A.births q = some v)
    (hr : localKeys B.loopsMap B.births r = some v) : False := by
  apply localKeys_separate ?_ ?_ hq hr
  · intro i j v hi hj
    obtain ⟨a,t,u,_,_,hu,he⟩ := translatedLoop_some hi
    obtain ⟨b,t',u',_,_,hu',he'⟩ := translatedLoop_some hj
    obtain ⟨a',ha'⟩ := located_whole A.located hu (he.trans he'.symm)
    exact hsep a' b (ha'.trans hu'.symm)
  · intro a b v ha hb
    apply birthMap_separate (φ := A.names) (ψ := B.names) ?_ ha hb
    rintro i ⟨d,rfl⟩ j ⟨d',rfl⟩ he
    rw [A.number,B.number] at he
    exact hsep d d' (sideNumber_injective he)

theorem birth_avoids {n : ℕ+} {M : Decorated n} {D R : EmbeddedDisk M}
    (A : SideData D) (hp : 0 < R.filling.1)
    (hmiss : ∃ i ∈ R.boundary, ∀ a, sideNumber (D.dart a) ≠ i)
    (a : List ℕ) : A.births a ≠ some R.key := by
  intro ha
  obtain ⟨i,hi,hmiss⟩ := hmiss
  obtain ⟨c,l,_,_,_,_,hl,he⟩ := birthMap_some ha
  simp only [EmbeddedDisk.key,Nat.ne_of_gt hp,ite_false] at he
  have he' : R.boundary.mergeSort (· ≤ ·) = sortedImage A.names l := by
    exact (List.cons.inj (List.cons.inj he).2).2
  have hm : i ∈ sortedImage A.names l := by
    rw [← he']
    exact (List.mergeSort_perm _ _).mem_iff.mpr hi
  obtain ⟨j,hj,hij⟩ := List.mem_map.mp ((List.mergeSort_perm _ _).mem_iff.mp hm)
  obtain ⟨b,hb⟩ := hl j hj
  rw [← hb,A.number] at hij
  exact hmiss b hij

theorem localKeys_avoids {n : ℕ+} {M : Decorated n} {D R : EmbeddedDisk M}
    (A : SideData D) (hp : 0 < R.filling.1)
    (hmiss : ∃ i ∈ R.boundary, ∀ a, sideNumber (D.dart a) ≠ i)
    (q : SeedKey) (c : Fin 6) (j : ℕ) (hc : c = 1 ∨ c = 2) :
    localKeys A.loopsMap A.births q ≠ some (c,R.key,j) := by
  intro hq
  rcases localKeys_cases hq with ⟨i,j',_,he,_⟩ | ⟨c',a,b,j',_,_,he,hb⟩
  · have he' := congrArg (fun q : SeedKey => q.1.val) he
    rcases hc with rfl | rfl <;> norm_num at he'
  · have he' := congrArg (fun q : SeedKey => q.2.1) he
    change R.key = b at he'
    rw [← he'] at hb
    exact birth_avoids A hp hmiss a hb

/-- The remaining trace invariant is only about dart images: different positive
children are disjoint, and each omits an occurrence on the original boundary.
Its proof is an induction using the sum injections of each certified surgery. -/
def TraceGeometry : Prop :=
  ∀ (D : Filling), 2 ≤ D.1 → ∀ u w, ValidWindow D.1 w →
    ∀ J, joinedDisk D.2 = some J →
      (∀ e f : TraceChild J u w, e ≠ f → ∀ a b,
        e.val.2.child.dart a ≠ f.val.2.child.dart b) ∧
      (∀ e : TraceChild J u w, ∃ i ∈ J.interior.boundary,
        ∀ a, sideNumber (e.val.2.child.dart a) ≠ i)

theorem Gap7_from (htrace : TraceGeometry) : P657.Gap7 := by
  intro D hp u w hw J hJ
  obtain ⟨J',hJ',hE⟩ := joinedDisk_spec D.2 (P481.CapSphere_of D (by omega)).1
  have heq : J' = J := Option.some.inj (hJ'.symm.trans hJ)
  subst J'
  have hstart : (startCaller J u w).disk = J.interior := by cases w <;> rfl
  have hl : Located (startCaller J u w).disk := hstart.symm ▸ cap_located hE
  have hc (e : TraceChild J u w) :
      ∃ A : SideData e.val.2.child, joinedDisk e.val.2.child.filling.2 = some A.cap :=
    located_cap (caller_trace_located hl (List.mem_of_getElem? e.property.1)).1
      (trace_child_injective _ (List.mem_of_getElem? e.property.1)) e.property.2
  choose A hA using hc
  obtain ⟨hsep,hmiss⟩ := htrace D hp u w hw J hJ
  refine ⟨A,hA,?_,?_⟩
  · intro e f q r v hq hr
    by_cases hef : e = f
    · subst f
      exact ⟨rfl,localKeys_injective (fun _ _ _ => (A e).loops_injective)
        (fun _ _ _ => (A e).births_injective) hq hr⟩
    · exact (sideData_separate (A e) (A f) (hsep e f hef) hq hr).elim
  · intro e q c j hc
    exact localKeys_avoids (A e) (by change 0 < D.1; omega) (hmiss e) q c j hc

end CriticalFK.P804

#print axioms CriticalFK.P804.Gap7_from
