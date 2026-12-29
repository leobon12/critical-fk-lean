import CriticalFK.P2169Valid

/-! P2169: **`P2151.Gap1`**, pieces and names. At one good sample all clauses of `P2151.Born` hold from some size on (`born_ev`): the requests and the callers of a list are finitely many, so clause by clause.
Hypotheses: `S48.TreeExists`, `S48.FanTheorem` (good samples, `P1860.fit_ae`, `P2110.busy_ae`). -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2169
open I01 P873 P865 P1995 P598 P1548
open P1302 (callers childStep)
open P2151 (blank Born)
open P1598 (rq pc pc_request)

variable {Ω : Type} [MeasurableSpace Ω] {y : RawSurfaceData Ω} {ω : Ω} {h : ℕ} {u : MosaicMarks} {Λ : List Part}

/-- Finitely many callers. -/
theorem ev_callers {A : S12.Address → ℕ → Prop} (H : ∀ a ∈ callers (blank h), ∀ᶠ j in atTop, A a j) : ∀ᶠ j in atTop, ∀ a ∈ callers (blank h), A a j :=
  ((Filter.eventually_all_finset (callers (blank h)).toFinset).2 fun a ha => H a (List.mem_toFinset.1 ha)).mono fun _ hj a ha => hj a (List.mem_toFinset.2 ha)

theorem born_ev (S : P1860.Fit y ω) (hB : ∀ a, P2110.Busy (P1160.val (y.primary.limit ω) a)) (K : Known (surfaceInput y ω) h u Λ) :
    ∀ᶠ j in atTop, Born (blank h) (y.primary.scale j) u (y.primary.finite j ω) := by
  have hb := births_all S hB
  have rt : ∀ d, d = [] ∨ d = [0] → d ∈ callers (blank h) := fun d hd => by
    obtain ⟨r,h1,-,h2⟩ := K.root hb hd
    exact P1597.mem_callers.2 ⟨r,h1,h2⟩
  have valid := P2111.ev_list (q := mosaicRequests h) (A := fun i r j => (pc (blank h) (y.primary.finite j ω) (y.primary.scale j) u i r).Valid (y.primary.scale j) (rq (blank h)) u) fun i r hr => by
    obtain ⟨P,hP,hR⟩ := K.read i r hr
    exact valid_ev S hB hr (K.bands r (List.mem_of_getElem? hr)) (K.proper P hP) hR
  have live := ev_callers (h := h) (A := fun a j => Live (y.primary.finite j ω) a) fun a ha => by
    obtain ⟨b,hb⟩ := K.caller_name ha
    exact live_ev S hb
  have kid := ev_callers (h := h) (A := fun b j => ∀ a s, b = child a s → ∃ i r, (rq (blank h))[i]? = some r ∧ r.isJump = true ∧ r.address = a ∧
      childStep (y.primary.finite j ω) (child a s) = some (pc (blank h) (y.primary.finite j ω) (y.primary.scale j) u i r).first) fun b hA => by
    by_cases hc : ∃ A s, b = child A s
    swap
    · exact .of_forall fun j a s e => absurd ⟨a,s,e⟩ hc
    obtain ⟨A,s,rfl⟩ := hc
    obtain ⟨a,i,h1,h2,P,hP,hj⟩ := K.has_jump hA
    obtain ⟨n,hn⟩ := K.shown P hP
    obtain ⟨r,f,ε,k,τ,q1,q2,q3,q4,-,q6⟩ := jump_read S hB hj (K.proper P hP) hn
    have e : r.address = A := K.same_name (P1983.address_mem (c := blank h) q1) (P1983.up_mem (.single ⟨s,rfl⟩) hA) q4 h1
    subst e
    filter_upwards [kid_ev S q1 q3 q4 q6 h2] with j hj a' s' e
    have e1 : r.address = a' := by rw [← P1596.child_drop r.address s, e, P1596.child_drop]
    subst e1
    exact ⟨n,r,q1,q2,rfl,e ▸ hj⟩
  have inj := ev_callers (h := h) (A := fun b j => ∀ b' ∈ callers (blank h), ∀ a s s', b = child a s → b' = child a s' → childStep (y.primary.finite j ω) b = childStep (y.primary.finite j ω) b' → b = b') fun b hA =>
    ev_callers (h := h) (A := fun b' j => ∀ a s s', b = child a s → b' = child a s' → childStep (y.primary.finite j ω) b = childStep (y.primary.finite j ω) b' → b = b') fun b' hA' => by
    by_cases hc : ∃ A s s', b = child A s ∧ b' = child A s'
    swap
    · exact .of_forall fun j a s s' e e' => absurd ⟨a,s,s',e,e'⟩ hc
    obtain ⟨A,s,s',rfl,rfl⟩ := hc
    obtain ⟨a,i,h1,h2,-⟩ := K.has_jump hA
    obtain ⟨a',i',h1',h2',-⟩ := K.has_jump hA'
    obtain rfl := P2067.name_unique (P2135.tree_fine S) A h1 h1'
    rcases eq_or_ne i i' with rfl | hi
    · exact .of_forall fun j _ _ _ _ _ _ => K.same_name hA hA' h2 h2'
    · exact (inj_ev S h1 h2 h2' hi).mono fun j hj _ _ _ _ _ e => absurd e hj
  have closed := P2111.ev_list (q := mosaicRequests h) (A := fun i r j => r.isJump = true → ∃ s, child r.address s ∈ callers (blank h) ∧
      childStep (y.primary.finite j ω) (child r.address s) = some (pc (blank h) (y.primary.finite j ω) (y.primary.scale j) u i r).first) fun n r hr => by
    by_cases hJ : r.isJump = true
    swap
    · exact .of_forall fun j h => absurd h hJ
    obtain ⟨P,hP,hR⟩ := K.read n r hr
    have hj : ∃ a i, JumpPart P a i := by
      cases P with
      | sweep a e f => obtain ⟨_,_,_,h1,-⟩ := hR; cases hr.symm.trans h1; cases hJ
      | rest a e => obtain ⟨_,_,h1,-⟩ := hR; cases hr.symm.trans h1; cases hJ
      | bridge a i => exact ⟨a,i,.inl rfl⟩
      | slice a i e f => exact ⟨a,i,.inr ⟨e,f,rfl⟩⟩
      | central e f => obtain ⟨_,_,h1,-⟩ := hR; cases hr.symm.trans h1; cases hJ
    obtain ⟨a,i,hj⟩ := hj
    obtain ⟨r',f,ε,k,τ,q1,-,q3,q4,-,q6⟩ := jump_read S hB hj (K.proper P hP) hR
    cases hr.symm.trans q1
    obtain ⟨A,s,h1,h2,h3⟩ := K.behind hb hP hj
    have e : r.address = A := K.same_name (P1983.address_mem (c := blank h) hr) (P1983.up_mem (.single ⟨s,rfl⟩) h1) q4 h2
    subst e
    exact (kid_ev S hr q3 q4 q6 h3).mono fun j hj _ => ⟨s,h1,hj⟩
  filter_upwards [valid,live,kid,inj,closed,(blue_top S).eventually_gt_atTop 0] with j k1 k2 k3 k4 k5 k6
  refine ⟨k1,k2,by exact_mod_cast k6,rt [] (.inl rfl),rt [0] (.inr rfl),fun a ha => ?_,fun a s ha => k3 _ ha a s rfl,fun a s s' ha ha' he => ?_,k5⟩
  · have hO : Occurs (mosaicRequests h) a := by
      obtain ⟨r,h1,h2⟩ := P1597.mem_callers.1 ha
      by_cases hc : IsCentral r
      · obtain ⟨t,t',rfl⟩ := hc
        have := (take_of_under h2).1
        obtain rfl : a = [] := List.length_eq_zero_iff.1 (Nat.le_zero.1 this)
        exact K.root hb (.inl rfl)
      · exact ⟨r,h1,hc,h2⟩
    obtain ⟨_,_,⟨i,t,h1,-⟩,-⟩ := K.normal.chains a hO
    exact ⟨i,t,h1⟩
  · have := k4 _ ha _ ha' a s s' rfl rfl he
    unfold P873.child at this
    split_ifs at this <;> simpa using this

/-- **`P2151.Gap1`: pieces and names.** -/
theorem Gap1_of (hT : CriticalFK.S48.TreeExists) (hF : CriticalFK.S48.FanTheorem) : CriticalFK.P2151.Gap1 := by
  intro Ω _ _ y hy q _
  refine ⟨{ω | P1860.Fit y ω ∧ ∀ a, P2110.Busy (P1160.val (y.primary.limit ω) a)},univ,?_,.of_forall fun _ => mem_univ _,?_⟩
  · filter_upwards [P1860.fit_ae hT hF hy,P2110.busy_ae hT hF (P1621.kind_of_surface hy)] with ω a b using ⟨a.1,b⟩
  rintro ω ⟨S,hB⟩ r - hi
  refine .of_forall fun u h J π _ hπ T => ?_
  obtain ⟨Λ,K⟩ := known_of hπ T
  rw [← hi] at K
  exact born_ev S hB K

end CriticalFK.P2169
#print axioms CriticalFK.P2169.Gap1_of
