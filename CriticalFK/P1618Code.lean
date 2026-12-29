import CriticalFK.P1618Port
import CriticalFK.P874Names

/-! P1618: the births of the pools, and the chart code, are the same in the two maps. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1618
open I01 P594 S03 S08 P656 P1158

variable {x x' : PalmSample} {D : ED x} {D' : ED x'} {ρ : Sd x → Sd x' → Prop} {φ : Equiv.Perm ℕ}
  {l a : S12.Address} {c : FC x} {c' : FC x'}

theorem descend_sub (a : List ℕ) : ∀ {c d : FC x}, descendMosaicCaller x c a = some d → rg d.disk ⊆ rg c.disk := by
  induction a with
  | nil => rintro c d h; cases h; exact subset_rfl
  | cons i a ih =>
    intro c d hd
    simp only [descendMosaicCaller, bind, Option.bind_eq_some_iff] at hd
    obtain ⟨⟨f, q, r⟩, -, hd⟩ := hd
    split_ifs at hd
    simp only [Option.bind_eq_some_iff] at hd
    obtain ⟨j, -, e, he, hd⟩ := hd
    obtain ⟨i', hi'⟩ := P1616.det_child (List.mem_of_getElem? he)
    exact (ih hd).trans ((P913.children_split c).2 _ (List.mem_of_getElem? hi'))

theorem key_long {K K' : List ℕ} (h : KeyLift ρ K K') : 2 < K.length ∧ 2 < K'.length := by
  obtain ⟨c, v, v', -, hv, hl, rfl, rfl⟩ := h
  have h1 := List.length_pos_iff.2 hv
  have h2 := hl.length_eq
  simp only [List.length_cons, List.length_mergeSort]
  omega

theorem point_key {y : PalmSample} {E : ED y} (h : E.filling.1 = 0) : E.key.length = 2 := by
  have h1 := boundary_length E
  simp only [EmbeddedDisk.key, List.length_cons, List.length_mergeSort]
  omega

/-- The ancestors of a request: equal pools correspond. -/
theorem prefix_pool (h : Outside x x' D D' ρ) (ht : Tape x x' ρ) (hφ : ∀ i i', Lab ρ i i' → i' = φ i)
    (hl : HoleDisk l x D) (hcut : Cut x l) (R : Ready D D' ρ a c c') (hn : ¬ rg c.disk ⊆ rg D) (j : ℕ) :
    ((mosaicCaller x' (a.take j)).map (fun d => (d.poolKey = c'.poolKey : Prop))).getD false =
      ((mosaicCaller x (a.take j)).map (fun d => (d.poolKey = c.poolKey : Prop))).getD false := by
  have hc := R.pair.lift.pool R.pos
  have both : ∀ {d : FC x} {d' : FC x'}, KeyLift ρ d.poolKey d'.poolKey →
      (d'.poolKey = c'.poolKey) = (d.poolKey = c.poolKey) := by
    intro d d' hd
    rw [P1614.keyPerm_lift hφ hd, P1614.keyPerm_lift hφ hc]
    exact propext (P1614.keyPerm φ).injective.eq_iff
  by_cases hb : a.take j = []
  · rw [hb]
    obtain ⟨u, e, H⟩ := P1616.cuts_exist x h.bit
    obtain ⟨u', e', H'⟩ := P1616.cuts_exist x' h.bit'
    obtain ⟨hp, -⟩ := (P1616.roots h ht H H' hl hcut).2 false
    have h1 : mosaicCaller x [] = some (P1616.root e false) := H.mosaic false []
    have h2 : mosaicCaller x' [] = some (P1616.root e' false) := H'.mosaic false []
    rw [h1, h2]
    simp only [Option.map_some, Option.getD_some]
    rcases Nat.eq_zero_or_pos (P1616.root e false).disk.filling.1 with h0 | h0
    · have k1 : (P1616.root e false).poolKey.length = 2 := point_key h0
      have k2 : (P1616.root e' false).poolKey.length = 2 := point_key (hp.lift.disk.per.trans h0)
      obtain ⟨k3, k4⟩ := key_long hc
      refine propext (iff_of_false (fun hh => ?_) fun hh => ?_)
      · rw [hh] at k2; omega
      · rw [hh] at k1; omega
    · exact both (hp.lift.pool h0)
  · have hc1 := R.here
    rw [← List.take_append_drop j a, P874.mosaicCaller_append hb, Option.bind_eq_some_iff] at hc1
    obtain ⟨d, hd, hdc⟩ := hc1
    have hd' : ¬ rg d.disk ⊆ rg D := fun hh => hn ((descend_sub _ hdc).trans hh)
    obtain ⟨d', Rd⟩ := ready h ht hl hcut hd hd'
    rw [hd, Rd.there]
    exact both (Rd.pair.lift.pool Rd.pos)

theorem birth_eq (h : Outside x x' D D' ρ) (ht : Tape x x' ρ) (hφ : ∀ i i', Lab ρ i i' → i' = φ i)
    (hl : HoleDisk l x D) (hcut : Cut x l) (R : Ready D D' ρ a c c') (hn : ¬ rg c.disk ⊆ rg D) :
    poolBirth x' a = poolBirth x a := by
  unfold poolBirth
  rw [R.here, R.there]
  dsimp only
  simp only [prefix_pool h ht hφ hl hcut R hn]

theorem target_index (ht : Tape x x' ρ) (hφ : ∀ i i', Lab ρ i i' → i' = φ i) (R : Ready D D' ρ a c c') :
    targetPoolIndex x' a = targetPoolIndex x a := by
  have L := R.pair.lift
  have he : (fun j => ∃ t, c'.targetAt x'.2.1 j = some t ∧ t ∈ c'.eligible ∧ t ≠ c'.active) =
      fun j => ∃ t, c.targetAt x.2.1 j = some t ∧ t ∈ c.eligible ∧ t ≠ c.active := by
    funext j
    rw [L.targetAt ht hφ, lab_map hφ L.eligible, L.active hφ R.pair.valid R.pos]
    refine propext ⟨?_, ?_⟩
    · rintro ⟨t, ht, hm, hne⟩
      obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.1 ht
      exact ⟨u, hu, by simpa using hm, fun hh => hne (congrArg φ hh)⟩
    · rintro ⟨t, ht, hm, hne⟩
      exact ⟨φ t, by simp [ht], List.mem_map.2 ⟨t, hm, rfl⟩, fun hh => hne (φ.injective hh)⟩
  unfold targetPoolIndex
  rw [R.here, R.there]
  simp only [he]

theorem ports_eq (φ : Equiv.Perm ℕ) (bs : List (List ℕ)) :
    portSignature (bs.map (List.map φ)) = portSignature bs := by
  unfold portSignature
  have h1 : ((bs.map (List.map φ)).flatMap fun a => a.head?.toList ++ a.getLast?.toList).dedup =
      ((bs.flatMap fun a => a.head?.toList ++ a.getLast?.toList).dedup).map φ := by
    rw [← List.dedup_map_of_injective φ.injective, List.flatMap_map, List.map_flatMap]
    congr 2
    funext a
    simp only [List.map_append, List.head?_map, List.getLast?_map]
    cases a.head? <;> cases a.getLast? <;> rfl
  dsimp only
  rw [h1, List.map_map]
  generalize (bs.flatMap fun a => a.head?.toList ++ a.getLast?.toList).dedup = E
  refine List.map_congr_left fun a _ => ?_
  have h2 : (a.map φ).filter (· ∈ E.map φ) = (a.filter (· ∈ E)).map φ := by
    rw [List.filter_map]
    congr 1
    refine List.filter_congr fun t _ => ?_
    simp only [Function.comp_apply, List.mem_map_of_injective φ.injective]
  simp only [Function.comp_apply, h2, List.map_map]
  refine List.map_congr_left fun t _ => ?_
  simp only [Function.comp_apply, List.mem_map_of_injective φ.injective, P659.idxOf_map_perm]

theorem transport_eq (φ : Equiv.Perm ℕ) (s t : List (ℕ × ℕ)) (r : Bool) :
    transportValues (lift φ s) (lift φ t) r = transportValues s t r := by
  unfold transportValues lift
  rw [List.flatMap_map]
  congr 2
  funext a
  rw [List.filter_map, List.map_map]
  have : ((fun b : ℕ × ℕ => decide (b.1 = (Prod.map φ id a).1)) ∘ Prod.map φ id) = fun b => decide (b.1 = a.1) := by
    funext b; simp
  rw [this]
  rfl

theorem code_eq {P : ℝ} {n : ℕ} {m : MosaicMarks} (groups : List (List ℕ)) (hk : chartKey x' n = chartKey x n)
    (hi : ∀ q, chartInterface x' P n m q = lift φ (chartInterface x P n m q)) :
    finiteChartCode x' P n m groups = finiteChartCode x P n m groups := by
  unfold finiteChartCode transportRows transportReversed transportSignature
  simp only [hi, transport_eq, hk]
  congr 1
  refine Eq.trans ?_ (ports_eq φ _)
  rw [List.map_map]
  congr 1
  refine List.map_congr_left fun q _ => ?_
  simp only [Function.comp_apply, lift, List.map_map]
  rfl

end CriticalFK.P1618
