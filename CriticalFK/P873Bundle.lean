import CriticalFK.P873Admissible

/-! P873: a tree of charts at one finite sample. `Bundle x P u n L`: the blocks of the list `L`
(with their names) are charts for the caller `n` and all chosen descendants. A chart of `n`
followed by bundles of its children is a bundle; two bundles for the roots and a chart of the
ring make an admissible schedule. -/
noncomputable section
open Set MeasureTheory Filter
open scoped Classical ENNReal
namespace CriticalFK.P873
open I01

variable {x : PalmSample} {P : ℝ} {u : Seeds}

abbrev Named := S12.Address × Block

/-- The pieces of two blocks have nothing in common. -/
def StuffApart (x : PalmSample) (P : ℝ) (u : Seeds) (b c : Block) : Prop :=
  ∀ (i : ℕ) (r : MosaicRequest) (j : ℕ) (s : MosaicRequest), b.q[i]? = some r → c.q[j]? = some s →
    Disjoint (stuff (b.piece x P u i r)) (stuff (c.piece x P u j s))

theorem StuffApart.symm {b c : Block} (h : StuffApart x P u b c) : StuffApart x P u c b :=
  fun i r j s hr hs => (h j s i r hs hr).symm

structure Bundle (x : PalmSample) (P : ℝ) (u : Seeds) (n : S12.Address) (L : List Named) : Prop where
  live : ∀ e ∈ L, Live x e.1
  good : ∀ e ∈ L, e.2.Good x P u
  within : ∀ e ∈ L, nameDarts x e.1 ⊆ nameDarts x n ∧
    ∀ i r, e.2.q[i]? = some r → stuff (e.2.piece x P u i r) ⊆ nameDarts x n
  apart : L.Pairwise fun e e' => KeyNe x e.1 e'.1 ∧ StuffApart x P u e.2 e'.2
  cover : ∀ z ∈ nameCell x n, ∃ e ∈ L, z ∈ e.2.region x P u

/-- The names in the list are closed under prefixes from `n` on, and the blocks bear them. -/
structure Family (n : S12.Address) (L : List Named) : Prop where
  named : ∀ e ∈ L, e.2.Named e.1
  marks : ∀ e ∈ L, e.2.Marks (ownKey e.1)
  self : n ∈ L.map Prod.fst
  long : ∀ e ∈ L, n.length ≤ e.1.length
  prefixes : ∀ e ∈ L, ∀ i ≤ e.1.length, n.length ≤ i → e.1.take i ∈ L.map Prod.fst
  start : ∀ e ∈ L, n ≠ [] → e.1.take n.length = n

theorem child_length (a : S12.Address) (i : ℕ) : (child a i).length = a.length + 1 := by
  unfold child
  split <;> simp_all

theorem child_take (a : S12.Address) (i : ℕ) : (child a i).take a.length = a := by
  unfold child
  split <;> simp_all

theorem child_ne (a : S12.Address) (i : ℕ) : child a i ≠ [] := fun h => by
  have := child_length a i
  simp [h] at this

/-- The chart of `n` in front, then the bundles of the children. -/
def graft (n : S12.Address) (b : Block) (K : Finset ℕ) (B : ℕ → List Named) : List Named :=
  (n, b) :: K.toList.flatMap B

theorem mem_graft {n : S12.Address} {b : Block} {K : Finset ℕ} {B : ℕ → List Named} {e : Named} :
    e ∈ graft n b K B ↔ e = (n, b) ∨ ∃ s ∈ K, e ∈ B s := by
  simp [graft]

theorem Family.graft {n : S12.Address} {b : Block} {K : Finset ℕ} {B : ℕ → List Named}
    (hb : b.Named n) (hm : b.Marks (ownKey n)) (h : ∀ s ∈ K, Family (child n s) (B s)) : Family n (graft n b K B) where
  named e he := by
    rcases mem_graft.mp he with rfl | ⟨s, hs, he⟩
    · exact hb
    · exact (h s hs).named e he
  marks e he := by
    rcases mem_graft.mp he with rfl | ⟨s, hs, he⟩
    · exact hm
    · exact (h s hs).marks e he
  self := by simp [P873.graft]
  long e he := by
    rcases mem_graft.mp he with rfl | ⟨s, hs, he⟩
    · exact le_rfl
    · have := (h s hs).long e he
      rw [child_length] at this
      omega
  prefixes e he i hi hni := by
    rcases mem_graft.mp he with rfl | ⟨s, hs, he⟩
    · have : i = n.length := le_antisymm hi hni
      simp [P873.graft, this]
    · rcases Nat.lt_or_ge n.length i with hlt | hge
      · have := (h s hs).prefixes e he i hi (by rw [child_length]; omega)
        obtain ⟨e', he', hee⟩ := List.mem_map.mp this
        exact List.mem_map.mpr ⟨e', mem_graft.mpr (Or.inr ⟨s, hs, he'⟩), hee⟩
      · obtain rfl : i = n.length := le_antisymm hge hni
        have h1 := (h s hs).start e he (child_ne n s)
        have h2 : e.1.take n.length = n := by
          rw [← child_take n s, ← h1, List.take_take, child_length]
          congr 1
          rw [List.length_take]
          have := (h s hs).long e he
          rw [child_length] at this
          omega
        rw [h2]
        simp [P873.graft]
  start e he hn := by
    rcases mem_graft.mp he with rfl | ⟨s, hs, he⟩
    · simp
    · have h1 := (h s hs).start e he (child_ne n s)
      calc e.1.take n.length = (e.1.take (child n s).length).take n.length := by
            rw [List.take_take, child_length]; simp
        _ = n := by rw [h1, child_take]

theorem Bundle.graft {n : S12.Address} {b : Block} {K : Finset ℕ} {B : ℕ → List Named}
    (hc : ChartAt x P u n b K) (h : ∀ s ∈ K, Bundle x P u (child n s) (B s)) :
    Bundle x P u n (graft n b K B) where
  live e he := by
    rcases mem_graft.mp he with rfl | ⟨s, hs, he⟩
    · exact hc.live
    · exact (h s hs).live e he
  good e he := by
    rcases mem_graft.mp he with rfl | ⟨s, hs, he⟩
    · exact hc.good
    · exact (h s hs).good e he
  within e he := by
    rcases mem_graft.mp he with rfl | ⟨s, hs, he⟩
    · exact ⟨subset_rfl, hc.inside⟩
    · obtain ⟨h1, h2⟩ := (h s hs).within e he
      have h3 := (hc.kids s hs).2.1
      exact ⟨h1.trans h3, fun i r hr => (h2 i r hr).trans h3⟩
  apart := by
    refine List.pairwise_cons.mpr ⟨fun e he => ?_, List.pairwise_flatMap.mpr ⟨fun s hs => ?_, ?_⟩⟩
    · obtain ⟨s, hs, he⟩ := List.mem_flatMap.mp he
      rw [Finset.mem_toList] at hs
      obtain ⟨-, -, h3, h4⟩ := hc.kids s hs
      obtain ⟨h1, h2⟩ := (h s hs).within e he
      exact ⟨keyNe_of_misses h3 h1, fun i r j t hr ht =>
        (h4 i r hr).mono_right (h2 j t ht)⟩
    · exact (h s (Finset.mem_toList.mp hs)).apart
    · refine (Finset.nodup_toList K).pairwise_of_forall_ne fun s hs s' hs' hne e he e' he' => ?_
      rw [Finset.mem_toList] at hs hs'
      have hd := hc.kids_apart s hs s' hs' hne
      obtain ⟨h1, h2⟩ := (h s hs).within e he
      obtain ⟨h1', h2'⟩ := (h s' hs').within e' he'
      exact ⟨keyNe_of_disjoint ((h s hs).live e he) (hd.mono h1 h1'),
        fun i r j t hr ht => hd.mono (h2 i r hr) (h2' j t ht)⟩
  cover z hz := by
    rcases hc.cover hz with hz | hz
    · exact ⟨_, List.mem_cons_self .., hz⟩
    · obtain ⟨s, hs, hz⟩ := mem_iUnion₂.mp hz
      obtain ⟨e, he, hz⟩ := (h s hs).cover z hz
      exact ⟨e, mem_graft.mpr (Or.inr ⟨s, hs, he⟩), hz⟩

/-- The ring and the two trees in one list of blocks. -/
def allBlocks (C : Block) (L L' : List Named) : List Block := C :: (L ++ L').map Prod.snd

theorem allBlocks_shape {C : Block} {L L' : List Named} (hC : C.Shape) (hL : Family [] L)
    (hL' : Family [0] L') : ∀ b ∈ allBlocks C L L', b.Shape := by
  intro b hb
  rcases List.mem_cons.mp hb with rfl | hb
  · exact hC
  · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hb
    rcases List.mem_append.mp he with he | he
    · exact (hL.named e he).1
    · exact (hL'.named e he).1

/-- **Two trees and the ring are an admissible schedule.** -/
theorem allBlocks_admissible {C : Block} {L L' : List Named} (hT : 0 < F05.peelingTime P)
    (hC : C.Shape) (hCm : C.Marks 0) (hCc : ∀ r ∈ C.q, IsCentral r) (hL : Family [] L) (hL' : Family [0] L')
    (hx : RootExact x) (hR : RingAt x P u C) (hB : Bundle x P u [] L) (hB' : Bundle x P u [0] L') :
    finiteMosaicAdmissible x P (code (allBlocks C L L')) (u, joinedRanks (allBlocks C L L')) := by
  have hpair : (L ++ L').Pairwise fun e e' => KeyNe x e.1 e'.1 ∧ StuffApart x P u e.2 e'.2 := by
    refine List.pairwise_append.mpr ⟨hB.apart, hB'.apart, fun e he e' he' => ?_⟩
    obtain ⟨h1, h2⟩ := hB.within e he
    obtain ⟨h1', h2'⟩ := hB'.within e' he'
    exact ⟨keyNe_of_disjoint (hB.live e he) (hx.apart.mono h1 h1'),
      fun i r j t hr ht => hx.apart.mono (h2 i r hr) (h2' j t ht)⟩
  have hlive : ∀ e ∈ L ++ L', Live x e.1 := fun e he =>
    (List.mem_append.mp he).elim (hB.live e) (hB'.live e)
  have hnamed : ∀ e ∈ L ++ L', e.2.Named e.1 := fun e he =>
    (List.mem_append.mp he).elim (hL.named e) (hL'.named e)
  have hmarks : ∀ e ∈ L ++ L', e.2.Marks (ownKey e.1) := fun e he =>
    (List.mem_append.mp he).elim (hL.marks e) (hL'.marks e)
  have hself : [] ∈ (L ++ L').map Prod.fst := by
    rw [List.map_append]
    exact List.mem_append_left _ hL.self
  refine joined_admissible (allBlocks_shape hC hL hL') x P u hT ?_ ?_ ?_ ?_ ?_ ?_
    (N := (L ++ L').map Prod.fst) ?_ ?_
  · refine List.pairwise_cons.mpr ⟨fun b hb r hr s hs => ?_, List.pairwise_map.mpr ?_⟩
    · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hb
      exact Or.inl ⟨hCc r hr, ((hnamed e he).2 s hs).2⟩
    · refine hpair.imp_of_mem fun {e e'} he he' h r hr s hs => Or.inr (Or.inr ?_)
      rw [((hnamed e he).2 r hr).1, ((hnamed e' he').2 s hs).1]
      intro hee
      obtain ⟨c, hc, -⟩ := hlive e he
      exact h.1 c c hc (hee ▸ hc) rfl
  · refine List.pairwise_cons.mpr ⟨fun b hb => ?_, List.pairwise_map.mpr ?_⟩
    · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hb
      exact hCm.apart (hmarks e he) (Nat.succ_ne_zero _).symm
    · refine hpair.imp_of_mem fun {e e'} he he' h => (hmarks e he).apart (hmarks e' he') fun hee => ?_
      obtain ⟨c, hc, -⟩ := hlive e he
      exact h.1 c c hc (ownKey_injective hee ▸ hc) rfl
  · intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact hCm.1
    · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hb
      exact (hmarks e he).1
  · intro f b hb
    rcases List.mem_cons.mp (List.mem_of_getElem? hb) with rfl | hb
    · exact hR.good
    · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hb
      exact (List.mem_append.mp he).elim (hB.good e) (hB'.good e)
  · intro z
    have hz : z ∈ nameCell x [] ∪ nameCell x [0] ∪ (centralPanel x).slice 0 (palmBlue x) := by
      rw [hx.cover]; exact mem_univ z
    have key : ∀ e ∈ L ++ L', z ∈ e.2.region x P u → ∃ (f : ℕ) (b : Block), (allBlocks C L L')[f]? = some b ∧
        z ∈ b.region x P u := by
      intro e he hze
      obtain ⟨f, hf⟩ := List.mem_iff_getElem?.mp
        (List.mem_cons_of_mem C (List.mem_map_of_mem (f := Prod.snd) he))
      exact ⟨f, _, hf, hze⟩
    rcases hz with (hz | hz) | hz
    · obtain ⟨e, he, hz⟩ := hB.cover z hz
      exact key e (List.mem_append_left _ he) hz
    · obtain ⟨e, he, hz⟩ := hB'.cover z hz
      exact key e (List.mem_append_right _ he) hz
    · exact ⟨0, C, rfl, hR.cover hz⟩
  · refine List.pairwise_cons.mpr ⟨fun b hb i r j s hr hs => ?_, List.pairwise_map.mpr ?_⟩
    · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hb
      rcases List.mem_append.mp he with he | he
      · exact hx.ring.1.mono (hR.inside i r hr) ((hB.within e he).2 j s hs)
      · exact hx.ring.2.mono (hR.inside i r hr) ((hB'.within e he).2 j s hs)
    · exact hpair.imp fun h => h.2
  · exact List.pairwise_map.mpr (hpair.imp fun h => h.1)
  · intro b hb r hr i hi
    rcases List.mem_cons.mp hb with rfl | hb
    · obtain ⟨t, s, rfl⟩ := hCc r hr
      simpa [MosaicRequest.address] using hself
    · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hb
      rw [((hnamed e he).2 r hr).1] at hi ⊢
      rw [List.map_append]
      rcases List.mem_append.mp he with he | he
      · exact List.mem_append_left _ (hL.prefixes e he i hi (Nat.zero_le _))
      · rcases Nat.eq_zero_or_pos i with rfl | hpos
        · exact List.mem_append_left _ (by simpa using hL.self)
        · exact List.mem_append_right _ (hL'.prefixes e he i hi hpos)

end CriticalFK.P873
