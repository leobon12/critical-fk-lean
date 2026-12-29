import CriticalFK.P1486Blue
import CriticalFK.P579Plan

/-! P1486: the blue case and the result `GapCut_of`. -/
noncomputable section
open Set Function Topology MoT.Top.Moore
open scoped Classical
namespace CriticalFK.P1486
open ST1 S03 I01 P1285 P1287 P1742
open P490 hiding mp

variable {p : ℕ} {D : S03.Disk p} {J : JoinedDisk p D}

namespace Cut
variable {N F G U : Set (FlagSphere (mp J).1.val)} {w : Finset (Dart (ST4.size J.index))}

/-- **The blue case.** -/
theorem blue_case (c : Cut false J N F G U w) : Goal false J N F G U w := by
  obtain ⟨x, hx⟩ := c.hN.nonempty
  obtain ⟨y, hy⟩ := c.hF.nonempty
  have h := c.ex
  obtain ⟨E, hEw, hE1, hmin⟩ := Web.exists_minimal (c.blue_web hx hy)
  have hEZ : (web (mp J)).uf E ∩ K false J ⊆ ZZ false J U w := by
    rintro z ⟨hz, hz'⟩
    obtain ⟨a, ha, hz⟩ := Web.mem_uf.1 hz
    rcases mem_blueSet.1 (hEw ha) with ⟨d, hd, rfl⟩ | ⟨d, h1, h2, rfl⟩
    · exact .inl ⟨mem_iUnion₂.2 ⟨d, hd, hz⟩, hz'⟩
    · rw [link_cell h h1 ⟨hz, hz'⟩]; exact h2
  have hxE : x ∉ (web (mp J)).uf E := fun e => (c.star_not (sub_star (hEZ ⟨e, c.hNK hx⟩))).1 hx
  have hyE : y ∉ (web (mp J)).uf E := fun e => (c.star_not (sub_star (hEZ ⟨e, c.hFK hy⟩))).2 hy
  by_cases hcase : ∀ d, .inr (d, false) ∉ E
  · refine c.edges_circuit hx hy hxE hyE hE1 hmin fun a ha => ?_
    rcases mem_blueSet.1 (hEw ha) with ⟨d, hd, rfl⟩ | ⟨d, h1, h2, rfl⟩
    · exact ⟨d, hd, rfl, c.hw d hd⟩
    · exact (hcase d ha).elim
  push Not at hcase
  obtain ⟨d, hdE⟩ := hcase
  obtain ⟨hd, hdZ⟩ : RingFlag J (d, false) ∧ V (mp J) d ∈ ZZ false J U w := by
    rcases mem_blueSet.1 (hEw hdE) with ⟨_, _, h1⟩ | ⟨d', h1, h2, h3⟩
    · cases h1
    · cases h3; exact ⟨h1, h2⟩
  have hG : G = ∅ := c.no_ext hd (q := triangleCorner 0)
    (by change barycentric (triangleCorner 0) 2 = 0; simp [b2, c0_val]) hdZ
  obtain ⟨l, hP, hsep⟩ := Web.cycle_of_minimal (e := .inr (d, true)) (sphereLike (mp J)) hxE hyE hE1 hmin (.inr hdE)
  have hS : ∀ a, a ∈ E ∨ (web (mp J)).flip a ∈ E →
      (∃ b, a = .inl b ∧ (b ∈ w ∨ edgeFlip _ b ∈ w) ∧ edge (mp J) b ⊆ K false J) ∨
        ∃ d b, a = .inr (d, b) ∧ RingFlag J (d, false) := by
    rintro a (ha | ha)
    · rcases mem_blueSet.1 (hEw ha) with ⟨d, hd, rfl⟩ | ⟨d, h1, h2, rfl⟩
      · exact .inl ⟨d, rfl, .inl hd, c.hw d hd⟩
      · exact .inr ⟨d, false, rfl, h1⟩
    · rw [← (web (mp J)).flip_flip a]
      rcases mem_blueSet.1 (hEw ha) with ⟨d, hd, h3⟩ | ⟨d, h1, h2, h3⟩ <;> rw [h3]
      · exact .inl ⟨edgeFlip _ d, rfl, .inr (by rwa [flip_flip]), by rw [edge_flip]; exact c.hw d hd⟩
      · exact .inr ⟨d, true, rfl, h1⟩
  have hcap : (web (mp J)).org (.inr (d, true)) = cap J := (blue_ring h d).1 hd
  rw [hcap] at hP
  have hVK : ∀ {z}, z ∈ K false J → z ≠ cap J := fun hz e => cap_not h (e ▸ hz)
  obtain ⟨ds, d', rfl⟩ := split_path l _ hP (hVK (c.Z_cell hdZ)) fun a ha => by
    rcases hS a (hP.all a ha).1 with ⟨b, rfl, -, hb⟩ | ⟨d, b, rfl, h1⟩
    · exact .inl ⟨b, rfl, hVK (hb ((web (mp J)).end_mem (.inl b)))⟩
    · exact .inr ⟨d, b, rfl, (blue_ring h d).1 h1⟩
  have hP : (web (mp J)).Path (fun a => (a ∈ E ∨ (web (mp J)).flip a ∈ E) ∧ a ≠ .inr (d, true) ∧
      a ≠ (web (mp J)).flip (.inr (d, true))) (V (mp J) d) (ds.map .inl ++ [.inr (d', false)]) (cap J) := hP
  have hd' : RingFlag J (d', false) := by
    rcases hS _ (hP.all (.inr (d', false)) (by simp)).1 with ⟨b, h1, -⟩ | ⟨_, _, h1, h2⟩
    · cases h1
    · cases h1; exact h2
  have hdd : d' ≠ d := by
    rintro rfl; exact (hP.all (.inr (d', false)) (by simp)).2.2 rfl
  have hall : ∀ e ∈ ds, (e ∈ w ∨ edgeFlip _ e ∈ w) ∧ edge (mp J) e ⊆ K false J := by
    intro e he
    rcases hS _ (hP.all (.inl e) (List.mem_append_left _ (List.mem_map_of_mem he))).1 with ⟨b, h1, h2⟩ | ⟨_, _, h1, -⟩
    · cases h1; exact h2
    · cases h1
  by_cases hds : ds ≠ []
  · refine c.blue_path hd hd' hdd hds hP (fun e he => (hall e he).2) (fun e he z hz => sub_star (.inl ⟨?_, (hall e he).2 hz⟩))
      hx hy hsep (le_max_of_le_right ?_) hG
    · rcases (hall e he).1 with h1 | h1
      · exact mem_iUnion₂.2 ⟨e, h1, hz⟩
      · exact mem_iUnion₂.2 ⟨_, h1, by rw [← edge_flip] at hz; exact hz⟩
    · obtain ⟨n1, n2, -⟩ := PathD.nodup' (path_snoc _ _ hP).1
      exact length_le n1 n2 fun e he => (hall e he).1
  -- the pinch
  push Not at hds
  subst hds
  have hVV : V (mp J) d' = V (mp J) d := by
    rcases (path_snoc [] _ hP).1.inv with ⟨-, e⟩ | ⟨_, _, e, -⟩
    · exact e.symm
    · simp at e
  have hsep' : ¬ Off (link (mp J) d ∪ link (mp J) d') x y := by
    refine fun e => hsep (off_mono e (union_subset_union subset_rfl ?_))
    intro z hz
    obtain ⟨a, ha, hz⟩ := (web (mp J)).mem_un.1 hz
    rw [List.mem_singleton.1 ha] at hz; exact hz
  have hrim : ∀ e, RingFlag J (e, false) → V (mp J) e = V (mp J) d → ∃ T : Set (FlagSphere (mp J).1.val),
      T ⊆ P579.starHull (Coloured.interiorAt false J) (ZZ false J U w) ∧ T ⊆ K false J ∧ edge (mp J) e ⊆ T ∧
      range (pt (mp J) (e, false)) ∩ K false J ⊆ T ∧ range (pt (mp J) (edgeFlip _ e, true)) ∩ K false J ⊆ T := by
    intro e he hev
    obtain ⟨a, h1, h2, h3, h4⟩ := rim h he
    exact ⟨_, fun z hz => .inr (mem_iUnion₂.2 ⟨a, ⟨_, h1, hev ▸ hdZ⟩, hz⟩), side_cell a, h4, h2, h3⟩
  obtain ⟨k, hk⟩ := same_centre (s := J.sample) (((blue_ring h d).1 hd).trans ((blue_ring h d').1 hd').symm)
  obtain ⟨d₀, q1, q2, q3⟩ := pinch (s := J.sample) (Q := fun e => RingFlag J (e, false)) (fun e he => by
      have h1 := (ring_across h (i := 0) (by decide)).2 he
      have h2 := (ring_across h (i := 1) (by decide)).2 h1
      have e1 : across (mp J).1.val 0 (e, false) = (edgeFlip _ e, true) := by simp [across]
      rw [e1] at h2
      exact (fr_across (s := J.sample) e) ▸ h2)
    (v := V (mp J) d) (x := x) (y := y) (fun e he hev => by
      obtain ⟨T, t1, -, -, t2, t3⟩ := hrim e he hev
      exact ⟨fun g => (c.star_not (t1 (t2 ⟨g, c.hNK hx⟩))).1 hx, fun g => (c.star_not (t1 (t3 ⟨g, c.hNK hx⟩))).1 hx⟩)
    (fun e he hev => by
      obtain ⟨T, t1, -, -, t2, t3⟩ := hrim e he hev
      exact ⟨fun g => (c.star_not (t1 (t2 ⟨g, c.hFK hy⟩))).2 hy, fun g => (c.star_not (t1 (t3 ⟨g, c.hFK hy⟩))).2 hy⟩)
    hVV k d hd rfl hk hsep'
  obtain ⟨T, t1, t2, t3, -⟩ := hrim d₀ q1 q2
  rcases q3 with ⟨q3, q4⟩ | ⟨q3, q4⟩
  · refine c.circuit (S := fun _ => True) (a := d₀) (ds := []) ?_ (by simp) (by simp) (C := edge (mp J) d₀) (by simp) hx hy q4
      (t3.trans t2) (t3.trans t1) (by simp)
    have e : V (mp J) (edgeFlip _ d₀) = V (mp J) d₀ := (V_fr (s := J.sample) d₀).symm.trans (q3.trans q2.symm)
    rw [e]; exact .nil _
  · have e1 : Z (mp J) (fr J.sample d₀) = cap J := (Z_fr (s := J.sample) d₀).trans ((blue_ring h _).1 q1)
    have hr : RingFlag J (fr J.sample d₀, false) := (blue_ring h _).2 e1
    refine c.blue_path (S := fun _ => True) (d := d') (d' := fr J.sample d₀) (ds := [d₀]) hd' hr
      (fun e => q3 (e ▸ hVV)) (by simp) ?_ (by simpa using t3.trans t2) (by simpa using t3.trans t1) hx hy ?_ (by simp) hG
    · have p1 : (web (mp J)).Path (fun _ => True) ((web (mp J)).org (.inr (fr J.sample d₀, false))) [.inr (fr J.sample d₀, false)]
          (cap J) := by
        refine .cons _ [] _ trivial ?_ ?_ (by simp)
        · have : (web (mp J)).org ((web (mp J)).flip (.inr (fr J.sample d₀, false))) = cap J := e1
          rw [this]; exact .nil _
        · intro e
          obtain ⟨a, h1, -⟩ := rim h hr
          exact hVK (side_cell a h1) e
      have p2 : (web (mp J)).Path (fun _ => True) ((web (mp J)).org (.inl d₀)) (.inl d₀ :: [.inr (fr J.sample d₀, false)])
          (cap J) := by
        refine .cons _ _ _ trivial ?_ ?_ ?_
        · have : (web (mp J)).org ((web (mp J)).flip (.inl d₀)) = (web (mp J)).org (.inr (fr J.sample d₀, false)) :=
            (V_fr (s := J.sample) d₀).symm
          rw [this]; exact p1
        · intro e
          exact hVK (c.Z_cell hdZ) (q2.symm.trans e)
        · intro e
          rw [List.map_singleton, List.mem_singleton] at e
          exact q3 (e.symm.trans q2)
      have e2 : (web (mp J)).org (.inl d₀) = V (mp J) d' := q2.trans hVV.symm
      rw [e2] at p2; exact p2
    · refine fun e => q4 (off_mono e ?_)
      rintro z (hz | hz | hz)
      · exact .inr ((web (mp J)).mem_un.2 ⟨.inr (fr J.sample d₀, false), by simp, hz⟩)
      · exact .inr ((web (mp J)).mem_un.2 ⟨.inl d₀, by simp, hz⟩)
      · exact .inl hz

end Cut

/-- **`P579.GapCut`**: from a separating set of primal edges to a candidate of the enumeration. -/
theorem GapCut_of : P579.GapCut := by
  intro red T J h N F G V w h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  have c : Cut red J N F G V w := ⟨h, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
  cases red
  · exact c.blue_case
  · exact c.red_case

end CriticalFK.P1486
