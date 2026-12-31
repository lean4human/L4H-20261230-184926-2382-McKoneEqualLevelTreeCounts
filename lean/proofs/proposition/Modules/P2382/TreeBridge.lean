import Target
import P2382.PermBridge
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Fintype.BigOperators

open Classical

-- Generic graph-iso transport helpers for dist and IsTree
lemma iso_dist_le {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ≃g H) (x y : V) : H.dist (f x) (f y) ≤ G.dist x y := by
  by_cases hr : G.Reachable x y
  · obtain ⟨p, hp⟩ := hr.exists_walk_length_eq_dist
    rw [← hp]
    have hlen : (p.map f.toHom).length = p.length := SimpleGraph.Walk.length_map _ _
    rw [← hlen]
    exact SimpleGraph.dist_le (p.map f.toHom)
  · have hnr : ¬ H.Reachable (f x) (f y) := fun h => by
      obtain ⟨q⟩ := h
      have q' : G.Walk (f.symm (f x)) (f.symm (f y)) := q.map f.symm.toHom
      rw [f.symm_apply_apply, f.symm_apply_apply] at q'
      exact hr ⟨q'⟩
    rw [SimpleGraph.dist_eq_zero_of_not_reachable hr,
        SimpleGraph.dist_eq_zero_of_not_reachable hnr]

lemma iso_dist_eq {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (u v : V) : H.dist (e u) (e v) = G.dist u v := by
  apply le_antisymm (iso_dist_le e u v)
  have h2 := iso_dist_le e.symm (e u) (e v)
  simpa using h2

lemma iso_isTree {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (hG : G.IsTree) : H.IsTree := by
  have : Nonempty W := hG.1.nonempty.map e
  refine ⟨SimpleGraph.Connected.mk (fun x y => ?_), fun x p hp => ?_⟩
  · obtain ⟨p⟩ := hG.1 (e.symm x) (e.symm y)
    have q : H.Walk (e (e.symm x)) (e (e.symm y)) := p.map e.toHom
    rw [e.apply_symm_apply, e.apply_symm_apply] at q
    exact ⟨q⟩
  · exact hG.2 (p.map e.symm.toHom) (hp.map e.symm.injective)

-- Depth of a vertex in Option (Fin (k + 1) × Fin w)
def vDepth {k w : ℕ} : Option (Fin (k + 1) × Fin w) → ℕ
  | none => 0
  | some (i, _) => i.val + 1

-- Parent map on non-root vertices
def vPar {k w : ℕ} (f : Fin k → (Fin w → Fin w)) :
    Fin (k + 1) × Fin w → Option (Fin (k + 1) × Fin w)
  | (⟨0, _⟩, _) => none
  | (⟨i + 1, hi⟩, j) => some (⟨i, by omega⟩, f ⟨i, by omega⟩ j)

lemma vDepth_vPar {k w : ℕ} (f : Fin k → (Fin w → Fin w)) (a : Fin (k + 1) × Fin w) :
    vDepth (vPar f a) + 1 = vDepth (some a) := by
  rcases a with ⟨⟨i, hi⟩, j⟩
  cases i with
  | zero => rfl
  | succ i => rfl

-- Canonical level-tree graph on Option (Fin (k + 1) × Fin w)
def treeOfF {k w : ℕ} (f : Fin k → (Fin w → Fin w)) :
    SimpleGraph (Option (Fin (k + 1) × Fin w)) where
  Adj u v := (∃ a, u = some a ∧ v = vPar f a) ∨ (∃ b, v = some b ∧ u = vPar f b)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun u h => by
    rcases h with ⟨a, hu, hpar⟩ | ⟨b, hu, hpar⟩
    · have hd := vDepth_vPar f a
      rw [← hu, ← hpar] at hd
      omega
    · have hd := vDepth_vPar f b
      rw [← hu, ← hpar] at hd
      omega⟩

-- Walk from any vertex u to none of length vDepth u
def walkToRoot {k w : ℕ} (f : Fin k → (Fin w → Fin w)) :
    ∀ (d : ℕ) (u : Option (Fin (k + 1) × Fin w)), vDepth u = d →
      {p : (treeOfF f).Walk u none // p.length = d}
  | 0, none, _ => ⟨SimpleGraph.Walk.nil, rfl⟩
  | 0, some (_, _), h => by simp [vDepth] at h
  | _ + 1, none, h => by simp [vDepth] at h
  | d + 1, some a, h =>
    have hd : vDepth (vPar f a) = d := by
      have := vDepth_vPar f a
      omega
    let rwPrev := walkToRoot f d (vPar f a) hd
    have hadj : (treeOfF f).Adj (some a) (vPar f a) := Or.inl ⟨a, rfl, rfl⟩
    ⟨SimpleGraph.Walk.cons hadj rwPrev.val, by simp [rwPrev.prop]⟩

lemma treeOfF_connected {k w : ℕ} (f : Fin k → (Fin w → Fin w)) :
    (treeOfF f).Connected := by
  refine SimpleGraph.Connected.mk (fun u v => ?_)
  have hu : (treeOfF f).Reachable u none := ⟨(walkToRoot f (vDepth u) u rfl).val⟩
  have hv : (treeOfF f).Reachable v none := ⟨(walkToRoot f (vDepth v) v rfl).val⟩
  exact hu.trans hv.symm

lemma vDepth_diff_of_adj {k w : ℕ} {f : Fin k → (Fin w → Fin w)}
    {u v : Option (Fin (k + 1) × Fin w)} (h : (treeOfF f).Adj u v) :
    vDepth u ≤ vDepth v + 1 ∧ vDepth v ≤ vDepth u + 1 := by
  rcases h with ⟨a, rfl, rfl⟩ | ⟨b, rfl, rfl⟩
  · have := vDepth_vPar f a; omega
  · have := vDepth_vPar f b; omega

lemma vDepth_le_walk_length {k w : ℕ} {f : Fin k → (Fin w → Fin w)}
    {u v : Option (Fin (k + 1) × Fin w)} (p : (treeOfF f).Walk u v) :
    vDepth v ≤ vDepth u + p.length := by
  induction p with
  | nil => simp
  | cons hadj _ ih =>
    have := vDepth_diff_of_adj hadj
    simp only [SimpleGraph.Walk.length_cons]
    omega

lemma treeOfF_dist_none {k w : ℕ} (f : Fin k → (Fin w → Fin w))
    (u : Option (Fin (k + 1) × Fin w)) :
    (treeOfF f).dist none u = vDepth u := by
  apply le_antisymm
  · let p := (walkToRoot f (vDepth u) u rfl).val.reverse
    have hlen : p.length = vDepth u := by
      simp [p, (walkToRoot f (vDepth u) u rfl).prop]
    rw [← hlen]
    exact SimpleGraph.dist_le p
  · obtain ⟨p, hp⟩ := (treeOfF_connected f none u).exists_walk_length_eq_dist
    have h := vDepth_le_walk_length p
    simp only [vDepth, zero_add, hp] at h
    exact h

lemma treeOfF_isAcyclic {k w : ℕ} (f : Fin k → (Fin w → Fin w)) :
    (treeOfF f).IsAcyclic := by
  intro v p hp
  have hne : p.support.toFinset.Nonempty := ⟨v, List.mem_toFinset.mpr p.start_mem_support⟩
  obtain ⟨u, hu_mem, hu_max⟩ := p.support.toFinset.exists_max_image vDepth hne
  have hu_supp : u ∈ p.support := List.mem_toFinset.mp hu_mem
  let q := p.rotate u hu_supp
  have hq : q.IsCycle := hp.rotate hu_supp
  have hq_len : 3 ≤ q.length := hq.three_le_length
  cases hq_eq : q with
  | nil => simp [hq_eq] at hq_len
  | @cons _ w₁ _ h1 q1 =>
    cases hqr_eq : q.reverse with
    | nil =>
      have : q.reverse.length = q.length := SimpleGraph.Walk.length_reverse q
      simp [hqr_eq] at this
      omega
    | @cons _ w₂ _ h2 q2 =>
      have hw1_q : w₁ ∈ q.support := by
        rw [hq_eq]; exact List.mem_cons_of_mem _ q1.start_mem_support
      have hw2_q : w₂ ∈ q.support := by
        have : w₂ ∈ q.reverse.support := by
          rw [hqr_eq]; exact List.mem_cons_of_mem _ q2.start_mem_support
        rwa [SimpleGraph.Walk.support_reverse, List.mem_reverse] at this
      have hw1_p : w₁ ∈ p.support := (p.mem_support_rotate_iff u hu_supp).mp hw1_q
      have hw2_p : w₂ ∈ p.support := (p.mem_support_rotate_iff u hu_supp).mp hw2_q
      have hd1 : vDepth w₁ ≤ vDepth u := hu_max w₁ (List.mem_toFinset.mpr hw1_p)
      have hd2 : vDepth w₂ ≤ vDepth u := hu_max w₂ (List.mem_toFinset.mpr hw2_p)
      have hpar_eq : ∀ w, (treeOfF f).Adj u w → vDepth w ≤ vDepth u →
          ∃ a, u = some a ∧ w = vPar f a := by
        intro w hadj hdw
        rcases hadj with ⟨a, hua, hwa⟩ | ⟨b, hwb, hub⟩
        · exact ⟨a, hua, hwa⟩
        · exfalso
          have := vDepth_vPar f b
          rw [← hwb, ← hub] at this
          omega
      obtain ⟨a₁, hua1, hw1_eq⟩ := hpar_eq w₁ h1 hd1
      obtain ⟨a₂, hua2, hw2_eq⟩ := hpar_eq w₂ h2 hd2
      have ha_eq : a₁ = a₂ := Option.some.inj (hua1.symm.trans hua2)
      have hw_eq : w₁ = w₂ := by rw [hw1_eq, hw2_eq, ha_eq]
      have hnd : q.edges.Nodup := hq.edges_nodup
      have h1_edge : q.edges = s(u, w₁) :: q1.edges := by rw [hq_eq]; rfl
      have h2_edge : s(u, w₂) ∈ q1.edges := by
        have hrev_edges : q.reverse.edges = q.edges.reverse := SimpleGraph.Walk.edges_reverse q
        rw [hqr_eq, h1_edge] at hrev_edges
        simp only [SimpleGraph.Walk.edges_cons, List.reverse_cons] at hrev_edges
        have hq1_len : 2 ≤ q1.edges.length := by
          rw [SimpleGraph.Walk.length_edges]
          have : q.length = q1.length + 1 := by rw [hq_eq]; rfl
          omega
        cases hq1r : q1.edges.reverse with
        | nil =>
          have hlen_rev : q1.edges.reverse.length = q1.edges.length := List.length_reverse
          rw [hq1r] at hlen_rev
          simp only [List.length_nil] at hlen_rev
          omega
        | cons e es =>
          rw [hq1r, List.cons_append] at hrev_edges
          have he : s(u, w₂) = e := (List.cons.inj hrev_edges).1
          rw [he, ← List.mem_reverse, hq1r]
          exact List.mem_cons_self ..
      rw [h1_edge, List.nodup_cons] at hnd
      rw [← hw_eq] at h2_edge
      exact hnd.1 h2_edge

lemma treeOfF_isTree {k w : ℕ} (f : Fin k → (Fin w → Fin w)) :
    (treeOfF f).IsTree :=
  ⟨treeOfF_connected f, treeOfF_isAcyclic f⟩

-- Canonical encoding Option (Fin (k + 1) × Fin w) ≃ Fin (m + 1) when (k + 1) * w = m
noncomputable def encVert {k w m : ℕ} (hm : (k + 1) * w = m) :
    Option (Fin (k + 1) × Fin w) ≃ Fin (m + 1) :=
  Fintype.equivOfCardEq (by
    simp only [Fintype.card_option, Fintype.card_prod, Fintype.card_fin, hm])

noncomputable def finTreeOfF {k w m : ℕ} (hm : (k + 1) * w = m)
    (f : Fin k → (Fin w → Fin w)) : SimpleGraph (Fin (m + 1)) :=
  (treeOfF f).map (encVert hm).toEmbedding

noncomputable def finTreeIso {k w m : ℕ} (hm : (k + 1) * w = m)
    (f : Fin k → (Fin w → Fin w)) : treeOfF f ≃g finTreeOfF hm f :=
  SimpleGraph.Iso.map (encVert hm) (treeOfF f)

lemma finTreeOfF_isTree {k w m : ℕ} (hm : (k + 1) * w = m)
    (f : Fin k → (Fin w → Fin w)) : (finTreeOfF hm f).IsTree :=
  iso_isTree (finTreeIso hm f) (treeOfF_isTree f)

lemma finTreeOfF_mcKoneEqual {k w m : ℕ} (hm : (k + 1) * w = m)
    (f : Fin k → (Fin w → Fin w)) :
    mcKoneEqual (finTreeOfF hm f) (encVert hm none) := by
  intro i j hi hj hni hnj
  let e := finTreeIso hm f
  have hdist : ∀ u, (finTreeOfF hm f).dist (encVert hm none) (e u) = vDepth u := by
    intro u
    change (finTreeOfF hm f).dist (e none) (e u) = vDepth u
    rw [iso_dist_eq e, treeOfF_dist_none]
  have hcard_lvl : ∀ l : ℕ, 0 < l → (mcKoneLevel (finTreeOfF hm f) (encVert hm none) l).Nonempty →
      (mcKoneLevel (finTreeOfF hm f) (encVert hm none) l).ncard = w := by
    intro l hl hnl
    rcases hnl with ⟨v, hv⟩
    have hv' : (finTreeOfF hm f).dist (encVert hm none) v = l := hv
    have hv_eq : vDepth (e.symm v) = l := by
      have := hdist (e.symm v)
      rw [e.apply_symm_apply, hv'] at this
      exact this.symm
    have hl_le : l ≤ k + 1 := by
      cases hu : e.symm v with
      | none => rw [hu] at hv_eq; simp [vDepth] at hv_eq; omega
      | some a => rw [hu] at hv_eq; simp [vDepth] at hv_eq; have := a.1.isLt; omega
    have hset : mcKoneLevel (finTreeOfF hm f) (encVert hm none) l =
        Set.range (fun j : Fin w => e (some (⟨l - 1, by omega⟩, j))) := by
      ext x
      simp only [mcKoneLevel, Set.mem_ofPred_eq, Set.mem_range]
      constructor
      · intro hx
        have hdx : vDepth (e.symm x) = l := by
          have := hdist (e.symm x)
          rw [e.apply_symm_apply, hx] at this
          exact this.symm
        cases hux : e.symm x with
        | none => rw [hux] at hdx; simp [vDepth] at hdx; omega
        | some a =>
          rw [hux] at hdx
          simp only [vDepth] at hdx
          refine ⟨a.2, ?_⟩
          have ha1 : a.1 = ⟨l - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
          have hsome : some (⟨l - 1, by omega⟩, a.2) = e.symm x := by
            rw [hux, ← ha1]
          rw [hsome, e.apply_symm_apply]
      · rintro ⟨j, rfl⟩
        rw [hdist]
        simp only [vDepth]
        omega
    rw [hset, Set.ncard_range_of_injective]
    · simp
    · intro a b hab
      have := e.injective hab
      exact congrArg Prod.snd (Option.some.inj this)
  rw [hcard_lvl i hi hni, hcard_lvl j hj hnj]

-- Rooted isomorphism between treeOfF f₁ and treeOfF f₂ forces k₁ = k₂ and w₁ = w₂
lemma rootedIso_treeOfF_kw {k₁ k₂ w₁ w₂ : ℕ} (hw₁ : 1 ≤ w₁) (hw₂ : 1 ≤ w₂)
    (f₁ : Fin k₁ → (Fin w₁ → Fin w₁)) (f₂ : Fin k₂ → (Fin w₂ → Fin w₂)) :
    (∃ e : treeOfF f₁ ≃g treeOfF f₂, e none = none) →
      k₁ = k₂ ∧ w₁ = w₂ := by
  rintro ⟨e, he0⟩
  have hdepth : ∀ u, vDepth (e u) = vDepth u := by
    intro u
    rw [← treeOfF_dist_none f₂ (e u), ← he0, iso_dist_eq e, treeOfF_dist_none f₁ u]
  have hdepth_symm : ∀ u, vDepth (e.symm u) = vDepth u := by
    intro u
    have := hdepth (e.symm u)
    rw [e.apply_symm_apply] at this
    exact this.symm
  have hk : k₁ = k₂ := by
    apply le_antisymm
    · have hu := hdepth (some (⟨k₁, by omega⟩, ⟨0, by omega⟩))
      cases h : e (some (⟨k₁, by omega⟩, ⟨0, by omega⟩)) with
      | none => rw [h] at hu; simp [vDepth] at hu
      | some b => rw [h] at hu; simp [vDepth] at hu; have := b.1.isLt; omega
    · have hv := hdepth_symm (some (⟨k₂, by omega⟩, ⟨0, by omega⟩))
      cases h : e.symm (some (⟨k₂, by omega⟩, ⟨0, by omega⟩)) with
      | none => rw [h] at hv; simp [vDepth] at hv
      | some a => rw [h] at hv; simp [vDepth] at hv; have := a.1.isLt; omega
  subst hk
  refine ⟨rfl, ?_⟩
  have he0_lvl : ∀ j : Fin w₁, ∃ j' : Fin w₂, e (some (⟨0, by omega⟩, j)) = some (⟨0, by omega⟩, j') := by
    intro j
    cases h : e (some (⟨0, by omega⟩, j)) with
    | none =>
      exfalso; have := hdepth (some (⟨0, by omega⟩, j)); rw [h] at this; simp [vDepth] at this
    | some b =>
      have hb0 : b.1 = ⟨0, by omega⟩ := by
        have := hdepth (some (⟨0, by omega⟩, j)); rw [h] at this
        change b.1.val + 1 = 0 + 1 at this
        exact Fin.ext (show b.1.val = 0 by omega)
      exact ⟨b.2, by rw [← hb0]⟩
  have hes0_lvl : ∀ j : Fin w₂, ∃ j' : Fin w₁, e.symm (some (⟨0, by omega⟩, j)) = some (⟨0, by omega⟩, j') := by
    intro j
    cases h : e.symm (some (⟨0, by omega⟩, j)) with
    | none =>
      exfalso; have := hdepth_symm (some (⟨0, by omega⟩, j)); rw [h] at this; simp [vDepth] at this
    | some a =>
      have ha0 : a.1 = ⟨0, by omega⟩ := by
        have := hdepth_symm (some (⟨0, by omega⟩, j)); rw [h] at this
        change a.1.val + 1 = 0 + 1 at this
        exact Fin.ext (show a.1.val = 0 by omega)
      exact ⟨a.2, by rw [← ha0]⟩
  let bij : Fin w₁ ≃ Fin w₂ :=
    { toFun := fun j => Classical.choose (he0_lvl j)
      invFun := fun j => Classical.choose (hes0_lvl j)
      left_inv := fun j => by
        have h1 := Classical.choose_spec (he0_lvl j)
        have h2 := Classical.choose_spec (hes0_lvl (Classical.choose (he0_lvl j)))
        have h3 := congrArg e.symm h1
        rw [e.symm_apply_apply] at h3
        have h4 := h2.symm.trans h3.symm
        exact congrArg Prod.snd (Option.some.inj h4)
      right_inv := fun j => by
        have h1 := Classical.choose_spec (hes0_lvl j)
        have h2 := Classical.choose_spec (he0_lvl (Classical.choose (hes0_lvl j)))
        have h3 := congrArg e h1
        rw [e.apply_symm_apply] at h3
        have h4 := h2.symm.trans h3.symm
        exact congrArg Prod.snd (Option.some.inj h4) }
  have := Fintype.card_congr bij
  simpa using this

lemma rootedIso_same_kw_iff {k w : ℕ}
    (f₁ f₂ : Fin k → (Fin w → Fin w)) :
    (∃ e : treeOfF f₁ ≃g treeOfF f₂, e none = none) ↔
      ∃ π : Fin (k + 1) → Equiv.Perm (Fin w), π • f₁ = f₂ := by
  constructor
  · rintro ⟨e, he0⟩
    have hdepth : ∀ u, vDepth (e u) = vDepth u := by
      intro u
      rw [← treeOfF_dist_none f₂ (e u), ← he0, iso_dist_eq e, treeOfF_dist_none f₁ u]
    have hdepth_symm : ∀ u, vDepth (e.symm u) = vDepth u := by
      intro u
      have := hdepth (e.symm u)
      rw [e.apply_symm_apply] at this
      exact this.symm
    have he_some : ∀ (i : Fin (k + 1)) (j : Fin w), ∃ j', e (some (i, j)) = some (i, j') := by
      intro i j
      cases h : e (some (i, j)) with
      | none =>
        exfalso; have := hdepth (some (i, j)); rw [h] at this; simp [vDepth] at this
      | some b =>
        have hb : b.1 = i := by
          have := hdepth (some (i, j)); rw [h] at this; simp [vDepth] at this
          exact Fin.ext (by omega)
        exact ⟨b.2, by rw [← hb]⟩
    have hes_some : ∀ (i : Fin (k + 1)) (j : Fin w), ∃ j', e.symm (some (i, j)) = some (i, j') := by
      intro i j
      cases h : e.symm (some (i, j)) with
      | none =>
        exfalso; have := hdepth_symm (some (i, j)); rw [h] at this; simp [vDepth] at this
      | some a =>
        have ha : a.1 = i := by
          have := hdepth_symm (some (i, j)); rw [h] at this; simp [vDepth] at this
          exact Fin.ext (by omega)
        exact ⟨a.2, by rw [← ha]⟩
    let π : Fin (k + 1) → Equiv.Perm (Fin w) := fun i =>
      { toFun := fun j => Classical.choose (he_some i j)
        invFun := fun j => Classical.choose (hes_some i j)
        left_inv := fun j => by
          have h1 := Classical.choose_spec (he_some i j)
          have h2 := Classical.choose_spec (hes_some i (Classical.choose (he_some i j)))
          have h3 := congrArg e.symm h1
          rw [e.symm_apply_apply] at h3
          exact congrArg Prod.snd (Option.some.inj (h2.symm.trans h3.symm))
        right_inv := fun j => by
          have h1 := Classical.choose_spec (hes_some i j)
          have h2 := Classical.choose_spec (he_some i (Classical.choose (hes_some i j)))
          have h3 := congrArg e h1
          rw [e.apply_symm_apply] at h3
          exact congrArg Prod.snd (Option.some.inj (h2.symm.trans h3.symm)) }
    have hπ_eq : ∀ (i : Fin (k + 1)) (j : Fin w), e (some (i, j)) = some (i, π i j) :=
      fun i j => Classical.choose_spec (he_some i j)
    refine ⟨π, ?_⟩
    funext i j
    change π i.castSucc (f₁ i ((π i.succ)⁻¹ j)) = f₂ i j
    set j' := (π i.succ)⁻¹ j
    have hj' : π i.succ j' = j := (π i.succ).apply_symm_apply j
    have hadj1 : (treeOfF f₁).Adj (some (i.succ, j')) (some (i.castSucc, f₁ i j')) :=
      Or.inl ⟨(i.succ, j'), rfl, rfl⟩
    have hadj2 : (treeOfF f₂).Adj (some (i.succ, j)) (some (i.castSucc, π i.castSucc (f₁ i j'))) := by
      have := e.map_adj_iff.mpr hadj1
      rwa [hπ_eq i.succ j', hπ_eq i.castSucc (f₁ i j'), hj'] at this
    rcases hadj2 with ⟨a, ha, hpar⟩ | ⟨b, hb, hpar⟩
    · have ha_eq : a = (i.succ, j) := (Option.some.inj ha).symm
      rw [ha_eq] at hpar
      have hval := congrArg Prod.snd (Option.some.inj hpar)
      exact hval
    · exfalso
      have hd := vDepth_vPar f₂ b
      rw [← hb, ← hpar] at hd
      simp [vDepth] at hd
      omega
  · rintro ⟨π, rfl⟩
    let eFun : Option (Fin (k + 1) × Fin w) ≃ Option (Fin (k + 1) × Fin w) :=
      { toFun := Option.map (fun p => (p.1, π p.1 p.2))
        invFun := Option.map (fun p => (p.1, (π p.1)⁻¹ p.2))
        left_inv := fun u => by cases u <;> simp
        right_inv := fun u => by cases u <;> simp }
    have hpar_comm : ∀ a : Fin (k + 1) × Fin w,
        eFun (vPar f₁ a) = vPar (π • f₁) (a.1, π a.1 a.2) := by
      rintro ⟨⟨i, hi⟩, j⟩
      cases i with
      | zero => rfl
      | succ i =>
        let i0 : Fin k := ⟨i, by omega⟩
        change some (i0.castSucc, π i0.castSucc (f₁ i0 j)) =
          some (i0.castSucc, (π • f₁) i0 (π i0.succ j))
        simp [HSMul.hSMul, SMul.smul, treeActSMul]
    let eIso : treeOfF f₁ ≃g treeOfF (π • f₁) :=
      RelIso.mk eFun (fun {u v} => by
        constructor
        · intro h
          rcases h with ⟨a, hua, hpar⟩ | ⟨b, hvb, hpar⟩
          · cases u with
            | none => simp [eFun] at hua
            | some u' =>
              simp only [eFun, Equiv.coe_fn_mk, Option.map_some, Option.some.injEq] at hua
              left
              refine ⟨u', rfl, ?_⟩
              apply eFun.injective
              rw [hpar_comm u', hua, hpar]
          · cases v with
            | none => simp [eFun] at hvb
            | some v' =>
              simp only [eFun, Equiv.coe_fn_mk, Option.map_some, Option.some.injEq] at hvb
              right
              refine ⟨v', rfl, ?_⟩
              apply eFun.injective
              rw [hpar_comm v', hvb, hpar]
        · intro h
          rcases h with ⟨a, rfl, rfl⟩ | ⟨b, rfl, rfl⟩
          · left; exact ⟨(a.1, π a.1 a.2), rfl, hpar_comm a⟩
          · right; exact ⟨(b.1, π b.1 b.2), rfl, hpar_comm b⟩)
    exact ⟨eIso, rfl⟩

-- Part 2: Every equal-level rooted tree on Fin (m + 1) (m ≥ 1) is rooted-iso to some treeOfF f

-- In any tree G, every path from r to v has length = G.dist r v
lemma isTree_path_length_eq_dist {V : Type} {G : SimpleGraph V} (hT : G.IsTree)
    {r v : V} (p : G.Walk r v) (hp : p.IsPath) : p.length = G.dist r v := by
  obtain ⟨q, hq⟩ := (hT.1 r v).exists_walk_length_eq_dist
  have hqp : q.IsPath := q.isPath_of_length_eq_dist hq
  have heq : p = q := (hT.existsUnique_path r v).unique hp hqp
  rw [heq, hq]

-- In a tree G with root r, for any v ≠ r, there is a UNIQUE u with G.Adj u v and dist r u + 1 = dist r v!
lemma isTree_parent_unique {V : Type} {G : SimpleGraph V} (hT : G.IsTree)
    {r v : V} (hv : v ≠ r) :
    ∃! u : V, G.Adj u v ∧ G.dist r u + 1 = G.dist r v := by
  obtain ⟨p, hp⟩ := (hT.1 r v).exists_walk_length_eq_dist
  have hpp : p.IsPath := p.isPath_of_length_eq_dist hp
  cases hpr : p.reverse with
  | nil => exact absurd rfl hv
  | @cons _ u _ hadj q =>
    have hq_path : q.IsPath := by
      have hrev_path : p.reverse.IsPath := hpp.reverse
      rw [hpr] at hrev_path
      exact hrev_path.of_cons
    have hqr_path : q.reverse.IsPath := hq_path.reverse
    have hdist_u : G.dist r u = q.reverse.length :=
      (isTree_path_length_eq_dist hT q.reverse hqr_path).symm
    have hdist_v : G.dist r v = q.reverse.length + 1 := by
      rw [← hp, ← SimpleGraph.Walk.length_reverse p, hpr]
      simp [SimpleGraph.Walk.length_reverse]
    refine ⟨u, ⟨hadj.symm, by omega⟩, fun u' ⟨hadj', hdist'⟩ => ?_⟩
    obtain ⟨pu', hpu'⟩ := (hT.1 r u').exists_walk_length_eq_dist
    have hpu'_path : pu'.IsPath := pu'.isPath_of_length_eq_dist hpu'
    have hv_not : v ∉ pu'.support := by
      intro hmem
      have hle : G.dist r v ≤ pu'.length := by
        let htake := pu'.takeUntil v hmem
        have h1 : G.dist r v ≤ htake.length := SimpleGraph.dist_le htake
        have h2 : htake.length ≤ pu'.length := SimpleGraph.Walk.length_takeUntil_le_length pu' hmem
        omega
      omega
    have hwalk_path : (SimpleGraph.Walk.cons hadj'.symm pu'.reverse).IsPath := by
      rw [SimpleGraph.Walk.cons_isPath_iff]
      refine ⟨hpu'_path.reverse, ?_⟩
      rwa [SimpleGraph.Walk.support_reverse, List.mem_reverse]
    have hsame : (SimpleGraph.Walk.cons hadj'.symm pu'.reverse) = p.reverse :=
      (hT.existsUnique_path v r).unique hwalk_path hpp.reverse
    rw [hpr] at hsame
    exact (SimpleGraph.Walk.cons.inj hsame).1

lemma isTree_adj_dist_diff {V : Type} {G : SimpleGraph V} (hT : G.IsTree)
    (r u v : V) (hadj : G.Adj u v) :
    G.dist r u + 1 = G.dist r v ∨ G.dist r v + 1 = G.dist r u := by
  obtain ⟨p, hp⟩ := (hT.1 r u).exists_walk_length_eq_dist
  have hpp : p.IsPath := p.isPath_of_length_eq_dist hp
  by_cases hv : v ∈ p.support
  · let p1 := p.takeUntil v hv
    have hp1 : p1.IsPath := hpp.takeUntil hv
    have hu_not : u ∉ p1.support := by
      intro hu_in
      let hdrop := p.dropUntil v hv
      have happ : p1.append hdrop = p := SimpleGraph.Walk.take_spec p hv
      have hnd : p.support.Nodup := hpp.support_nodup
      have hvu : v ≠ u := hadj.ne'
      have hsupp : p.support = p1.support ++ hdrop.support.tail := by
        rw [← happ, SimpleGraph.Walk.support_append]
      rw [hsupp, List.nodup_append] at hnd
      have hu_tail : u ∈ hdrop.support.tail := by
        cases hde : hdrop with
        | nil => exact absurd rfl hvu
        | cons _ q =>
          simp only [SimpleGraph.Walk.support_cons, List.tail_cons]
          exact q.end_mem_support
      exact hnd.2.2 u hu_in u hu_tail rfl
    have hpath2 : (SimpleGraph.Walk.cons hadj p1.reverse).IsPath := by
      rw [SimpleGraph.Walk.cons_isPath_iff]
      refine ⟨hp1.reverse, ?_⟩
      rwa [SimpleGraph.Walk.support_reverse, List.mem_reverse]
    have hlen_eq : (SimpleGraph.Walk.cons hadj p1.reverse).length = G.dist u r :=
      isTree_path_length_eq_dist hT _ hpath2
    have hp1_len : p1.length = G.dist r v := isTree_path_length_eq_dist hT p1 hp1
    simp only [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_reverse] at hlen_eq
    rw [SimpleGraph.dist_comm, hp1_len] at hlen_eq
    right; exact hlen_eq
  · have hpath2 : (SimpleGraph.Walk.cons hadj.symm p.reverse).IsPath := by
      rw [SimpleGraph.Walk.cons_isPath_iff]
      refine ⟨hpp.reverse, ?_⟩
      rwa [SimpleGraph.Walk.support_reverse, List.mem_reverse]
    have hlen_eq : (SimpleGraph.Walk.cons hadj.symm p.reverse).length = G.dist v r :=
      isTree_path_length_eq_dist hT _ hpath2
    simp only [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_reverse, hp] at hlen_eq
    rw [SimpleGraph.dist_comm (u := v) (v := r)] at hlen_eq
    left; exact hlen_eq

-- Every level 0 ≤ i ≤ G.dist r v is nonempty in a tree (step down by parent!)
lemma exists_vertex_at_dist_le {V : Type} {G : SimpleGraph V} (hT : G.IsTree)
    (r : V) : ∀ (d : ℕ) (v : V) (i : ℕ), G.dist r v = d → i ≤ d → ∃ u : V, G.dist r u = i
  | 0, v, i, hv, hi => ⟨v, by omega⟩
  | d + 1, v, i, hv, hi => by
    by_cases hid : i = d + 1
    · exact ⟨v, by omega⟩
    · have hv_ne : v ≠ r := by
        intro h; subst h; rw [SimpleGraph.dist_self] at hv; omega
      obtain ⟨u, ⟨_, hu_dist⟩, _⟩ := isTree_parent_unique hT hv_ne
      exact exists_vertex_at_dist_le hT r d u i (by omega) (by omega)

-- Main decomposition: every equal-level rooted tree (G, r) on Fin (m + 1) (m ≥ 1)
-- is rooted-iso to (treeOfF f, none) for some w ∣ m (1 ≤ w ≤ m) and f
lemma exists_treeOfF_iso {m : ℕ} (hm : 1 ≤ m) (G : SimpleGraph (Fin (m + 1))) (r : Fin (m + 1))
    (hT : G.IsTree) (hEq : mcKoneEqual G r) :
    ∃ (w : ℕ) (_ : 1 ≤ w) (_ : w ≤ m) (_ : w ∣ m)
      (f : Fin (m / w - 1) → (Fin w → Fin w))
      (e : G ≃g treeOfF (k := m / w - 1) (w := w) f),
      e r = none := by
  obtain ⟨v_max, _, hv_max⟩ := Finset.univ.exists_max_image (fun v => G.dist r v) Finset.univ_nonempty
  set h := G.dist r v_max
  have hh_pos : 1 ≤ h := by
    have hex : ∃ v : Fin (m + 1), v ≠ r := by
      by_cases hr0 : r = ⟨0, by omega⟩
      · exact ⟨⟨1, by omega⟩, by rw [hr0]; intro h; simp at h⟩
      · exact ⟨⟨0, by omega⟩, Ne.symm hr0⟩
    obtain ⟨v, hv⟩ := hex
    have hdv : 0 < G.dist r v := (hT.1 r v).pos_dist_of_ne hv.symm
    have hle : G.dist r v ≤ h := hv_max v (Finset.mem_univ v)
    omega
  have hlvl_ne : ∀ i : ℕ, 1 ≤ i → i ≤ h → (mcKoneLevel G r i).Nonempty := by
    intro i _ hi
    obtain ⟨u, hu⟩ := exists_vertex_at_dist_le hT r h v_max i rfl hi
    exact ⟨u, hu⟩
  set w := (mcKoneLevel G r 1).ncard
  have hw_pos : 1 ≤ w := by
    have hne1 := hlvl_ne 1 (le_refl 1) hh_pos
    exact Nat.succ_le_of_lt ((Set.ncard_pos (Set.toFinite _)).mpr hne1)
  have hlvl_card : ∀ i : ℕ, 1 ≤ i → i ≤ h → (mcKoneLevel G r i).ncard = w := by
    intro i hi1 hih
    exact hEq i 1 (by omega) (by omega) (hlvl_ne i hi1 hih) (hlvl_ne 1 (le_refl 1) hh_pos)
  have hlvl0 : mcKoneLevel G r 0 = {r} := by
    ext v
    simp only [mcKoneLevel, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · intro hd0
      by_contra hne
      have := (hT.1 r v).pos_dist_of_ne (Ne.symm hne)
      omega
    · rintro rfl; exact SimpleGraph.dist_self
  have hhw : h * w = m := by
    have huniv : (Finset.univ : Finset (Fin (m + 1))) =
        (Finset.range (h + 1)).biUnion (fun i => Finset.univ.filter (fun v => G.dist r v = i)) := by
      ext v
      simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter,
        true_and, true_iff]
      exact ⟨G.dist r v, Nat.lt_succ_of_le (hv_max v (Finset.mem_univ v)), rfl⟩
    have hcard := congrArg Finset.card huniv
    rw [Finset.card_fin, Finset.card_biUnion] at hcard
    · rw [Finset.sum_range_succ'] at hcard
      have h0 : (Finset.univ.filter (fun v : Fin (m + 1) => G.dist r v = 0)).card = 1 := by
        have : Finset.univ.filter (fun v : Fin (m + 1) => G.dist r v = 0) = {r} := by
          ext v
          have hmem : v ∈ mcKoneLevel G r 0 ↔ v ∈ ({r} : Set (Fin (m + 1))) := by rw [hlvl0]
          simpa [mcKoneLevel] using hmem
        rw [this, Finset.card_singleton]
      have hpos_sum : ∑ i ∈ Finset.range h,
          (Finset.univ.filter (fun v : Fin (m + 1) => G.dist r v = i + 1)).card = h * w := by
        have hterm : ∀ i ∈ Finset.range h,
            (Finset.univ.filter (fun v : Fin (m + 1) => G.dist r v = i + 1)).card = w := by
          intro i hi
          have hi' : i < h := Finset.mem_range.mp hi
          have hc := hlvl_card (i + 1) (by omega) (by omega)
          rw [← hc]
          have hset : mcKoneLevel G r (i + 1) =
              ((Finset.univ.filter (fun v : Fin (m + 1) => G.dist r v = i + 1) : Finset _) : Set _) := by
            ext v; simp [mcKoneLevel]
          rw [hset, Set.ncard_coe_finset]
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, smul_eq_mul]
      rw [h0, hpos_sum] at hcard
      omega
    · intro i _ j _ hij
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro v h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact hij (h1.symm.trans h2)
  have hdvd : w ∣ m := ⟨h, by rw [← hhw, Nat.mul_comm]⟩
  have hwm : w ≤ m := Nat.le_of_dvd (by omega) hdvd
  have hdiv : m / w = h := by rw [← hhw, Nat.mul_div_cancel _ (by omega)]
  have hdiv_pos : 1 ≤ m / w := by omega
  set k := m / w - 1
  have hk_eq : k + 1 = h := by omega
  let eLvl : ∀ i : Fin (k + 1), Fin w ≃ {v : Fin (m + 1) // G.dist r v = i.val + 1} :=
    fun i => Fintype.equivOfCardEq (by
      rw [Fintype.card_fin, Fintype.card_subtype]
      have hc := hlvl_card (i.val + 1) (by omega) (by have := i.isLt; omega)
      have hset : mcKoneLevel G r (i.val + 1) =
          ((Finset.univ.filter (fun v : Fin (m + 1) => G.dist r v = i.val + 1) : Finset _) : Set _) := by
        ext v; simp [mcKoneLevel]
      rw [hset, Set.ncard_coe_finset] at hc
      exact hc.symm)
  let toOpt : Fin (m + 1) → Option (Fin (k + 1) × Fin w) := fun v =>
    if hd : G.dist r v = 0 then none
    else
      let i : Fin (k + 1) := ⟨G.dist r v - 1, by have := hv_max v (Finset.mem_univ v); omega⟩
      some (i, (eLvl i).symm ⟨v, by dsimp only [i]; omega⟩)
  let ofOpt : Option (Fin (k + 1) × Fin w) → Fin (m + 1) := fun u =>
    match u with
    | none => r
    | some (i, j) => (eLvl i j).val
  let eV : Fin (m + 1) ≃ Option (Fin (k + 1) × Fin w) :=
    { toFun := toOpt
      invFun := ofOpt
      left_inv := fun v => by
        dsimp only [toOpt, ofOpt]
        split_ifs with hd
        · have : v ∈ mcKoneLevel G r 0 := hd
          rw [hlvl0, Set.mem_singleton_iff] at this
          exact this.symm
        · simp
      right_inv := fun u => by
        cases u with
        | none =>
          dsimp only [toOpt, ofOpt]
          split_ifs with h0
          · rfl
          · exact absurd SimpleGraph.dist_self h0
        | some p =>
          rcases p with ⟨i, j⟩
          dsimp only [toOpt, ofOpt]
          have hd : G.dist r (eLvl i j).val = i.val + 1 := (eLvl i j).prop
          have hne : G.dist r (eLvl i j).val ≠ 0 := by omega
          split_ifs with h0
          · exact absurd h0 hne
          · congr 1
            have hgen : ∀ (i' : Fin (k + 1)) (hd' : G.dist r (eLvl i j).val = i'.val + 1),
                i' = i → (i', (eLvl i').symm ⟨(eLvl i j).val, hd'⟩) = (i, j) := by
              intro i' hd' hi'
              subst hi'
              congr 1
              exact (eLvl i').symm_apply_apply j
            exact hgen _ _ (Fin.ext (by dsimp only; omega)) }
  have hpar_ex : ∀ (i : Fin k) (j : Fin w),
      ∃! j' : Fin w, G.Adj (eLvl i.castSucc j').val (eLvl i.succ j).val := by
    intro i j
    have hv_ne : (eLvl i.succ j).val ≠ r := by
      intro heq
      have h1 := (eLvl i.succ j).prop
      rw [heq, SimpleGraph.dist_self] at h1
      omega
    obtain ⟨u, ⟨hu_adj, hu_dist⟩, hu_uniq⟩ := isTree_parent_unique hT hv_ne
    have hud : G.dist r u = i.castSucc.val + 1 := by
      have := (eLvl i.succ j).prop
      simp only [Fin.val_succ, Fin.val_castSucc] at this ⊢
      omega
    refine ⟨(eLvl i.castSucc).symm ⟨u, hud⟩, ?_, fun j' hj' => ?_⟩
    · simpa using hu_adj
    · have hu'_eq : (eLvl i.castSucc j').val = u := hu_uniq _ ⟨hj', by
        have h1 := (eLvl i.castSucc j').prop
        have h2 := (eLvl i.succ j).prop
        simp only [Fin.val_succ, Fin.val_castSucc] at h1 h2
        omega⟩
      have : eLvl i.castSucc j' = ⟨u, hud⟩ := Subtype.ext hu'_eq
      rw [← this, Equiv.symm_apply_apply]
  let f : Fin k → (Fin w → Fin w) := fun i j => Classical.choose (hpar_ex i j)
  have hf_adj : ∀ (i : Fin k) (j : Fin w),
      G.Adj (eLvl i.castSucc (f i j)).val (eLvl i.succ j).val :=
    fun i j => (Classical.choose_spec (hpar_ex i j)).1
  have hf_uniq : ∀ (i : Fin k) (j j' : Fin w),
      G.Adj (eLvl i.castSucc j').val (eLvl i.succ j).val → j' = f i j :=
    fun i j j' h => (Classical.choose_spec (hpar_ex i j)).2 j' h
  have hlvl1_adj : ∀ j : Fin w, G.Adj r (eLvl ⟨0, by omega⟩ j).val := by
    intro j
    have hv_ne : (eLvl ⟨0, by omega⟩ j).val ≠ r := by
      intro heq
      have h1 := (eLvl ⟨0, by omega⟩ j).prop
      rw [heq, SimpleGraph.dist_self] at h1
      omega
    obtain ⟨u, ⟨hu_adj, hu_dist⟩, _⟩ := isTree_parent_unique hT hv_ne
    have hdu : G.dist r u = 0 := by
      have h1 := (eLvl ⟨0, by omega⟩ j).prop
      dsimp only at h1; omega
    have hur : u = r := by
      have : u ∈ mcKoneLevel G r 0 := hdu
      rwa [hlvl0, Set.mem_singleton_iff] at this
    rw [hur] at hu_adj
    exact hu_adj
  have hofOpt_adj : ∀ u v : Option (Fin (k + 1) × Fin w),
      (treeOfF f).Adj u v ↔ G.Adj (ofOpt u) (ofOpt v) := by
    have hdir : ∀ (a : Fin (k + 1) × Fin w), G.Adj (ofOpt (vPar f a)) (ofOpt (some a)) := by
      rintro ⟨⟨i, hi⟩, j⟩
      cases i with
      | zero => exact hlvl1_adj j
      | succ i => exact hf_adj ⟨i, by omega⟩ j
    intro u v
    constructor
    · intro h
      rcases h with ⟨a, rfl, rfl⟩ | ⟨b, rfl, rfl⟩
      · exact (hdir a).symm
      · exact hdir b
    · intro hadj
      have hdist_u : ∀ x : Option (Fin (k + 1) × Fin w), G.dist r (ofOpt x) = vDepth x := by
        intro x
        cases x with
        | none => exact SimpleGraph.dist_self
        | some p => exact (eLvl p.1 p.2).prop
      have hdiff := isTree_adj_dist_diff hT r (ofOpt u) (ofOpt v) hadj
      rw [hdist_u u, hdist_u v] at hdiff
      rcases hdiff with hlt | hgt
      · cases v with
        | none => simp [vDepth] at hlt
        | some b =>
          right
          refine ⟨b, rfl, ?_⟩
          rcases b with ⟨⟨i, hi⟩, j⟩
          cases i with
          | zero =>
            cases u with
            | none => rfl
            | some a => simp [vDepth] at hlt
          | succ i =>
            cases u with
            | none => simp [vDepth] at hlt
            | some a =>
              let i0 : Fin k := ⟨i, by omega⟩
              have ha1 : a.1 = i0.castSucc := by
                simp only [vDepth] at hlt
                exact Fin.ext (show a.1.val = i by omega)
              have ha2 : a.2 = f i0 j := by
                have hadj' : G.Adj (eLvl i0.castSucc a.2).val (eLvl i0.succ j).val := by
                  have h1 : (eLvl i0.castSucc a.2).val = ofOpt (some a) := by
                    change (eLvl i0.castSucc a.2).val = (eLvl a.1 a.2).val
                    rw [ha1]
                  rw [h1]; exact hadj
                exact hf_uniq i0 j a.2 hadj'
              change some a = some (i0.castSucc, f i0 j)
              congr 1
              exact Prod.ext ha1 ha2
      · cases u with
        | none => simp [vDepth] at hgt
        | some a =>
          left
          refine ⟨a, rfl, ?_⟩
          rcases a with ⟨⟨i, hi⟩, j⟩
          cases i with
          | zero =>
            cases v with
            | none => rfl
            | some b => simp [vDepth] at hgt
          | succ i =>
            cases v with
            | none => simp [vDepth] at hgt
            | some b =>
              let i0 : Fin k := ⟨i, by omega⟩
              have hb1 : b.1 = i0.castSucc := by
                simp only [vDepth] at hgt
                exact Fin.ext (show b.1.val = i by omega)
              have hb2 : b.2 = f i0 j := by
                have hadj' : G.Adj (eLvl i0.castSucc b.2).val (eLvl i0.succ j).val := by
                  have h1 : (eLvl i0.castSucc b.2).val = ofOpt (some b) := by
                    change (eLvl i0.castSucc b.2).val = (eLvl b.1 b.2).val
                    rw [hb1]
                  rw [h1]; exact hadj.symm
                exact hf_uniq i0 j b.2 hadj'
              change some b = some (i0.castSucc, f i0 j)
              congr 1
              exact Prod.ext hb1 hb2
  let eIso : G ≃g treeOfF f :=
    RelIso.mk eV (fun {x y} => by
      have h := hofOpt_adj (eV x) (eV y)
      change (treeOfF f).Adj (eV x) (eV y) ↔ G.Adj x y
      rw [h]
      have hx : ofOpt (eV x) = x := eV.left_inv x
      have hy : ofOpt (eV y) = y := eV.left_inv y
      rw [hx, hy])
  refine ⟨w, hw_pos, hwm, hdvd, f, eIso, ?_⟩
  change toOpt r = none
  dsimp only [toOpt]
  split_ifs with h0
  · rfl
  · exact absurd SimpleGraph.dist_self h0

-- Case n = 1
lemma mcKoneCount_one : mcKoneCount 1 = 1 := by
  unfold mcKoneCount
  have hcls : mcKoneClasses 1 = {Set.univ} := by
    ext s
    simp only [mcKoneClasses, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨G, r, _, _, rfl⟩
      ext ⟨H, r'⟩
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      have hGH : G = H := by
        ext u v
        rw [Subsingleton.elim u v]
        simp
      subst hGH
      refine ⟨SimpleGraph.Iso.refl, Subsingleton.elim r r'⟩
    · rintro rfl
      refine ⟨⊥, 0, ?_, ?_, ?_⟩
      · refine ⟨SimpleGraph.Connected.mk (fun u v => by rw [Subsingleton.elim u v]), fun v p hp => ?_⟩
        have h3 := hp.three_le_length
        cases p with
        | nil => simp at h3
        | cons hadj _ => exact hadj
      · intro i j hi _ hni _
        rcases hni with ⟨v, hv⟩
        rw [Subsingleton.elim v 0] at hv
        change (⊥ : SimpleGraph (Fin 1)).dist 0 0 = i at hv
        rw [SimpleGraph.dist_self] at hv
        omega
      · ext ⟨H, r'⟩
        simp only [Set.mem_univ, Set.mem_ofPred_eq, true_iff]
        have hH : (⊥ : SimpleGraph (Fin 1)) = H := by
          ext u v
          rw [Subsingleton.elim u v]
          simp
        subst hH
        exact ⟨SimpleGraph.Iso.refl, Subsingleton.elim 0 r'⟩
  rw [hcls, Set.ncard_singleton]

-- Relate sumDivisorsAux to Finset.sum
lemma sumDivisorsAux_eq_sum (m : ℕ) :
    ∀ b : ℕ, sumDivisorsAux m b =
      ∑ w ∈ (Finset.Icc 1 b).filter (· ∣ m), burnsideTHW (m / w) w
  | 0 => by simp [sumDivisorsAux]
  | b + 1 => by
    unfold sumDivisorsAux
    dsimp only
    rw [sumDivisorsAux_eq_sum m b]
    have hIcc : (Finset.Icc 1 (b + 1)).filter (· ∣ m) =
        if b + 1 ∣ m then insert (b + 1) ((Finset.Icc 1 b).filter (· ∣ m))
        else (Finset.Icc 1 b).filter (· ∣ m) := by
      ext x
      split_ifs with hdvd
      · simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert]
        constructor
        · rintro ⟨⟨h1, h2⟩, hx⟩
          rcases Nat.eq_or_lt_of_le h2 with rfl | hlt
          · exact Or.inl rfl
          · exact Or.inr ⟨⟨h1, by omega⟩, hx⟩
        · rintro (rfl | ⟨⟨h1, h2⟩, hx⟩)
          · exact ⟨⟨by omega, le_refl _⟩, hdvd⟩
          · exact ⟨⟨h1, by omega⟩, hx⟩
      · simp only [Finset.mem_filter, Finset.mem_Icc]
        constructor
        · rintro ⟨⟨h1, h2⟩, hx⟩
          have hne : x ≠ b + 1 := fun heq => hdvd (heq ▸ hx)
          exact ⟨⟨h1, by omega⟩, hx⟩
        · rintro ⟨⟨h1, h2⟩, hx⟩
          exact ⟨⟨h1, by omega⟩, hx⟩
    have hnot : b + 1 ∉ (Finset.Icc 1 b).filter (· ∣ m) := by
      simp only [Finset.mem_filter, Finset.mem_Icc]
      omega
    rw [hIcc]
    by_cases hdvd : b + 1 ∣ m
    · have hbeq : Nat.beq (Nat.mod m (b + 1)) 0 = true := by
        change (m % (b + 1) == 0) = true
        simp [Nat.mod_eq_zero_of_dvd hdvd]
      rw [hbeq, ite_eq_left_iff.mpr (fun h => absurd hdvd h), Finset.sum_insert hnot]
      rfl
    · have hbeq : Nat.beq (Nat.mod m (b + 1)) 0 = false := by
        change (m % (b + 1) == 0) = false
        rw [beq_eq_false_iff_ne]
        intro h0
        exact hdvd (Nat.dvd_of_mod_eq_zero h0)
      rw [hbeq, ite_eq_right_iff.mpr (fun h => absurd h hdvd)]
      simp

-- Case n = m + 1 with m ≥ 1
lemma mcKoneCount_succ (m : ℕ) (hm : 1 ≤ m) :
    mcKoneCount (m + 1) = sumDivisorsAux m m := by
  rw [sumDivisorsAux_eq_sum]
  let D := (Finset.Icc 1 m).filter (· ∣ m)
  have hD_hw : ∀ w : D, (m / w.val - 1 + 1) * w.val = m := by
    intro ⟨w, hw⟩
    have hw' := Finset.mem_filter.mp hw
    have hw1 : 1 ≤ w := (Finset.mem_Icc.mp hw'.1).1
    have hwm : w ≤ m := (Finset.mem_Icc.mp hw'.1).2
    have hdiv_pos : 1 ≤ m / w := Nat.div_pos hwm (by omega)
    have hsub : m / w - 1 + 1 = m / w := by omega
    rw [hsub]
    exact Nat.div_mul_cancel hw'.2
  let mkClass : (w : D) → (Fin (m / w.val - 1) → (Fin w.val → Fin w.val)) →
      Set (SimpleGraph (Fin (m + 1)) × Fin (m + 1)) := fun w f =>
    {x | ∃ e : finTreeOfF (hD_hw w) f ≃g x.1, e (encVert (hD_hw w) none) = x.2}
  have hmk_mem : ∀ (w : D) (f : Fin (m / w.val - 1) → (Fin w.val → Fin w.val)),
      mkClass w f ∈ mcKoneClasses (m + 1) := fun w f =>
    ⟨finTreeOfF (hD_hw w) f, encVert (hD_hw w) none,
      finTreeOfF_isTree (hD_hw w) f, finTreeOfF_mcKoneEqual (hD_hw w) f, rfl⟩
  let toCls : (Σ w : D, MulAction.orbitRel.Quotient
      (Fin (m / w.val - 1 + 1) → Equiv.Perm (Fin w.val))
      (Fin (m / w.val - 1) → (Fin w.val → Fin w.val))) →
      {s // s ∈ mcKoneClasses (m + 1)} :=
    fun ⟨w, q⟩ =>
      Quotient.liftOn q (fun f => ⟨mkClass w f, hmk_mem w f⟩) (fun f₁ f₂ h => by
        rcases h with ⟨π, rfl⟩
        apply Subtype.ext
        have hiso : ∃ e : treeOfF f₂ ≃g treeOfF (π • f₂), e none = none :=
          (rootedIso_same_kw_iff f₂ (π • f₂)).mpr ⟨π, rfl⟩
        rcases hiso with ⟨e, he0⟩
        let eFin : finTreeOfF (hD_hw w) f₂ ≃g finTreeOfF (hD_hw w) (π • f₂) :=
          (finTreeIso (hD_hw w) f₂).symm.trans (e.trans (finTreeIso (hD_hw w) (π • f₂)))
        have heFin : eFin (encVert (hD_hw w) none) = encVert (hD_hw w) none := by
          change (finTreeIso (hD_hw w) (π • f₂)) (e ((finTreeIso (hD_hw w) f₂).symm (encVert (hD_hw w) none))) = _
          have h1 : (finTreeIso (hD_hw w) f₂).symm (encVert (hD_hw w) none) = none := by
            apply (finTreeIso (hD_hw w) f₂).injective
            rw [(finTreeIso (hD_hw w) f₂).apply_symm_apply]; rfl
          rw [h1, he0]; rfl
        ext ⟨H, r'⟩
        simp only [mkClass, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨e', he'⟩
          exact ⟨eFin.trans e', by
            change e' (eFin (encVert (hD_hw w) none)) = r'
            rw [heFin, he']⟩
        · rintro ⟨e', he'⟩
          exact ⟨eFin.symm.trans e', by
            change e' (eFin.symm (encVert (hD_hw w) none)) = r'
            have h1 : eFin.symm (encVert (hD_hw w) none) = encVert (hD_hw w) none := by
              apply eFin.injective; rw [eFin.apply_symm_apply, heFin]
            rw [h1, he']⟩)
  have hbij : Function.Bijective toCls := by
    constructor
    · rintro ⟨w₁, q₁⟩ ⟨w₂, q₂⟩ heq
      induction q₁ using Quotient.inductionOn with | h f₁ =>
      induction q₂ using Quotient.inductionOn with | h f₂ =>
      have hset : mkClass w₁ f₁ = mkClass w₂ f₂ := congrArg Subtype.val heq
      have hmem2 : (finTreeOfF (hD_hw w₂) f₂, encVert (hD_hw w₂) none) ∈ mkClass w₁ f₁ := by
        rw [hset]
        exact ⟨SimpleGraph.Iso.refl, rfl⟩
      rcases hmem2 with ⟨eFin, heFin⟩
      let eTree : treeOfF f₁ ≃g treeOfF f₂ :=
        (finTreeIso (hD_hw w₁) f₁).trans (eFin.trans (finTreeIso (hD_hw w₂) f₂).symm)
      have heTree : eTree none = none := by
        change (finTreeIso (hD_hw w₂) f₂).symm (eFin (encVert (hD_hw w₁) none)) = none
        rw [heFin]
        apply (finTreeIso (hD_hw w₂) f₂).injective
        rw [(finTreeIso (hD_hw w₂) f₂).apply_symm_apply]; rfl
      have hw1_pos : 1 ≤ w₁.val := (Finset.mem_Icc.mp (Finset.mem_filter.mp w₁.prop).1).1
      have hw2_pos : 1 ≤ w₂.val := (Finset.mem_Icc.mp (Finset.mem_filter.mp w₂.prop).1).1
      have hkw := rootedIso_treeOfF_kw hw1_pos hw2_pos f₁ f₂ ⟨eTree, heTree⟩
      have hw_eq : w₁ = w₂ := Subtype.ext hkw.2
      subst hw_eq
      obtain ⟨π, hπ⟩ := (rootedIso_same_kw_iff f₁ f₂).mp ⟨eTree, heTree⟩
      congr 1
      exact Quotient.sound ⟨π⁻¹, by change π⁻¹ • f₂ = f₁; rw [← hπ, inv_smul_smul]⟩
    · rintro ⟨s, ⟨G, r, hT, hEq, rfl⟩⟩
      obtain ⟨w, hw1, hwm, hdvd, f, e, her⟩ := exists_treeOfF_iso hm G r hT hEq
      have hwD : w ∈ D := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hw1, hwm⟩, hdvd⟩
      refine ⟨⟨⟨w, hwD⟩, Quotient.mk (MulAction.orbitRel _ _) f⟩, ?_⟩
      apply Subtype.ext
      let eFin : finTreeOfF (hD_hw ⟨w, hwD⟩) f ≃g G :=
        (finTreeIso (hD_hw ⟨w, hwD⟩) f).symm.trans e.symm
      have heFin : eFin (encVert (hD_hw ⟨w, hwD⟩) none) = r := by
        change e.symm ((finTreeIso (hD_hw ⟨w, hwD⟩) f).symm (encVert (hD_hw ⟨w, hwD⟩) none)) = r
        have h1 : (finTreeIso (hD_hw ⟨w, hwD⟩) f).symm (encVert (hD_hw ⟨w, hwD⟩) none) = none := by
          apply (finTreeIso (hD_hw ⟨w, hwD⟩) f).injective
          rw [(finTreeIso (hD_hw ⟨w, hwD⟩) f).apply_symm_apply]; rfl
        rw [h1]
        apply e.injective
        rw [e.apply_symm_apply, her]
      ext ⟨H, r'⟩
      simp only [toCls, Quotient.liftOn_mk, mkClass, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨e', he'⟩
        exact ⟨eFin.symm.trans e', by
          change e' (eFin.symm r) = r'
          have h1 : eFin.symm r = encVert (hD_hw ⟨w, hwD⟩) none := by
            apply eFin.injective; rw [eFin.apply_symm_apply, heFin]
          rw [h1, he']⟩
      · rintro ⟨e', he'⟩
        exact ⟨eFin.trans e', by
          change e' (eFin (encVert (hD_hw ⟨w, hwD⟩) none)) = r'
          rw [heFin, he']⟩
  unfold mcKoneCount
  rw [Set.ncard_eq_toFinset_card', ← Fintype.card_coe]
  have hcard_cls : Fintype.card (mcKoneClasses (m + 1)).toFinset =
      Fintype.card {s // s ∈ mcKoneClasses (m + 1)} :=
    Fintype.card_congr (Equiv.subtypeEquivRight (fun _ => Set.mem_toFinset))
  rw [hcard_cls, ← Fintype.card_congr (Equiv.ofBijective toCls hbij), Fintype.card_sigma]
  rw [← Finset.sum_coe_sort D (fun w => burnsideTHW (m / w) w)]
  refine Finset.sum_congr rfl (fun w _ => ?_)
  have hw1 : 1 ≤ w.val := (Finset.mem_Icc.mp (Finset.mem_filter.mp w.prop).1).1
  have hwm : w.val ≤ m := (Finset.mem_Icc.mp (Finset.mem_filter.mp w.prop).1).2
  have hdiv_pos : 1 ≤ m / w.val := Nat.div_pos hwm (by omega)
  have hsub : m / w.val - 1 + 1 = m / w.val := by omega
  rw [card_orbits_eq_burnsideTHW (m / w.val - 1) w.val hw1, hsub]

-- Master theorem: mcKoneCount n = mcKoneCalc n for all n ≥ 1!
theorem mcKoneCount_eq_mcKoneCalc (n : ℕ) (hn : 1 ≤ n) :
    mcKoneCount n = mcKoneCalc n := by
  cases n with
  | zero => omega
  | succ m =>
    cases m with
    | zero => exact mcKoneCount_one
    | succ m' => exact mcKoneCount_succ (m' + 1) (by omega)

