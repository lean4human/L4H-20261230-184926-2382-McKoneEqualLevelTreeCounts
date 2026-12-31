import P2382.Burnside
import Mathlib.GroupTheory.Perm.Centralizer
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Combinatorics.Enumerative.Partition.Basic
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Classical

-- Group action of (Fin h -> Perm (Fin w)) on (Fin (h - 1) -> (Fin w -> Fin w))
-- Note: we work directly with Fin h -> Equiv.Perm (Fin w) acting on Fin (h - 1) -> (Fin w -> Fin w)

def treeActSMul {k w : ℕ} (π : Fin (k + 1) → Equiv.Perm (Fin w))
    (f : Fin k → (Fin w → Fin w)) : Fin k → (Fin w → Fin w) :=
  fun i j => π i.castSucc (f i ((π i.succ)⁻¹ j))

instance instTreeMulAction (k w : ℕ) :
    MulAction (Fin (k + 1) → Equiv.Perm (Fin w)) (Fin k → (Fin w → Fin w)) where
  smul := treeActSMul
  one_smul f := by
    funext i j
    change (1 : Equiv.Perm (Fin w)) (f i (((1 : Equiv.Perm (Fin w))⁻¹) j)) = f i j
    simp
  mul_smul π₁ π₂ f := by
    funext i j
    change (π₁ i.castSucc * π₂ i.castSucc)
      (f i (((π₁ i.succ * π₂ i.succ)⁻¹) j)) =
      π₁ i.castSucc (π₂ i.castSucc (f i ((π₂ i.succ)⁻¹ ((π₁ i.succ)⁻¹ j))))
    simp [Equiv.Perm.mul_apply]

lemma mem_fixedBy_iff {k w : ℕ} (π : Fin (k + 1) → Equiv.Perm (Fin w))
    (f : Fin k → (Fin w → Fin w)) :
    f ∈ MulAction.fixedBy (Fin k → (Fin w → Fin w)) π ↔
      ∀ (i : Fin k) (j : Fin w),
        π i.castSucc (f i j) = f i (π i.succ j) := by
  constructor
  · intro hf i j
    have hij := congrFun (congrFun hf i) (π i.succ j)
    simpa [HSMul.hSMul, SMul.smul, treeActSMul] using hij
  · intro hf
    funext i j
    have hij := hf i ((π i.succ)⁻¹ j)
    simpa [HSMul.hSMul, SMul.smul, treeActSMul] using hij

-- Valid partition representation as strictly descending List (Nat × Nat) of (part, mult)

def IsValidPart (rem maxP : ℕ) (lam : List (ℕ × ℕ)) : Prop :=
  lam.Pairwise (fun a b => b.1 < a.1) ∧
  (∀ p ∈ lam, 1 ≤ p.1 ∧ p.1 ≤ maxP ∧ 1 ≤ p.2) ∧
  (lam.map (fun p => p.1 * p.2)).sum = rem

lemma fact_eq (n : ℕ) : fact n = n.factorial := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (n + 1) * fact n = (n + 1) * n.factorial
    rw [ih]

lemma powNat_eq (a k : ℕ) : powNat a k = a ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change a * powNat a k = a ^ (k + 1)
    rw [ih, pow_succ']

lemma addMultAux_mem (f : ℕ → List (List (ℕ × ℕ))) (d rem total : ℕ) :
    ∀ m acc lam,
      lam ∈ addMultAux f d rem total m acc ↔
        lam ∈ acc ∨ ∃ m' < m, ∃ sub ∈ f (rem - d * (total - m')), lam = (d, total - m') :: sub
  | 0, acc, lam => by simp [addMultAux]
  | m + 1, acc, lam => by
    simp only [addMultAux]
    rw [addMultAux_mem f d rem total m]
    simp only [List.mem_append, List.mem_map]
    constructor
    · rintro ((⟨sub, hsub, rfl⟩ | hacc) | ⟨m', hm', sub, hsub, rfl⟩)
      · right; exact ⟨m, Nat.lt_succ_self m, sub, hsub, rfl⟩
      · left; exact hacc
      · right; exact ⟨m', Nat.lt_succ_of_lt hm', sub, hsub, rfl⟩
    · rintro (hacc | ⟨m', hm', sub, hsub, rfl⟩)
      · left; right; exact hacc
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hm' with hlt | rfl
        · right; exact ⟨m', hlt, sub, hsub, rfl⟩
        · left; left; exact ⟨sub, hsub, rfl⟩

lemma addMultAux_nodup (f : ℕ → List (List (ℕ × ℕ))) (d rem total : ℕ)
    (hf : ∀ r, (f r).Nodup) :
    ∀ m acc, m ≤ total → acc.Nodup →
      (∀ lam ∈ acc, ∀ p ∈ lam, p.1 < d ∨ (p.1 = d ∧ p.2 < total - m + 1)) →
      (∀ r, ∀ lam ∈ f r, ∀ p ∈ lam, p.1 < d) →
      (addMultAux f d rem total m acc).Nodup
  | 0, acc, _, hacc, _, _ => hacc
  | m + 1, acc, hm, hacc, hacc_lt, hf_lt => by
    simp only [addMultAux]
    apply addMultAux_nodup f d rem total hf m _ (by omega)
    · rw [List.nodup_append]
      refine ⟨(hf _).map (fun a b h => by injection h), hacc, ?_⟩
      intro x hx y hy hxy
      subst hxy
      rw [List.mem_map] at hx
      rcases hx with ⟨sub, _, rfl⟩
      have h1 := hacc_lt _ hy (d, total - m) (List.mem_cons_self ..)
      rcases h1 with hlt | ⟨_, hlt⟩ <;> omega
    · intro lam hlam p hp
      rw [List.mem_append, List.mem_map] at hlam
      rcases hlam with ⟨sub, hsub, rfl⟩ | hacc'
      · rcases List.mem_cons.mp hp with rfl | hp'
        · right; refine ⟨rfl, ?_⟩; change total - m < total - m + 1; omega
        · left; exact hf_lt _ sub hsub p hp'
      · rcases hacc_lt lam hacc' p hp with h1 | ⟨h1, h2⟩
        · left; exact h1
        · right; exact ⟨h1, by omega⟩
    · exact hf_lt

lemma genPartsFuel_mem :
    ∀ fuel rem maxP lam, maxP < fuel →
      (lam ∈ genPartsFuel fuel rem maxP ↔ IsValidPart rem maxP lam)
  | 0, _, _, _, h => by omega
  | fuel + 1, 0, maxP, lam, _ => by
    simp only [genPartsFuel, List.mem_singleton, IsValidPart]
    constructor
    · rintro rfl; simp
    · rintro ⟨_, hbounds, hsum⟩
      cases lam with
      | nil => rfl
      | cons p ps =>
        simp only [List.map_cons, List.sum_cons] at hsum
        have hp := hbounds p (List.mem_cons_self ..)
        have : 1 ≤ p.1 * p.2 := Nat.mul_pos (by omega) (by omega)
        omega
  | fuel + 1, rem + 1, 0, lam, _ => by
    simp only [genPartsFuel, List.not_mem_nil, false_iff, IsValidPart]
    rintro ⟨_, hbounds, hsum⟩
    cases lam with
    | nil => simp at hsum
    | cons p ps =>
      have hp := hbounds p (List.mem_cons_self ..)
      omega
  | fuel + 1, rem + 1, maxP + 1, lam, hfuel => by
    simp only [genPartsFuel]
    rw [addMultAux_mem]
    set d := maxP + 1
    set total := (rem + 1) / d
    have hdiv_eq : (rem + 1).div d = total := rfl
    simp only [hdiv_eq]
    constructor
    · rintro (hno | ⟨m', hm', sub, hsub, rfl⟩)
      · rw [genPartsFuel_mem fuel (rem + 1) maxP lam (by omega)] at hno
        exact ⟨hno.1, fun p hp => by have := hno.2.1 p hp; omega, hno.2.2⟩
      · have hsub' := (genPartsFuel_mem fuel (rem + 1 - d * (total - m')) maxP sub (by omega)).mp hsub
        refine ⟨List.pairwise_cons.mpr ⟨?_, hsub'.1⟩, ?_, ?_⟩
        · intro b hb; have := hsub'.2.1 b hb; omega
        · intro p hp
          rcases List.mem_cons.mp hp with rfl | hp'
          · refine ⟨by omega, le_refl _, by omega⟩
          · have := hsub'.2.1 p hp'; omega
        · simp only [List.map_cons, List.sum_cons, hsub'.2.2]
          have hle : d * (total - m') ≤ rem + 1 := by
            have h1 : d * total ≤ rem + 1 := Nat.mul_div_le (rem + 1) d
            have h2 : d * (total - m') ≤ d * total := Nat.mul_le_mul_left d (Nat.sub_le total m')
            omega
          omega
    · rintro ⟨hpw, hbounds, hsum⟩
      cases lam with
      | nil => simp at hsum
      | cons p ps =>
        have hp := hbounds p (List.mem_cons_self ..)
        by_cases hpd : p.1 = d
        · right
          have hpw_ps := (List.pairwise_cons.mp hpw).2
          have hgt_ps := (List.pairwise_cons.mp hpw).1
          simp only [List.map_cons, List.sum_cons] at hsum
          have hmul_le : d * p.2 ≤ rem + 1 := by rw [← hpd]; omega
          have hp2_le : p.2 ≤ total := by
            change p.2 ≤ (rem + 1) / d
            exact (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [Nat.mul_comm]; exact hmul_le)
          refine ⟨total - p.2, by omega, ps, ?_, ?_⟩
          · rw [genPartsFuel_mem fuel _ maxP ps (by omega)]
            have hsub_eq : total - (total - p.2) = p.2 := by omega
            rw [hsub_eq]
            refine ⟨hpw_ps, ?_, ?_⟩
            · intro q hq
              have hqb := hbounds q (List.mem_cons_of_mem _ hq)
              have hqlt := hgt_ps q hq
              omega
            · rw [hpd] at hsum; omega
          · have hsub_eq : total - (total - p.2) = p.2 := by omega
            rw [hsub_eq, ← hpd]
        · left
          rw [genPartsFuel_mem fuel (rem + 1) maxP (p :: ps) (by omega)]
          refine ⟨hpw, ?_, hsum⟩
          intro q hq
          rcases List.mem_cons.mp hq with rfl | hq'
          · omega
          · have hqb := hbounds q (List.mem_cons_of_mem _ hq')
            have hqlt := (List.pairwise_cons.mp hpw).1 q hq'
            omega

lemma genPartsFuel_nodup :
    ∀ fuel rem maxP, maxP < fuel → (genPartsFuel fuel rem maxP).Nodup
  | 0, _, _, h => by omega
  | fuel + 1, 0, _, _ => by simp [genPartsFuel]
  | fuel + 1, _ + 1, 0, _ => by simp [genPartsFuel]
  | fuel + 1, rem + 1, maxP + 1, hfuel => by
    simp only [genPartsFuel]
    apply addMultAux_nodup _ (maxP + 1) (rem + 1) ((rem + 1) / (maxP + 1))
      (fun r => genPartsFuel_nodup fuel r maxP (by omega))
      ((rem + 1) / (maxP + 1))
      (genPartsFuel fuel (rem + 1) maxP)
      (le_refl _)
      (genPartsFuel_nodup fuel (rem + 1) maxP (by omega))
    · intro lam hlam p hp
      have hv := (genPartsFuel_mem fuel (rem + 1) maxP lam (by omega)).mp hlam
      left; have := hv.2.1 p hp; omega
    · intro r lam hlam p hp
      have hv := (genPartsFuel_mem fuel r maxP lam (by omega)).mp hlam
      have := hv.2.1 p hp; omega

lemma genParts_mem (w : ℕ) (lam : List (ℕ × ℕ)) :
    lam ∈ genParts w ↔ IsValidPart w w lam :=
  genPartsFuel_mem (w + 1) w w lam (Nat.lt_succ_self w)

lemma genParts_nodup (w : ℕ) : (genParts w).Nodup :=
  genPartsFuel_nodup (w + 1) w w (Nat.lt_succ_self w)

-- Map between List (Nat × Nat) and Multiset Nat

def toMultiset : List (ℕ × ℕ) → Multiset ℕ
  | [] => 0
  | (d, m) :: rest => Multiset.replicate m d + toMultiset rest

def stripOnes (lam : List (ℕ × ℕ)) : Multiset ℕ :=
  (toMultiset lam).filter (2 ≤ ·)

lemma count_toMultiset_of_lt {lam : List (ℕ × ℕ)} {k : ℕ}
    (hlt : ∀ p ∈ lam, p.1 < k) : (toMultiset lam).count k = 0 := by
  induction lam with
  | nil => simp [toMultiset]
  | cons p ps ih =>
    rcases p with ⟨d, m⟩
    simp only [toMultiset, Multiset.count_add, Multiset.count_replicate]
    have hd : d < k := hlt (d, m) (List.mem_cons_self ..)
    have hne : d ≠ k := by omega
    simp [hne, ih (fun q hq => hlt q (List.mem_cons_of_mem _ hq))]

lemma count_toMultiset_cons {d m : ℕ} {ps : List (ℕ × ℕ)}
    (hlt : ∀ q ∈ ps, q.1 < d) :
    (toMultiset ((d, m) :: ps)).count d = m := by
  simp [toMultiset, count_toMultiset_of_lt hlt]

lemma mem_toMultiset_iff {lam : List (ℕ × ℕ)} (hpos : ∀ p ∈ lam, 1 ≤ p.2) (x : ℕ) :
    x ∈ toMultiset lam ↔ ∃ m, (x, m) ∈ lam := by
  induction lam with
  | nil => simp [toMultiset]
  | cons p ps ih =>
    rcases p with ⟨d, m⟩
    have hm : m ≠ 0 := by have := hpos (d, m) (List.mem_cons_self ..); omega
    simp only [toMultiset, Multiset.mem_add, Multiset.mem_replicate, ne_eq, hm, not_false_eq_true,
      true_and, ih (fun q hq => hpos q (List.mem_cons_of_mem _ hq)), List.mem_cons, Prod.mk.injEq]
    constructor
    · rintro (rfl | ⟨m', h'⟩)
      · exact ⟨m, Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨m', Or.inr h'⟩
    · rintro ⟨m', ⟨rfl, rfl⟩ | h'⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨m', h'⟩

lemma sum_toMultiset (lam : List (ℕ × ℕ)) :
    (toMultiset lam).sum = (lam.map (fun p => p.1 * p.2)).sum := by
  induction lam with
  | nil => simp [toMultiset]
  | cons p ps ih =>
    rcases p with ⟨d, m⟩
    simp [toMultiset, ih, Nat.mul_comm]

lemma toMultiset_inj {lam₁ lam₂ : List (ℕ × ℕ)}
    (h1 : lam₁.Pairwise (fun a b => b.1 < a.1))
    (h2 : lam₂.Pairwise (fun a b => b.1 < a.1))
    (hp1 : ∀ p ∈ lam₁, 1 ≤ p.2) (hp2 : ∀ p ∈ lam₂, 1 ≤ p.2)
    (heq : toMultiset lam₁ = toMultiset lam₂) : lam₁ = lam₂ := by
  induction lam₁ generalizing lam₂ with
  | nil =>
    cases lam₂ with
    | nil => rfl
    | cons q qs =>
      have hq : q.1 ∈ toMultiset (q :: qs) :=
        (mem_toMultiset_iff hp2 q.1).mpr ⟨q.2, List.mem_cons_self ..⟩
      rw [← heq] at hq
      simp [toMultiset] at hq
  | cons p ps ih =>
    cases lam₂ with
    | nil =>
      have hp : p.1 ∈ toMultiset (p :: ps) :=
        (mem_toMultiset_iff hp1 p.1).mpr ⟨p.2, List.mem_cons_self ..⟩
      rw [heq] at hp
      simp [toMultiset] at hp
    | cons q qs =>
      have h1gt := (List.pairwise_cons.mp h1).1
      have h2gt := (List.pairwise_cons.mp h2).1
      have hpq : p.1 = q.1 := by
        rcases lt_trichotomy p.1 q.1 with hlt | he | hgt
        · exfalso
          have hq : q.1 ∈ toMultiset (p :: ps) := by
            rw [heq]; exact (mem_toMultiset_iff hp2 q.1).mpr ⟨q.2, List.mem_cons_self ..⟩
          obtain ⟨m', hm'⟩ := (mem_toMultiset_iff hp1 q.1).mp hq
          rcases List.mem_cons.mp hm' with hpeq | hps
          · have : (q.1, m').1 = p.1 := congrArg Prod.fst hpeq; exact absurd this (by omega)
          · have := h1gt (q.1, m') hps; omega
        · exact he
        · exfalso
          have hp : p.1 ∈ toMultiset (q :: qs) := by
            rw [← heq]; exact (mem_toMultiset_iff hp1 p.1).mpr ⟨p.2, List.mem_cons_self ..⟩
          obtain ⟨m', hm'⟩ := (mem_toMultiset_iff hp2 p.1).mp hp
          rcases List.mem_cons.mp hm' with hqeq | hqs
          · have : (p.1, m').1 = q.1 := congrArg Prod.fst hqeq; exact absurd this (by omega)
          · have := h2gt (p.1, m') hqs; omega
      have hpm : p.2 = q.2 := by
        have hc := congrArg (Multiset.count p.1) heq
        rw [count_toMultiset_cons h1gt, hpq, count_toMultiset_cons h2gt] at hc
        exact hc
      have hp_eq : p = q := Prod.ext hpq hpm
      subst hp_eq
      have htail : toMultiset ps = toMultiset qs := by
        simp only [toMultiset] at heq
        exact add_left_cancel heq
      congr 1
      exact ih (List.pairwise_cons.mp h1).2 (List.pairwise_cons.mp h2).2
        (fun x hx => hp1 x (List.mem_cons_of_mem _ hx))
        (fun x hx => hp2 x (List.mem_cons_of_mem _ hx)) htail

-- Construct canonical List (Nat × Nat) from any Multiset Nat of positive numbers
def ofMultiset (s : Multiset ℕ) : List (ℕ × ℕ) :=
  (s.toFinset.sort (· ≥ ·)).map (fun d => (d, s.count d))

lemma toMultiset_ofMultiset {s : Multiset ℕ} :
    toMultiset (ofMultiset s) = s := by
  ext x
  unfold ofMultiset
  have hnodup : (s.toFinset.sort (· ≥ ·)).Nodup := Finset.sort_nodup _ _
  have hmem_sort : ∀ d, d ∈ s.toFinset.sort (· ≥ ·) ↔ d ∈ s := by
    intro d; rw [Finset.mem_sort, Multiset.mem_toFinset]
  suffices ∀ (L : List ℕ), L.Nodup →
      (toMultiset (L.map (fun d => (d, s.count d)))).count x =
        if x ∈ L then s.count x else 0 by
    rw [this _ hnodup]
    by_cases hx : x ∈ s
    · simp [hmem_sort, hx]
    · simp [hmem_sort, hx]
  intro L hL
  induction L with
  | nil => simp [toMultiset]
  | cons a as ih =>
    have ha : a ∉ as := (List.nodup_cons.mp hL).1
    have has : as.Nodup := (List.nodup_cons.mp hL).2
    simp only [List.map_cons, toMultiset, Multiset.count_add, Multiset.count_replicate,
      ih has, List.mem_cons]
    by_cases hxa : a = x
    · subst hxa; simp [ha]
    · have hne : x ≠ a := Ne.symm hxa
      simp [hxa, hne]

lemma ofMultiset_mem_genParts {w : ℕ} {s : Multiset ℕ}
    (hpos : ∀ x ∈ s, 1 ≤ x) (hsum : s.sum = w) :
    ofMultiset s ∈ genParts w := by
  rw [genParts_mem]
  unfold ofMultiset
  refine ⟨?_, ?_, ?_⟩
  · rw [List.pairwise_map]
    have h1 : (s.toFinset.sort (· ≥ ·)).Pairwise (· ≥ ·) := Finset.pairwise_sort s.toFinset (· ≥ ·)
    have h2 : (s.toFinset.sort (· ≥ ·)).Pairwise (· ≠ ·) := Finset.sort_nodup s.toFinset (· ≥ ·)
    exact (h1.and h2).imp (fun {a b} ⟨hge, hne⟩ => by omega)
  · intro p hp
    rw [List.mem_map] at hp
    rcases hp with ⟨d, hd, rfl⟩
    rw [Finset.mem_sort, Multiset.mem_toFinset] at hd
    have hle : d ≤ s.sum := Multiset.le_sum_of_mem hd
    have hc : 0 < s.count d := Multiset.count_pos.mpr hd
    exact ⟨hpos d hd, by omega, by omega⟩
  · change ((ofMultiset s).map (fun p => p.1 * p.2)).sum = w
    rw [← sum_toMultiset, toMultiset_ofMultiset, hsum]

-- Full cycle type of a permutation on Fin w (including 1-cycles!)
def fullCycleMultiset {w : ℕ} (σ : Equiv.Perm (Fin w)) : Multiset ℕ :=
  σ.cycleType + Multiset.replicate (w - σ.cycleType.sum) 1

def fullCycleType {w : ℕ} (σ : Equiv.Perm (Fin w)) : List (ℕ × ℕ) :=
  ofMultiset (fullCycleMultiset σ)

lemma fullCycleMultiset_sum {w : ℕ} (σ : Equiv.Perm (Fin w)) :
    (fullCycleMultiset σ).sum = w := by
  unfold fullCycleMultiset
  have hle : σ.cycleType.sum ≤ w := by
    rw [Equiv.Perm.sum_cycleType]
    exact (σ.support.card_le_univ).trans (by simp)
  simp [hle]

lemma fullCycleMultiset_pos {w : ℕ} (σ : Equiv.Perm (Fin w)) :
    ∀ x ∈ fullCycleMultiset σ, 1 ≤ x := by
  intro x hx
  unfold fullCycleMultiset at hx
  rw [Multiset.mem_add] at hx
  rcases hx with h | h
  · have := Equiv.Perm.two_le_of_mem_cycleType h; omega
  · rw [Multiset.mem_replicate] at h; omega

lemma fullCycleType_mem_genParts {w : ℕ} (σ : Equiv.Perm (Fin w)) :
    fullCycleType σ ∈ genParts w :=
  ofMultiset_mem_genParts (fullCycleMultiset_pos σ) (fullCycleMultiset_sum σ)

lemma stripOnes_fullCycleType {w : ℕ} (σ : Equiv.Perm (Fin w)) :
    stripOnes (fullCycleType σ) = σ.cycleType := by
  unfold stripOnes fullCycleType
  rw [toMultiset_ofMultiset]
  unfold fullCycleMultiset
  rw [Multiset.filter_add]
  have h1 : σ.cycleType.filter (2 ≤ ·) = σ.cycleType :=
    Multiset.filter_eq_self.mpr (fun a ha => Equiv.Perm.two_le_of_mem_cycleType ha)
  have h2 : (Multiset.replicate (w - σ.cycleType.sum) 1).filter (2 ≤ ·) = 0 := by
    rw [Multiset.filter_eq_nil]
    intro a ha
    rw [Multiset.mem_replicate] at ha
    omega
  rw [h1, h2, add_zero]

lemma fullCycleType_eq_iff {w : ℕ} (σ : Equiv.Perm (Fin w))
    {lam : List (ℕ × ℕ)} (hlam : lam ∈ genParts w) :
    fullCycleType σ = lam ↔ σ.cycleType = stripOnes lam := by
  constructor
  · rintro rfl; exact (stripOnes_fullCycleType σ).symm
  · intro h
    have hv1 := (genParts_mem w (fullCycleType σ)).mp (fullCycleType_mem_genParts σ)
    have hv2 := (genParts_mem w lam).mp hlam
    apply toMultiset_inj hv1.1 hv2.1 (fun p hp => (hv1.2.1 p hp).2.2) (fun p hp => (hv2.2.1 p hp).2.2)
    rw [fullCycleType, toMultiset_ofMultiset]
    ext x
    by_cases hx2 : 2 ≤ x
    · have h1 : (fullCycleMultiset σ).count x = σ.cycleType.count x := by
        unfold fullCycleMultiset
        rw [Multiset.count_add, Multiset.count_replicate]
        have : 1 ≠ x := by omega
        simp [this]
      have h2 : (toMultiset lam).count x = (stripOnes lam).count x := by
        unfold stripOnes
        rw [Multiset.count_filter_of_pos hx2]
      rw [h1, h2, h]
    · by_cases hx0 : x = 0
      · subst hx0
        have hc1 : (fullCycleMultiset σ).count 0 = 0 :=
          Multiset.count_eq_zero.mpr (fun h0 => by have := fullCycleMultiset_pos σ 0 h0; omega)
        have hc2 : (toMultiset lam).count 0 = 0 :=
          Multiset.count_eq_zero.mpr (fun h0 => by
            obtain ⟨m, hm⟩ := (mem_toMultiset_iff (fun p hp => (hv2.2.1 p hp).2.2) 0).mp h0
            have := (hv2.2.1 (0, m) hm).1; omega)
        rw [hc1, hc2]
      · have hx1 : x = 1 := by omega
        subst hx1
        have hs1 : (fullCycleMultiset σ).sum = w := fullCycleMultiset_sum σ
        have hs2 : (toMultiset lam).sum = w := by rw [sum_toMultiset, hv2.2.2]
        have hdecomp : ∀ (s : Multiset ℕ), (∀ a ∈ s, 1 ≤ a) →
            s.sum = s.count 1 + (s.filter (2 ≤ ·)).sum := by
          intro s hs
          have hpart := Multiset.filter_add_not (fun a => 2 ≤ a) s
          have hsum := congrArg Multiset.sum hpart
          rw [Multiset.sum_add] at hsum
          have hones : (s.filter (fun a => ¬ 2 ≤ a)) = Multiset.replicate (s.count 1) 1 := by
            ext a
            by_cases ha : a = 1
            · subst ha; simp
            · simp only [Multiset.count_filter, Multiset.count_replicate, Ne.symm ha, ↓reduceIte]
              split_ifs with hlt
              · rfl
              · exact Multiset.count_eq_zero.mpr (fun hmem => by have := hs a hmem; omega)
          rw [hones, Multiset.sum_replicate, smul_eq_mul, mul_one] at hsum
          omega
        have hd1 := hdecomp (fullCycleMultiset σ) (fullCycleMultiset_pos σ)
        have hd2 := hdecomp (toMultiset lam) (fun a ha => by
          obtain ⟨m, hm⟩ := (mem_toMultiset_iff (fun p hp => (hv2.2.1 p hp).2.2) a).mp ha
          exact (hv2.2.1 (a, m) hm).1)
        have hf1 : (fullCycleMultiset σ).filter (2 ≤ ·) = σ.cycleType := by
          have := stripOnes_fullCycleType σ
          unfold stripOnes fullCycleType at this
          rwa [toMultiset_ofMultiset] at this
        rw [hs1, hf1] at hd1
        rw [hs2] at hd2
        change w = (toMultiset lam).count 1 + (stripOnes lam).sum at hd2
        rw [← h] at hd2
        omega

-- Relate classDenom to Mathlib's card_of_cycleType denominator
lemma classDenom_eq_centralizer {w : ℕ} {lam : List (ℕ × ℕ)} (hlam : lam ∈ genParts w) :
    classDenom lam =
      (w - (stripOnes lam).sum).factorial * (stripOnes lam).prod *
        ∏ d ∈ (stripOnes lam).toFinset, ((stripOnes lam).count d).factorial := by
  have hv := (genParts_mem w lam).mp hlam
  -- Generalize over strictly descending lam
  suffices ∀ (L : List (ℕ × ℕ)),
      L.Pairwise (fun a b => b.1 < a.1) →
      (∀ p ∈ L, 1 ≤ p.1 ∧ 1 ≤ p.2) →
      classDenom L =
        ((toMultiset L).count 1).factorial * (stripOnes L).prod *
          ∏ d ∈ (stripOnes L).toFinset, ((stripOnes L).count d).factorial by
    have hmain := this lam hv.1 (fun p hp => ⟨(hv.2.1 p hp).1, (hv.2.1 p hp).2.2⟩)
    have hcount1 : (toMultiset lam).count 1 = w - (stripOnes lam).sum := by
      have hs : (toMultiset lam).sum = w := by rw [sum_toMultiset, hv.2.2]
      have hpart := Multiset.filter_add_not (fun a => 2 ≤ a) (toMultiset lam)
      have hsum := congrArg Multiset.sum hpart
      rw [Multiset.sum_add] at hsum
      have hones : (toMultiset lam).filter (fun a => ¬ 2 ≤ a) =
          Multiset.replicate ((toMultiset lam).count 1) 1 := by
        ext a
        by_cases ha : a = 1
        · subst ha; simp
        · simp only [Multiset.count_filter, Multiset.count_replicate, Ne.symm ha, ↓reduceIte]
          split_ifs with hlt
          · rfl
          · exact Multiset.count_eq_zero.mpr (fun hmem => by
              obtain ⟨m, hm⟩ := (mem_toMultiset_iff (fun p hp => (hv.2.1 p hp).2.2) a).mp hmem
              have := (hv.2.1 (a, m) hm).1; omega)
      rw [hones, Multiset.sum_replicate, smul_eq_mul, mul_one] at hsum
      change (stripOnes lam).sum + (toMultiset lam).count 1 = (toMultiset lam).sum at hsum
      omega
    rw [hmain, hcount1]
  intro L hpw hpos
  induction L with
  | nil => simp [classDenom, toMultiset, stripOnes]
  | cons p ps ih =>
    rcases p with ⟨d, m⟩
    have hgt := (List.pairwise_cons.mp hpw).1
    have hpw' := (List.pairwise_cons.mp hpw).2
    have hpos' : ∀ q ∈ ps, 1 ≤ q.1 ∧ 1 ≤ q.2 := fun q hq => hpos q (List.mem_cons_of_mem _ hq)
    have hdm := hpos (d, m) (List.mem_cons_self ..)
    have ih' := ih hpw' hpos'
    simp only [classDenom, powNat_eq, fact_eq]
    change d ^ m * m.factorial * classDenom ps = _
    rw [ih']
    by_cases hd1 : d = 1
    · subst hd1
      have hps_nil : ps = [] := by
        cases ps with
        | nil => rfl
        | cons q qs =>
          have hq1 := (hpos' q (List.mem_cons_self ..)).1
          have hqlt := hgt q (List.mem_cons_self ..)
          omega
      subst hps_nil
      have hflt : (Multiset.replicate m 1).filter (2 ≤ ·) = 0 := by
        rw [Multiset.filter_eq_nil]
        intro a ha; rw [Multiset.mem_replicate] at ha; omega
      simp [toMultiset, stripOnes, hflt]
    · have hd2 : 2 ≤ d := by omega
      have hc1 : (toMultiset ((d, m) :: ps)).count 1 = (toMultiset ps).count 1 := by
        simp [toMultiset, Multiset.count_replicate, hd1]
      have hso : stripOnes ((d, m) :: ps) = Multiset.replicate m d + stripOnes ps := by
        unfold stripOnes
        rw [toMultiset, Multiset.filter_add]
        have hf : (Multiset.replicate m d).filter (2 ≤ ·) = Multiset.replicate m d :=
          Multiset.filter_eq_self.mpr (fun a ha => by rw [Multiset.mem_replicate] at ha; omega)
        rw [hf]
      have hd_not : d ∉ (stripOnes ps).toFinset := by
        rw [Multiset.mem_toFinset]
        intro hmem
        unfold stripOnes at hmem
        have hmem' := (Multiset.mem_filter.mp hmem).1
        obtain ⟨m', hm'⟩ := (mem_toMultiset_iff (fun q hq => (hpos' q hq).2) d).mp hmem'
        have := hgt (d, m') hm'; omega
      have htofin : (stripOnes ((d, m) :: ps)).toFinset = insert d (stripOnes ps).toFinset := by
        rw [hso, Multiset.toFinset_add]
        ext x
        simp only [Finset.mem_union, Multiset.mem_toFinset, Multiset.mem_replicate,
          Finset.mem_insert]
        have hm0 : m ≠ 0 := by omega
        simp [hm0]
      have hprod : (stripOnes ((d, m) :: ps)).prod = d ^ m * (stripOnes ps).prod := by
        rw [hso, Multiset.prod_add, Multiset.prod_replicate]
      have hcnt_d : (stripOnes ((d, m) :: ps)).count d = m := by
        rw [hso, Multiset.count_add, Multiset.count_replicate_self]
        have : (stripOnes ps).count d = 0 := Multiset.count_eq_zero.mpr (by
          rwa [← Multiset.mem_toFinset])
        omega
      have hfinprod :
          ∏ x ∈ (stripOnes ((d, m) :: ps)).toFinset, ((stripOnes ((d, m) :: ps)).count x).factorial =
            m.factorial * ∏ x ∈ (stripOnes ps).toFinset, ((stripOnes ps).count x).factorial := by
        rw [htofin, Finset.prod_insert hd_not, hcnt_d]
        congr 1
        refine Finset.prod_congr rfl (fun x hx => ?_)
        have hxd : x ≠ d := fun h => hd_not (h ▸ hx)
        rw [hso, Multiset.count_add, Multiset.count_replicate, ite_eq_right_iff.mpr (fun h => absurd h.symm hxd), zero_add]
      rw [hc1, hprod, hfinprod]
      ring

lemma card_fullCycleType_eq_classSize {w : ℕ} {lam : List (ℕ × ℕ)} (hlam : lam ∈ genParts w) :
    ({σ : Equiv.Perm (Fin w) | fullCycleType σ = lam} : Finset _).card = classSize w lam := by
  have hv := (genParts_mem w lam).mp hlam
  have hfilt : ({σ : Equiv.Perm (Fin w) | fullCycleType σ = lam} : Finset _) =
      ({σ : Equiv.Perm (Fin w) | σ.cycleType = stripOnes lam} : Finset _) := by
    ext σ; simp [fullCycleType_eq_iff σ hlam]
  rw [hfilt, Equiv.Perm.card_of_cycleType (Fin w) (stripOnes lam)]
  have hsum_le : (stripOnes lam).sum ≤ w := by
    have h1 : (stripOnes lam).sum ≤ (toMultiset lam).sum := by
      rcases Multiset.le_iff_exists_add.mp (Multiset.filter_le (2 ≤ ·) (toMultiset lam)) with ⟨t, ht⟩
      have hts := congrArg Multiset.sum ht
      rw [Multiset.sum_add] at hts
      change (toMultiset lam).sum = (stripOnes lam).sum + t.sum at hts
      omega
    rw [sum_toMultiset, hv.2.2] at h1
    exact h1
  have hge2 : ∀ a ∈ stripOnes lam, 2 ≤ a := fun a ha => (Multiset.mem_filter.mp ha).2
  rw [Fintype.card_fin, ite_eq_left_iff.mpr (fun h => absurd ⟨hsum_le, hge2⟩ h)]
  simp only [classSize, fact_eq]
  change w.factorial / _ = w.factorial / classDenom lam
  rw [classDenom_eq_centralizer hlam]

-- Part 2: Fixed points of sigma^c and commuting maps f with sigma ∘ f = f ∘ tau

lemma sumDivs_eq_sum {c : ℕ} (L : List (ℕ × ℕ)) :
    sumDivs c L = ((L.filter (fun p => p.1 ∣ c)).map (fun p => p.1 * p.2)).sum := by
  induction L with
  | nil => rfl
  | cons p ps ih =>
    rcases p with ⟨d, m⟩
    unfold sumDivs
    by_cases hd : d ∣ c
    · have hmod : (c.mod d).beq 0 = true := by
        change (c % d == 0) = true
        simp [Nat.mod_eq_zero_of_dvd hd]
      simp [hmod, hd, ih]
    · have hmod : (c.mod d).beq 0 = false := by
        change (c % d == 0) = false
        rw [beq_eq_false_iff_ne]
        intro h0
        exact hd (Nat.dvd_of_mod_eq_zero h0)
      simp [hmod, hd, ih]

lemma isCycle_minimalPeriod_eq {w : ℕ} {c : Equiv.Perm (Fin w)}
    (hc : c.IsCycle) {y : Fin w} (hy : y ∈ c.support) :
    Function.minimalPeriod c y = c.support.card := by
  have hord : orderOf c = c.support.card := hc.orderOf
  have hpos : 0 < c.support.card := Finset.card_pos.mpr ⟨y, hy⟩
  have hper : Function.IsPeriodicPt c c.support.card y := by
    simp only [Function.IsPeriodicPt, Function.IsFixedPt, ← Equiv.Perm.coe_pow, ← hord,
      pow_orderOf_eq_one, Equiv.Perm.coe_one, id_eq]
  have hdvd : Function.minimalPeriod c y ∣ c.support.card :=
    Function.isPeriodicPt_iff_minimalPeriod_dvd.mp hper
  have hmp_pos : 0 < Function.minimalPeriod c y :=
    Function.minimalPeriod_pos_of_mem_periodicPts (Function.mem_periodicPts.mpr ⟨c.support.card, hpos, hper⟩)
  have hle : Function.minimalPeriod c y ≤ c.support.card := Nat.le_of_dvd hpos hdvd
  by_contra hne
  have hlt : Function.minimalPeriod c y < orderOf c := by omega
  have hsupp := hc.support_pow_of_pos_of_lt_orderOf hmp_pos hlt
  have hmem : y ∈ (c ^ Function.minimalPeriod c y).support := by rwa [hsupp]
  rw [Equiv.Perm.mem_support] at hmem
  have hfix : (c ^ Function.minimalPeriod c y) y = y := by
    have hp := Function.isPeriodicPt_minimalPeriod c y
    simp only [Function.IsPeriodicPt, Function.IsFixedPt, ← Equiv.Perm.coe_pow] at hp
    exact hp
  exact hmem hfix

lemma minimalPeriod_eq_of_mem_cycleFactorsFinset {w : ℕ} {σ c : Equiv.Perm (Fin w)}
    (hc_mem : c ∈ σ.cycleFactorsFinset) {y : Fin w} (hy_c : y ∈ c.support) :
    Function.minimalPeriod σ y = c.support.card := by
  have hc_iff := Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc_mem
  have hpow : ∀ k : ℕ, (σ ^ k) y = (c ^ k) y := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih, pow_succ', Equiv.Perm.mul_apply]
      have hcy : (c ^ k) y ∈ c.support := Equiv.Perm.pow_apply_mem_support.mpr hy_c
      exact (hc_iff.2 _ hcy).symm
  have hper_iff : ∀ k : ℕ, Function.IsPeriodicPt σ k y ↔ Function.IsPeriodicPt c k y := by
    intro k
    simp only [Function.IsPeriodicPt, Function.IsFixedPt, ← Equiv.Perm.coe_pow, hpow]
  have hord_pos : 0 < c.support.card := Finset.card_pos.mpr ⟨y, hy_c⟩
  have hper_c : Function.IsPeriodicPt c c.support.card y := by
    rw [← isCycle_minimalPeriod_eq hc_iff.1 hy_c]
    exact Function.isPeriodicPt_minimalPeriod c y
  have hdvd1 : Function.minimalPeriod σ y ∣ c.support.card :=
    Function.isPeriodicPt_iff_minimalPeriod_dvd.mp ((hper_iff _).mpr hper_c)
  have hdvd2 : c.support.card ∣ Function.minimalPeriod σ y := by
    rw [← isCycle_minimalPeriod_eq hc_iff.1 hy_c]
    exact Function.isPeriodicPt_iff_minimalPeriod_dvd.mp
      ((hper_iff _).mp (Function.isPeriodicPt_minimalPeriod σ y))
  exact Nat.dvd_antisymm hdvd1 hdvd2

lemma card_minimalPeriod_eq {w : ℕ} (σ : Equiv.Perm (Fin w)) (d : ℕ) (hd : 1 ≤ d) :
    (Finset.univ.filter (fun y : Fin w => Function.minimalPeriod σ y = d)).card =
      d * (fullCycleMultiset σ).count d := by
  by_cases hd1 : d = 1
  · subst hd1
    have hfilt : Finset.univ.filter (fun y : Fin w => Function.minimalPeriod σ y = 1) =
        σ.supportᶜ := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl,
        Equiv.Perm.mem_support, not_not, Function.minimalPeriod_eq_one_iff_isFixedPt,
        Function.IsFixedPt]
    rw [hfilt, Finset.card_compl, Fintype.card_fin, one_mul]
    unfold fullCycleMultiset
    rw [Multiset.count_add, Multiset.count_replicate_self]
    have h0 : σ.cycleType.count 1 = 0 :=
      Multiset.count_eq_zero.mpr (fun h => by have := Equiv.Perm.two_le_of_mem_cycleType h; omega)
    rw [h0, zero_add, Equiv.Perm.sum_cycleType]
  · have hd2 : 2 ≤ d := by omega
    have hcnt : (fullCycleMultiset σ).count d = σ.cycleType.count d := by
      unfold fullCycleMultiset
      rw [Multiset.count_add, Multiset.count_replicate]
      have hne : 1 ≠ d := by omega
      simp [hne]
    rw [hcnt]
    let cyclesD := σ.cycleFactorsFinset.filter (fun c => c.support.card = d)
    have hcount_eq : σ.cycleType.count d = cyclesD.card := by
      unfold Equiv.Perm.cycleType
      rw [Multiset.count_map]
      simp only [Finset.card_def, cyclesD]
      congr 1
      exact Multiset.filter_congr (fun c _ => eq_comm)
    rw [hcount_eq]
    have hbiUnion : Finset.univ.filter (fun y : Fin w => Function.minimalPeriod σ y = d) =
        cyclesD.biUnion (fun c => c.support) := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, cyclesD]
      constructor
      · intro hmp
        have hmem_supp : y ∈ σ.support := by
          rw [Equiv.Perm.mem_support]
          intro hfix
          have : Function.minimalPeriod σ y = 1 :=
            Function.minimalPeriod_eq_one_iff_isFixedPt.mpr hfix
          omega
        obtain ⟨c, hc_mem, hy_c⟩ :=
          Equiv.Perm.mem_support_iff_mem_support_of_mem_cycleFactorsFinset.mp hmem_supp
        refine ⟨c, ⟨hc_mem, ?_⟩, hy_c⟩
        have := minimalPeriod_eq_of_mem_cycleFactorsFinset hc_mem hy_c
        omega
      · rintro ⟨c, ⟨hc_mem, hc_card⟩, hy_c⟩
        rw [minimalPeriod_eq_of_mem_cycleFactorsFinset hc_mem hy_c, hc_card]
    rw [hbiUnion, Finset.card_biUnion]
    · rw [Finset.sum_congr rfl (fun c hc => (Finset.mem_filter.mp hc).2)]
      simp [Nat.mul_comm, cyclesD]
    · intro c₁ hc₁ c₂ hc₂ hne
      have hd_disj := Equiv.Perm.cycleFactorsFinset_pairwise_disjoint σ
        (Finset.mem_filter.mp hc₁).1 (Finset.mem_filter.mp hc₂).1 hne
      exact Equiv.Perm.Disjoint.disjoint_support hd_disj

lemma card_fixed_pow_eq_sumDivs {w : ℕ} (σ : Equiv.Perm (Fin w)) {c : ℕ} (hc : 1 ≤ c) :
    (Finset.univ.filter (fun y : Fin w => (σ ^ c) y = y)).card =
      sumDivs c (fullCycleType σ) := by
  have hmem_iff : ∀ y : Fin w, (σ ^ c) y = y ↔ Function.minimalPeriod σ y ∣ c := by
    intro y
    rw [← Function.isPeriodicPt_iff_minimalPeriod_dvd]
    simp [Function.IsPeriodicPt, Function.IsFixedPt, Equiv.Perm.coe_pow]
  have hfilt : Finset.univ.filter (fun y : Fin w => (σ ^ c) y = y) =
      Finset.univ.filter (fun y : Fin w => Function.minimalPeriod σ y ∣ c) := by
    ext y; simp [hmem_iff]
  rw [hfilt]
  have hv := (genParts_mem w (fullCycleType σ)).mp (fullCycleType_mem_genParts σ)
  let ds := ((fullCycleType σ).filter (fun p => p.1 ∣ c)).toFinset
  have hbi : Finset.univ.filter (fun y : Fin w => Function.minimalPeriod σ y ∣ c) =
      ds.biUnion (fun p => Finset.univ.filter (fun y : Fin w => Function.minimalPeriod σ y = p.1)) := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, ds,
      List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    constructor
    · intro hdvd
      have hpos : 0 < Function.minimalPeriod σ y := by
        apply Function.minimalPeriod_pos_of_mem_periodicPts
        rw [Function.mem_periodicPts]
        exact ⟨c, by omega, by rwa [Function.isPeriodicPt_iff_minimalPeriod_dvd]⟩
      have hcnt_pos : 0 < (fullCycleMultiset σ).count (Function.minimalPeriod σ y) := by
        have hcard := card_minimalPeriod_eq σ (Function.minimalPeriod σ y) (by omega)
        have hmem_y : y ∈ Finset.univ.filter (fun z : Fin w => Function.minimalPeriod σ z = Function.minimalPeriod σ y) := by
          simp
        have hcpos : 0 < (Finset.univ.filter (fun z : Fin w => Function.minimalPeriod σ z = Function.minimalPeriod σ y)).card :=
          Finset.card_pos.mpr ⟨y, hmem_y⟩
        rw [hcard] at hcpos
        exact Nat.pos_of_mul_pos_left hcpos
      have hmem_ms : Function.minimalPeriod σ y ∈ toMultiset (fullCycleType σ) := by
        rw [fullCycleType, toMultiset_ofMultiset]
        exact Multiset.count_pos.mp hcnt_pos
      obtain ⟨m, hm⟩ := (mem_toMultiset_iff (fun p hp => (hv.2.1 p hp).2.2) _).mp hmem_ms
      exact ⟨(Function.minimalPeriod σ y, m), ⟨hm, hdvd⟩, rfl⟩
    · rintro ⟨p, ⟨_, hdvd⟩, hpeq⟩
      rwa [hpeq]
  rw [hbi, Finset.card_biUnion]
  · rw [sumDivs_eq_sum]
    have hnd : ((fullCycleType σ).filter (fun p => p.1 ∣ c)).Nodup :=
      (hv.1.imp (fun {a b} h hab => by subst hab; omega)).filter _
    rw [← List.sum_toFinset _ hnd]
    refine Finset.sum_congr rfl (fun p hp => ?_)
    have hpmem : p ∈ fullCycleType σ := (List.mem_filter.mp (List.mem_toFinset.mp hp)).1
    have hp1 : 1 ≤ p.1 := (hv.2.1 p hpmem).1
    rw [card_minimalPeriod_eq σ p.1 hp1]
    congr 1
    have : (fullCycleMultiset σ).count p.1 = (toMultiset (fullCycleType σ)).count p.1 := by
      rw [fullCycleType, toMultiset_ofMultiset]
    rw [this]
    have hcount_p : ∀ (L : List (ℕ × ℕ)), L.Pairwise (fun a b => b.1 < a.1) → p ∈ L →
        (toMultiset L).count p.1 = p.2 := by
      intro L hpw hpin
      induction L with
      | nil => simp at hpin
      | cons q qs ih =>
        have hgt := (List.pairwise_cons.mp hpw).1
        rcases List.mem_cons.mp hpin with rfl | hqs
        · exact count_toMultiset_cons hgt
        · have hlt : p.1 < q.1 := hgt p hqs
          have hne : q.1 ≠ p.1 := by omega
          simp only [toMultiset, Multiset.count_add, Multiset.count_replicate, hne, ↓reduceIte,
            zero_add]
          exact ih (List.pairwise_cons.mp hpw).2 hqs
    exact hcount_p (fullCycleType σ) hv.1 hpmem
  · intro p₁ hp₁ p₂ hp₂ hne
    have hm1 : p₁ ∈ fullCycleType σ := (List.mem_filter.mp (List.mem_toFinset.mp hp₁)).1
    have hm2 : p₂ ∈ fullCycleType σ := (List.mem_filter.mp (List.mem_toFinset.mp hp₂)).1
    have hfst : p₁.1 ≠ p₂.1 := by
      intro heq
      have huniq : ∀ (L : List (ℕ × ℕ)), L.Pairwise (fun a b => b.1 < a.1) →
          p₁ ∈ L → p₂ ∈ L → p₁.1 = p₂.1 → p₁ = p₂ := by
        intro L hpw h1 h2 he
        induction L with
        | nil => simp at h1
        | cons q qs ih =>
          have hgt := (List.pairwise_cons.mp hpw).1
          rcases List.mem_cons.mp h1 with rfl | h1' <;>
          rcases List.mem_cons.mp h2 with rfl | h2'
          · rfl
          · have := hgt p₂ h2'; omega
          · have := hgt p₁ h1'; omega
          · exact ih (List.pairwise_cons.mp hpw).2 h1' h2'
      exact hne (huniq (fullCycleType σ) hv.1 hm1 hm2 heq)
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro y hy1 hy2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy1 hy2
    exact hfst (hy1.symm.trans hy2)

-- Part 3: Commuting maps count = fixCount, Burnside grouping, and h = 2 bijection

lemma fixCount_eq_prod {lam1 lam2 : List (ℕ × ℕ)} :
    fixCount lam1 lam2 = (lam2.map (fun p => (sumDivs p.1 lam1) ^ p.2)).prod := by
  induction lam2 with
  | nil => rfl
  | cons p ps ih =>
    rcases p with ⟨c, m⟩
    change (powNat (sumDivs c lam1) m) * fixCount lam1 ps = _
    rw [powNat_eq, ih]
    rfl

lemma card_commuting_eq_fixCount {w : ℕ} (σ τ : Equiv.Perm (Fin w)) :
    Fintype.card {f : Fin w → Fin w // ∀ x, σ (f x) = f (τ x)} =
      fixCount (fullCycleType σ) (fullCycleType τ) := by
  have hbase : ∀ c : τ.cycleFactorsFinset, ∃ x : Fin w, x ∈ c.val.support := fun c =>
    (Equiv.Perm.mem_cycleFactorsFinset_iff.mp c.prop).1.nonempty_support
  let base : ∀ c : τ.cycleFactorsFinset, Fin w := fun c => Classical.choose (hbase c)
  have hbase_mem : ∀ c : τ.cycleFactorsFinset, base c ∈ c.val.support := fun c =>
    Classical.choose_spec (hbase c)
  have hex_pow : ∀ (c : τ.cycleFactorsFinset) (x : Fin w), x ∈ c.val.support →
      ∃ r : ℕ, (c.val ^ r) (base c) = x := by
    intro c x hx
    have hcyc := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp c.prop).1
    have hsc : c.val.SameCycle (base c) x :=
      hcyc.sameCycle (Equiv.Perm.mem_support.mp (hbase_mem c)) (Equiv.Perm.mem_support.mp hx)
    obtain ⟨r, _, hr⟩ := hsc.exists_pow_eq'
    exact ⟨r, hr⟩
  have htau_pow : ∀ (c : τ.cycleFactorsFinset) (r : ℕ),
      (τ ^ r) (base c) = (c.val ^ r) (base c) := by
    intro c r
    have hiff := Equiv.Perm.mem_cycleFactorsFinset_iff.mp c.prop
    induction r with
    | zero => rfl
    | succ r ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih, pow_succ', Equiv.Perm.mul_apply]
      have hmem : (c.val ^ r) (base c) ∈ c.val.support :=
        Equiv.Perm.pow_apply_mem_support.mpr (hbase_mem c)
      exact (hiff.2 _ hmem).symm
  have hcomm_pow : ∀ {f : Fin w → Fin w}, (∀ x, σ (f x) = f (τ x)) →
      ∀ (r : ℕ) (x : Fin w), f ((τ ^ r) x) = (σ ^ r) (f x) := by
    intro f hf r x
    induction r with
    | zero => rfl
    | succ r ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ← hf, ih, pow_succ', Equiv.Perm.mul_apply]
  let A := (x : (τ.supportᶜ : Finset (Fin w))) → {y : Fin w // (σ ^ 1) y = y}
  let B := (c : τ.cycleFactorsFinset) → {y : Fin w // (σ ^ c.val.support.card) y = y}
  let toAB : {f : Fin w → Fin w // ∀ x, σ (f x) = f (τ x)} → A × B := fun ⟨f, hf⟩ =>
    (fun x => ⟨f x.val, by
        simp only [pow_one, hf]
        have hx : τ x.val = x.val := by
          have := x.prop
          rw [Finset.mem_compl, Equiv.Perm.mem_support, not_not] at this
          exact this
        rw [hx]⟩,
     fun c => ⟨f (base c), by
        rw [← hcomm_pow hf c.val.support.card (base c), htau_pow c]
        have hcyc := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp c.prop).1
        rw [← hcyc.orderOf, pow_orderOf_eq_one, Equiv.Perm.coe_one, id_eq]⟩)
  let fromAB_fn : A × B → Fin w → Fin w := fun ⟨gA, gB⟩ x =>
    if hx : x ∈ τ.support then
      let hmem := Equiv.Perm.mem_support_iff_mem_support_of_mem_cycleFactorsFinset.mp hx
      let c : τ.cycleFactorsFinset := ⟨Classical.choose hmem, (Classical.choose_spec hmem).1⟩
      let r : ℕ := Classical.choose (hex_pow c x (Classical.choose_spec hmem).2)
      (σ ^ r) (gB c).val
    else
      (gA ⟨x, Finset.mem_compl.mpr hx⟩).val
  have hwd : ∀ (gA : A) (gB : B) (c : τ.cycleFactorsFinset) (r : ℕ),
      fromAB_fn (gA, gB) ((c.val ^ r) (base c)) = (σ ^ r) (gB c).val := by
    intro gA gB c r
    set x := (c.val ^ r) (base c)
    have hx_c : x ∈ c.val.support := Equiv.Perm.pow_apply_mem_support.mpr (hbase_mem c)
    have hx_tau : x ∈ τ.support :=
      Equiv.Perm.mem_support_iff_mem_support_of_mem_cycleFactorsFinset.mpr ⟨c.val, c.prop, hx_c⟩
    change (if hx : x ∈ τ.support then _ else _) = _
    split_ifs
    set hmem := Equiv.Perm.mem_support_iff_mem_support_of_mem_cycleFactorsFinset.mp hx_tau
    set c' : τ.cycleFactorsFinset := ⟨Classical.choose hmem, (Classical.choose_spec hmem).1⟩
    have hc'_eq : c' = c := by
      apply Subtype.ext
      by_contra hne
      have hdisj := Equiv.Perm.Disjoint.disjoint_support
        (Equiv.Perm.cycleFactorsFinset_pairwise_disjoint τ c'.prop c.prop hne)
      exact Finset.disjoint_left.mp hdisj (Classical.choose_spec hmem).2 hx_c
    set r' := Classical.choose (hex_pow c' x (Classical.choose_spec hmem).2)
    have hr'_eq : (c'.val ^ r') (base c') = x :=
      Classical.choose_spec (hex_pow c' x (Classical.choose_spec hmem).2)
    change (σ ^ r') (gB c').val = (σ ^ r) (gB c).val
    rw [hc'_eq] at hr'_eq ⊢
    have hcyc := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp c.prop).1
    have hfix_sig : (σ ^ c.val.support.card) (gB c).val = (gB c).val := (gB c).prop
    have hpow_mod : ∀ k : ℕ, (σ ^ k) (gB c).val = (σ ^ (k % c.val.support.card)) (gB c).val := by
      intro k
      have hk := (Nat.div_add_mod k c.val.support.card).symm
      conv_lhs => rw [hk, pow_add, Equiv.Perm.mul_apply, pow_mul]
      have hfix_mul : ∀ q : ℕ, ((σ ^ c.val.support.card) ^ q) (gB c).val = (gB c).val := by
        intro q
        induction q with
        | zero => rfl
        | succ q ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, hfix_sig]
      rw [← Equiv.Perm.mul_apply, ← pow_mul, ← pow_add, Nat.add_comm, pow_add, Equiv.Perm.mul_apply,
        pow_mul, hfix_mul]
    have hmod_eq : r' % c.val.support.card = r % c.val.support.card := by
      have hc_mod : ∀ k : ℕ, (c.val ^ k) (base c) = (c.val ^ (k % c.val.support.card)) (base c) := by
        intro k
        conv_lhs => rw [← Nat.div_add_mod k c.val.support.card, pow_add, pow_mul]
        rw [← hcyc.orderOf, pow_orderOf_eq_one, one_pow, one_mul, hcyc.orderOf]
      change (c.val ^ r') (base c) = (c.val ^ r) (base c) at hr'_eq
      rw [hc_mod r', hc_mod r] at hr'_eq
      have hpos : 0 < c.val.support.card := Finset.card_pos.mpr ⟨base c, hbase_mem c⟩
      have hinj : ∀ a b : ℕ, a < c.val.support.card → b < c.val.support.card →
          (c.val ^ a) (base c) = (c.val ^ b) (base c) → a = b := by
        intro a b ha hb hab_eq
        by_contra hne
        wlog hlt : a < b generalizing a b
        · exact this b a hb ha hab_eq.symm (Ne.symm hne) (by omega)
        have hdiff_pos : 0 < b - a := by omega
        have hdiff_lt : b - a < orderOf c.val := by rw [hcyc.orderOf]; omega
        have hfix_diff : (c.val ^ (b - a)) (base c) = base c := by
          apply (c.val ^ a).injective
          rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' (le_of_lt hlt)]
          exact hab_eq.symm
        have hsupp := hcyc.support_pow_of_pos_of_lt_orderOf hdiff_pos hdiff_lt
        have hmem_s : base c ∈ (c.val ^ (b - a)).support := by rw [hsupp]; exact hbase_mem c
        exact (Equiv.Perm.mem_support.mp hmem_s) hfix_diff
      exact hinj _ _ (Nat.mod_lt _ hpos) (Nat.mod_lt _ hpos) hr'_eq
    rw [hpow_mod r', hpow_mod r, hmod_eq]
  let fromAB : A × B → {f : Fin w → Fin w // ∀ x, σ (f x) = f (τ x)} := fun ⟨gA, gB⟩ =>
    ⟨fromAB_fn (gA, gB), fun x => by
      by_cases hx : x ∈ τ.support
      · obtain ⟨c, hc_mem, hx_c⟩ :=
          Equiv.Perm.mem_support_iff_mem_support_of_mem_cycleFactorsFinset.mp hx
        obtain ⟨r, hr⟩ := hex_pow ⟨c, hc_mem⟩ x hx_c
        have hiff := Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc_mem
        have htx : τ x = (c ^ (r + 1)) (base ⟨c, hc_mem⟩) := by
          rw [pow_succ', Equiv.Perm.mul_apply, hr, ← hiff.2 x hx_c]
        rw [htx, ← hr, hwd gA gB ⟨c, hc_mem⟩ r, hwd gA gB ⟨c, hc_mem⟩ (r + 1),
          pow_succ', Equiv.Perm.mul_apply]
      · have htx : τ x = x := by rwa [Equiv.Perm.mem_support, not_not] at hx
        rw [htx]
        change σ (if h : x ∈ τ.support then _ else _) = if h : x ∈ τ.support then _ else _
        split_ifs
        simpa [pow_one] using (gA ⟨x, Finset.mem_compl.mpr hx⟩).prop⟩
  have heqv : {f : Fin w → Fin w // ∀ x, σ (f x) = f (τ x)} ≃ A × B :=
    { toFun := toAB
      invFun := fromAB
      left_inv := fun ⟨f, hf⟩ => by
        apply Subtype.ext
        funext x
        by_cases hx : x ∈ τ.support
        · obtain ⟨c, hc_mem, hx_c⟩ :=
            Equiv.Perm.mem_support_iff_mem_support_of_mem_cycleFactorsFinset.mp hx
          obtain ⟨r, hr⟩ := hex_pow ⟨c, hc_mem⟩ x hx_c
          change fromAB_fn ((toAB ⟨f, hf⟩).1, (toAB ⟨f, hf⟩).2) x = f x
          rw [← hr, hwd _ _ ⟨c, hc_mem⟩ r]
          change (σ ^ r) (f (base ⟨c, hc_mem⟩)) = f ((c ^ r) (base ⟨c, hc_mem⟩))
          rw [← htau_pow ⟨c, hc_mem⟩ r, hcomm_pow hf r]
        · change (if h : x ∈ τ.support then _ else f x) = f x
          split_ifs
          rfl
      right_inv := fun ⟨gA, gB⟩ => by
        apply Prod.ext
        · funext x
          apply Subtype.ext
          have hx : x.val ∉ τ.support := Finset.mem_compl.mp x.prop
          change (if h : x.val ∈ τ.support then _ else (gA ⟨x.val, _⟩).val) = (gA x).val
          split_ifs
          rfl
        · funext c
          apply Subtype.ext
          have h0 := hwd gA gB c 0
          simpa [toAB, fromAB] using h0 }
  rw [Fintype.card_congr heqv, Fintype.card_prod]
  have hcardA : Fintype.card A = (sumDivs 1 (fullCycleType σ)) ^ τ.supportᶜ.card := by
    simp only [A, Fintype.card_pi, Fintype.card_subtype, Finset.prod_const, Finset.card_univ]
    rw [card_fixed_pow_eq_sumDivs σ (le_refl 1)]
    congr 1
    congr 1
    ext x
    simp
  have hcardB : Fintype.card B =
      ∏ c ∈ τ.cycleFactorsFinset, sumDivs c.support.card (fullCycleType σ) := by
    simp only [B, Fintype.card_pi, Fintype.card_subtype]
    rw [← Finset.prod_coe_sort τ.cycleFactorsFinset (fun c => sumDivs c.support.card (fullCycleType σ))]
    refine Finset.prod_congr rfl (fun c _ => ?_)
    have hpos : 1 ≤ c.val.support.card := by
      have := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp c.prop).1.two_le_card_support
      omega
    exact card_fixed_pow_eq_sumDivs σ hpos
  rw [hcardA, hcardB, fixCount_eq_prod]
  have hvτ := (genParts_mem w (fullCycleType τ)).mp (fullCycleType_mem_genParts τ)
  have hB_group :
      ∏ c ∈ τ.cycleFactorsFinset, sumDivs c.support.card (fullCycleType σ) =
        ∏ d ∈ τ.cycleType.toFinset, (sumDivs d (fullCycleType σ)) ^ (τ.cycleType.count d) := by
    rw [← Finset.prod_fiberwise_of_maps_to (g := fun c => c.support.card) (t := τ.cycleType.toFinset)]
    · refine Finset.prod_congr rfl (fun d _ => ?_)
      rw [Finset.prod_congr rfl (fun c hc => by rw [(Finset.mem_filter.mp hc).2]), Finset.prod_const]
      congr 1
      unfold Equiv.Perm.cycleType
      rw [Multiset.count_map]
      change (Multiset.filter (fun c => c.support.card = d) τ.cycleFactorsFinset.val).card =
        (Multiset.filter (fun c => d = c.support.card) τ.cycleFactorsFinset.val).card
      congr 1
      exact Multiset.filter_congr (fun c _ => eq_comm)
    · intro c hc
      rw [Multiset.mem_toFinset]
      exact Multiset.mem_map.mpr ⟨c, hc, rfl⟩
  rw [hB_group]
  have hnd : (fullCycleType τ).Nodup :=
    hvτ.1.imp (fun {a b} h hab => by subst hab; omega)
  rw [← List.prod_toFinset _ hnd]
  have hsupp_cnt : τ.supportᶜ.card = (fullCycleMultiset τ).count 1 := by
    rw [Finset.card_compl, Fintype.card_fin]
    unfold fullCycleMultiset
    rw [Multiset.count_add, Multiset.count_replicate_self]
    have h0 : τ.cycleType.count 1 = 0 :=
      Multiset.count_eq_zero.mpr (fun h => by have := Equiv.Perm.two_le_of_mem_cycleType h; omega)
    rw [h0, zero_add, Equiv.Perm.sum_cycleType]
  rw [hsupp_cnt]
  have hRHS : ∏ p ∈ (fullCycleType τ).toFinset, (sumDivs p.1 (fullCycleType σ)) ^ p.2 =
      ∏ d ∈ (fullCycleMultiset τ).toFinset,
        (sumDivs d (fullCycleType σ)) ^ ((fullCycleMultiset τ).count d) := by
    have htf : (fullCycleType τ).toFinset =
        (fullCycleMultiset τ).toFinset.image (fun d => (d, (fullCycleMultiset τ).count d)) := by
      ext p
      simp only [fullCycleType, ofMultiset, List.mem_toFinset, List.mem_map, Finset.mem_sort,
        Finset.mem_image]
    rw [htf, Finset.prod_image (fun a _ b _ hab => congrArg Prod.fst hab)]
  rw [hRHS]
  have htofin : (fullCycleMultiset τ).toFinset =
      (if (fullCycleMultiset τ).count 1 = 0 then τ.cycleType.toFinset
       else insert 1 τ.cycleType.toFinset) := by
    ext d
    split_ifs with h0
    · simp only [Multiset.mem_toFinset]
      unfold fullCycleMultiset
      rw [Multiset.mem_add]
      constructor
      · rintro (hd | hd)
        · exact hd
        · exfalso
          rw [Multiset.mem_replicate] at hd
          have : 0 < (fullCycleMultiset τ).count 1 := by
            unfold fullCycleMultiset
            rw [Multiset.count_add, Multiset.count_replicate_self]
            omega
          omega
      · exact Or.inl
    · simp only [Finset.mem_insert, Multiset.mem_toFinset]
      unfold fullCycleMultiset
      rw [Multiset.mem_add, Multiset.mem_replicate]
      constructor
      · rintro (hd | ⟨_, rfl⟩)
        · exact Or.inr hd
        · exact Or.inl rfl
      · rintro (rfl | hd)
        · right
          refine ⟨?_, rfl⟩
          intro hsub
          apply h0
          unfold fullCycleMultiset
          rw [Multiset.count_add, Multiset.count_replicate_self, hsub, add_zero]
          exact Multiset.count_eq_zero.mpr (fun h => by have := Equiv.Perm.two_le_of_mem_cycleType h; omega)
        · exact Or.inl hd
  have h1_not : 1 ∉ τ.cycleType.toFinset := by
    rw [Multiset.mem_toFinset]
    intro h; have := Equiv.Perm.two_le_of_mem_cycleType h; omega
  have hcnt_gt1 : ∀ d ∈ τ.cycleType.toFinset, (fullCycleMultiset τ).count d = τ.cycleType.count d := by
    intro d hd
    rw [Multiset.mem_toFinset] at hd
    have h2 := Equiv.Perm.two_le_of_mem_cycleType hd
    unfold fullCycleMultiset
    rw [Multiset.count_add, Multiset.count_replicate]
    have hne : 1 ≠ d := by omega
    simp [hne]
  rw [htofin]
  split_ifs with h0
  · rw [h0, pow_zero, one_mul]
    exact Finset.prod_congr rfl (fun d hd => by rw [hcnt_gt1 d hd])
  · rw [Finset.prod_insert h1_not]
    congr 1
    exact Finset.prod_congr rfl (fun d hd => by rw [hcnt_gt1 d hd])

-- Helper: Burnside DP step matches grouped sum over Fin (k + 1) -> genParts w
lemma sumList_eq_sum (L : List ℕ) : sumList L = L.sum := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    change x + sumList xs = x + xs.sum
    rw [ih]

lemma dotRow_eq_sum (lamJ : List (ℕ × ℕ)) (ps : List (List (ℕ × ℕ))) (vec : List ℕ)
    (hlen : vec.length = ps.length) :
    dotRow lamJ ps vec =
      ∑ i : Fin ps.length, (vec[i.val]'(by omega)) * fixCount ps[i.val] lamJ := by
  induction ps generalizing vec with
  | nil => cases vec <;> simp [dotRow] at hlen ⊢
  | cons p ps ih =>
    cases vec with
    | nil => simp at hlen
    | cons v vs =>
      change v * fixCount p lamJ + dotRow lamJ ps vs = _
      rw [ih vs (by simpa using hlen)]
      have hsucc := Fin.sum_univ_succ (n := ps.length)
        (fun i : Fin (ps.length + 1) =>
          ((v :: vs)[i.val]'(by rw [List.length_cons]; simp at hlen; have := i.isLt; omega)) * fixCount (p :: ps)[i.val] lamJ)
      exact hsucc.symm

lemma mapCols_length (ps : List (List (ℕ × ℕ))) (vec : List ℕ)
    (ps' : List (List (ℕ × ℕ))) (cs' : List ℕ) (hlen : cs'.length = ps'.length) :
    (mapCols ps vec ps' cs').length = ps'.length := by
  induction ps' generalizing cs' with
  | nil => cases cs' <;> simp [mapCols] at hlen ⊢
  | cons p ps' ih =>
    cases cs' with
    | nil => simp at hlen
    | cons c cs' =>
      simp [mapCols, ih cs' (by simpa using hlen)]

lemma mapCols_getElem (ps : List (List (ℕ × ℕ))) (vec : List ℕ)
    (ps' : List (List (ℕ × ℕ))) (cs' : List ℕ) (hlen : cs'.length = ps'.length)
    (i : Fin ps'.length) :
    (mapCols ps vec ps' cs')[i.val]'(by rw [mapCols_length ps vec ps' cs' hlen]; exact i.isLt) =
      dotRow ps'[i.val] ps vec * cs'[i.val]'(by omega) := by
  induction ps' generalizing cs' with
  | nil => exact Fin.elim0 i
  | cons p ps' ih =>
    cases cs' with
    | nil => simp at hlen
    | cons c cs' =>
      cases i using Fin.cases with
      | zero => rfl
      | succ j => exact ih cs' (by simpa using hlen) j

lemma stepVec_length (w : ℕ) (vec : List ℕ) :
    (stepVec (genParts w) ((genParts w).map (classSize w)) vec).length = (genParts w).length :=
  mapCols_length _ _ _ _ (by simp)

lemma stepVec_getElem {w : ℕ} (vec : List ℕ) (hlen : vec.length = (genParts w).length)
    (i : Fin (genParts w).length) :
    (stepVec (genParts w) ((genParts w).map (classSize w)) vec)[i.val]'(by
      rw [stepVec_length]; exact i.isLt) =
      classSize w (genParts w)[i.val] *
        ∑ j : Fin (genParts w).length,
          (vec[j.val]'(by omega)) * fixCount (genParts w)[j.val] (genParts w)[i.val] := by
  unfold stepVec
  rw [mapCols_getElem _ _ _ _ (by simp) i, dotRow_eq_sum _ _ _ hlen]
  simp only [List.getElem_map]
  exact Nat.mul_comm _ _

lemma iterStep_length (w : ℕ) (k : ℕ) (vec : List ℕ) (hlen : vec.length = (genParts w).length) :
    (iterStep (genParts w) ((genParts w).map (classSize w)) k vec).length = (genParts w).length := by
  induction k generalizing vec with
  | zero => exact hlen
  | succ k ih => exact ih _ (stepVec_length w vec)

lemma iterStep_getElem_eq_sum {w : ℕ} (k : ℕ) (i : Fin (genParts w).length) :
    (iterStep (genParts w) ((genParts w).map (classSize w)) k
      ((genParts w).map (classSize w)))[i.val]'(by
        rw [iterStep_length w k _ (by simp)]; exact i.isLt) =
      ∑ π : Fin (k + 1) → Equiv.Perm (Fin w) with
          fullCycleType (π ⟨k, by omega⟩) = (genParts w)[i.val],
        ∏ j : Fin k, fixCount (fullCycleType (π j.castSucc)) (fullCycleType (π j.succ)) := by
  induction k generalizing i with
  | zero =>
    have hprod0 : ∀ π : Fin 1 → Equiv.Perm (Fin w),
        (∏ j : Fin 0, fixCount (fullCycleType (π j.castSucc)) (fullCycleType (π j.succ))) = 1 :=
      fun _ => Finset.prod_empty
    simp_rw [hprod0]
    simp only [iterStep, List.getElem_map, Finset.sum_const, smul_eq_mul, mul_one]
    have hmem : (genParts w)[i.val] ∈ genParts w := List.getElem_mem i.isLt
    rw [← card_fullCycleType_eq_classSize hmem]
    refine Finset.card_bij (fun (σ : Equiv.Perm (Fin w)) _ => fun (_ : Fin 1) => σ) ?_ ?_ ?_
    · intro σ hσ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
      exact hσ
    · intro σ₁ _ σ₂ _ h
      exact congrFun h 0
    · intro π hπ
      refine ⟨π 0, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
        exact hπ
      · funext j; fin_cases j; rfl
  | succ k ih =>
    have hiter_succ : ∀ (m : ℕ) (v : List ℕ),
        iterStep (genParts w) ((genParts w).map (classSize w)) (m + 1) v =
          stepVec (genParts w) ((genParts w).map (classSize w))
            (iterStep (genParts w) ((genParts w).map (classSize w)) m v) := by
      intro m
      induction m with
      | zero => intro v; rfl
      | succ m ihm =>
        intro v
        change iterStep _ _ (m + 1) (stepVec _ _ v) = _
        exact ihm (stepVec _ _ v)
    have hget : (iterStep (genParts w) ((genParts w).map (classSize w)) (k + 1)
        ((genParts w).map (classSize w)))[i.val]'(by rw [iterStep_length w (k + 1) _ (by simp)]; exact i.isLt) =
        (stepVec (genParts w) ((genParts w).map (classSize w))
          (iterStep (genParts w) ((genParts w).map (classSize w)) k
            ((genParts w).map (classSize w))))[i.val]'(by rw [stepVec_length]; exact i.isLt) := by
      congr 1
      exact hiter_succ k _
    rw [hget, stepVec_getElem _ (iterStep_length w k _ (by simp)) i]
    simp_rw [ih]
    have hsplit :
        (∑ π : Fin (k + 2) → Equiv.Perm (Fin w) with
            fullCycleType (π ⟨k + 1, by omega⟩) = (genParts w)[i.val],
          ∏ j : Fin (k + 1), fixCount (fullCycleType (π j.castSucc)) (fullCycleType (π j.succ))) =
        (∑ σ : Equiv.Perm (Fin w) with fullCycleType σ = (genParts w)[i.val],
          ∑ π' : Fin (k + 1) → Equiv.Perm (Fin w),
            (∏ j : Fin k, fixCount (fullCycleType (π' j.castSucc)) (fullCycleType (π' j.succ))) *
              fixCount (fullCycleType (π' ⟨k, by omega⟩)) (fullCycleType σ)) := by
      rw [← Finset.sum_product']
      refine Finset.sum_bij
        (fun π _ => (π ⟨k + 1, by omega⟩, fun j : Fin (k + 1) => π j.castSucc))
        ?_ ?_ ?_ ?_
      · intro π hπ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product] at hπ ⊢
        exact ⟨hπ, trivial⟩
      · intro π₁ _ π₂ _ h
        have h1 : π₁ ⟨k + 1, by omega⟩ = π₂ ⟨k + 1, by omega⟩ := congrArg Prod.fst h
        have h2 := congrArg Prod.snd h
        funext j
        by_cases hj : j.val < k + 1
        · exact congrFun h2 ⟨j.val, hj⟩
        · have hjlt : j.val < k + 2 := j.isLt
          have hjeq : j = ⟨k + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
          rw [hjeq]; exact h1
      · intro ⟨σ, π'⟩ hp
        simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and, and_true] at hp
        refine ⟨fun j => if hj : j.val < k + 1 then π' ⟨j.val, hj⟩ else σ, ?_, ?_⟩
        · simp [hp]
        · apply Prod.ext
          · simp
          · funext j; simp [j.isLt]
      · intro π _
        rw [Fin.prod_univ_castSucc]
        rfl
    rw [hsplit]
    have hinner : ∀ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin w) => fullCycleType σ = (genParts w)[i.val]),
        (∑ π' : Fin (k + 1) → Equiv.Perm (Fin w),
          (∏ j : Fin k, fixCount (fullCycleType (π' j.castSucc)) (fullCycleType (π' j.succ))) *
            fixCount (fullCycleType (π' ⟨k, by omega⟩)) (fullCycleType σ)) =
        ∑ j : Fin (genParts w).length,
          (∑ π' : Fin (k + 1) → Equiv.Perm (Fin w) with
              fullCycleType (π' ⟨k, by omega⟩) = (genParts w)[j.val],
            ∏ r : Fin k, fixCount (fullCycleType (π' r.castSucc)) (fullCycleType (π' r.succ))) *
            fixCount (genParts w)[j.val] (genParts w)[i.val] := by
      intro σ hσ
      have hσeq : fullCycleType σ = (genParts w)[i.val] := (Finset.mem_filter.mp hσ).2
      rw [hσeq]
      have hfiber : ∀ π' : Fin (k + 1) → Equiv.Perm (Fin w),
          ∃! j : Fin (genParts w).length, fullCycleType (π' ⟨k, by omega⟩) = (genParts w)[j.val] := by
        intro π'
        obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.mp (fullCycleType_mem_genParts (π' ⟨k, by omega⟩))
        refine ⟨⟨j, hj⟩, hjeq.symm, fun j' hj' => ?_⟩
        apply Fin.ext
        exact (List.Nodup.getElem_inj_iff (genParts_nodup w)).mp (hj'.symm.trans hjeq.symm)
      rw [← Finset.sum_fiberwise_of_maps_to
        (g := fun π' => Classical.choose (hfiber π'))
        (t := (Finset.univ : Finset (Fin (genParts w).length)))
        (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [Finset.sum_mul]
      have hfilt_eq : Finset.univ.filter (fun π' => Classical.choose (hfiber π') = j) =
          Finset.univ.filter (fun π' : Fin (k + 1) → Equiv.Perm (Fin w) =>
            fullCycleType (π' ⟨k, by omega⟩) = (genParts w)[j.val]) := by
        ext π'
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro hc; rw [← hc]; exact (Classical.choose_spec (hfiber π')).1
        · intro heq; exact ((Classical.choose_spec (hfiber π')).2 j heq).symm
      rw [hfilt_eq]
      refine Finset.sum_congr rfl (fun π' hπ' => ?_)
      rw [(Finset.mem_filter.mp hπ').2]
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul,
      card_fullCycleType_eq_classSize (List.getElem_mem i.isLt)]

-- Burnside identity for any k, w:
-- (w!)^(k+1) * |Orbits| = sumList (iterStep ps cs k cs)
lemma card_orbits_mul_eq_burnside_sum (k w : ℕ) :
    Fintype.card (MulAction.orbitRel.Quotient (Fin (k + 1) → Equiv.Perm (Fin w))
      (Fin k → (Fin w → Fin w))) * (w.factorial ^ (k + 1)) =
      sumList (iterStep (genParts w) ((genParts w).map (classSize w)) k
        ((genParts w).map (classSize w))) := by
  have hburn := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group
    (Fin (k + 1) → Equiv.Perm (Fin w)) (Fin k → (Fin w → Fin w))
  have hcardG : Fintype.card (Fin (k + 1) → Equiv.Perm (Fin w)) = w.factorial ^ (k + 1) := by
    simp [Fintype.card_perm]
  rw [hcardG] at hburn
  rw [← hburn]
  have hfix_card : ∀ π : Fin (k + 1) → Equiv.Perm (Fin w),
      Fintype.card (MulAction.fixedBy (Fin k → (Fin w → Fin w)) π) =
        ∏ j : Fin k, fixCount (fullCycleType (π j.castSucc)) (fullCycleType (π j.succ)) := by
    intro π
    have heqv : MulAction.fixedBy (Fin k → (Fin w → Fin w)) π ≃
        ∀ j : Fin k,
          {g : Fin w → Fin w // ∀ x : Fin w, π j.castSucc (g x) = g (π j.succ x)} :=
      { toFun := fun ⟨f, hf⟩ j => ⟨f j, (mem_fixedBy_iff π f).mp hf j⟩
        invFun := fun g => ⟨fun j => (g j).val, (mem_fixedBy_iff π _).mpr (fun j => (g j).prop)⟩
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun _ => rfl }
    rw [Fintype.card_congr heqv, Fintype.card_pi]
    refine Finset.prod_congr rfl (fun j _ => ?_)
    exact card_commuting_eq_fixCount (π j.castSucc) (π j.succ)
  simp_rw [hfix_card]
  rw [sumList_eq_sum]
  set v := iterStep (genParts w) ((genParts w).map (classSize w)) k
    ((genParts w).map (classSize w))
  have hvlen : v.length = (genParts w).length := iterStep_length w k _ (by simp)
  rw [← Fin.sum_univ_getElem v]
  have hsum_eq : ∑ i : Fin v.length, v[i.val] =
      ∑ i : Fin (genParts w).length, v[i.val]'(by omega) :=
    Fintype.sum_equiv (finCongr hvlen) _ _ (fun _ => rfl)
  rw [hsum_eq]
  simp_rw [v, iterStep_getElem_eq_sum k]
  have hfiber : ∀ π : Fin (k + 1) → Equiv.Perm (Fin w),
      ∃! i : Fin (genParts w).length, fullCycleType (π ⟨k, by omega⟩) = (genParts w)[i.val] := by
    intro π
    obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.mp (fullCycleType_mem_genParts (π ⟨k, by omega⟩))
    refine ⟨⟨j, hj⟩, hjeq.symm, fun j' hj' => ?_⟩
    apply Fin.ext
    exact (List.Nodup.getElem_inj_iff (genParts_nodup w)).mp (hj'.symm.trans hjeq.symm)
  rw [← Finset.sum_fiberwise_of_maps_to
    (g := fun π => Classical.choose (hfiber π))
    (t := (Finset.univ : Finset (Fin (genParts w).length)))
    (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  have hfilt : Finset.univ.filter (fun π => Classical.choose (hfiber π) = i) =
      Finset.univ.filter (fun π : Fin (k + 1) → Equiv.Perm (Fin w) =>
        fullCycleType (π ⟨k, by omega⟩) = (genParts w)[i.val]) := by
    ext π
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hc; rw [← hc]; exact (Classical.choose_spec (hfiber π)).1
    · intro heq; exact ((Classical.choose_spec (hfiber π)).2 i heq).symm
  rw [hfilt]

-- h = 2 (k = 1) case: orbits of (Fin 2 -> Perm (Fin w)) on (Fin 1 -> (Fin w -> Fin w)) biject with genParts w
def fiberMultiset {w : ℕ} (f : Fin 1 → (Fin w → Fin w)) : Multiset ℕ :=
  (Finset.univ.image (f 0)).val.map (fun y => (Finset.univ.filter (fun x : Fin w => f 0 x = y)).card)

lemma fiberMultiset_pos {w : ℕ} (f : Fin 1 → (Fin w → Fin w)) :
    ∀ a ∈ fiberMultiset f, 1 ≤ a := by
  intro a ha
  unfold fiberMultiset at ha
  rw [Multiset.mem_map] at ha
  rcases ha with ⟨y, hy, rfl⟩
  have hy' : y ∈ Finset.univ.image (f 0) := hy
  rcases Finset.mem_image.mp hy' with ⟨x, _, rfl⟩
  exact Finset.card_pos.mpr ⟨x, by simp⟩

lemma fiberMultiset_sum {w : ℕ} (f : Fin 1 → (Fin w → Fin w)) :
    (fiberMultiset f).sum = w := by
  unfold fiberMultiset
  change ∑ y ∈ Finset.univ.image (f 0), (Finset.univ.filter (fun x : Fin w => f 0 x = y)).card = w
  rw [← Finset.card_biUnion]
  · have huniv : (Finset.univ.image (f 0)).biUnion (fun y => Finset.univ.filter (fun x : Fin w => f 0 x = y)) =
        Finset.univ := by
      ext x; simp
    rw [huniv, Finset.card_fin]
  · intro y₁ _ y₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro x h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact hne (h1.symm.trans h2)

lemma fiberMultiset_smul {w : ℕ} (π : Fin 2 → Equiv.Perm (Fin w))
    (f : Fin 1 → (Fin w → Fin w)) :
    fiberMultiset (π • f) = fiberMultiset f := by
  unfold fiberMultiset
  have himg : Finset.univ.image ((π • f) 0) = (Finset.univ.image (f 0)).image (π 0) := by
    ext y
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨f 0 ((π 1)⁻¹ x), ⟨(π 1)⁻¹ x, rfl⟩, rfl⟩
    · rintro ⟨z, ⟨x, rfl⟩, rfl⟩
      exact ⟨π 1 x, by change π 0 (f 0 ((π 1)⁻¹ (π 1 x))) = π 0 (f 0 x); simp⟩
  rw [himg, Finset.image_val_of_injOn (fun a _ b _ h => (π 0).injective h)]
  rw [Multiset.map_map]
  refine Multiset.map_congr rfl (fun y _ => ?_)
  dsimp only [Function.comp_apply]
  refine Finset.card_bij (fun x _ => (π 1)⁻¹ x) ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact (π 0).injective hx
  · intro x₁ _ x₂ _ h
    exact (π 1)⁻¹.injective h
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    refine ⟨π 1 x, ?_, by simp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    change π 0 (f 0 ((π 1)⁻¹ (π 1 x))) = π 0 y
    simp [hx]

lemma exists_smul_of_fiberMultiset_eq {w : ℕ} {f₁ f₂ : Fin 1 → (Fin w → Fin w)}
    (heq : fiberMultiset f₁ = fiberMultiset f₂) :
    ∃ π : Fin 2 → Equiv.Perm (Fin w), π • f₁ = f₂ := by
  let S₁ := Finset.univ.image (f₁ 0)
  let S₂ := Finset.univ.image (f₂ 0)
  let c₁ : Fin w → ℕ := fun y => (Finset.univ.filter (fun x : Fin w => f₁ 0 x = y)).card
  let c₂ : Fin w → ℕ := fun y => (Finset.univ.filter (fun x : Fin w => f₂ 0 x = y)).card
  have hcard_k : ∀ k : ℕ, (S₁.filter (fun y => c₁ y = k)).card = (S₂.filter (fun y => c₂ y = k)).card := by
    intro k
    have hc := congrArg (Multiset.count k) heq
    unfold fiberMultiset at hc
    simp only [Multiset.count_map] at hc
    change (S₁.val.filter (fun y => k = c₁ y)).card = (S₂.val.filter (fun y => k = c₂ y)).card at hc
    have h1 : S₁.val.filter (fun y => c₁ y = k) = S₁.val.filter (fun y => k = c₁ y) :=
      Multiset.filter_congr (fun _ _ => eq_comm)
    have h2 : S₂.val.filter (fun y => c₂ y = k) = S₂.val.filter (fun y => k = c₂ y) :=
      Multiset.filter_congr (fun _ _ => eq_comm)
    change (S₁.val.filter (fun y => c₁ y = k)).card = (S₂.val.filter (fun y => c₂ y = k)).card
    rw [h1, h2, hc]
  let eK : ∀ k : ℕ, {y : Fin w // y ∈ S₁.filter (fun y => c₁ y = k)} ≃
      {y : Fin w // y ∈ S₂.filter (fun y => c₂ y = k)} :=
    fun k => Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe, hcard_k k])
  -- Build eS via sigma equivalence over k : ℕ (or Fin (w + 1))
  let toSig₁ : {y : Fin w // y ∈ S₁} ≃ Σ k : ℕ, {y : Fin w // y ∈ S₁.filter (fun y => c₁ y = k)} :=
    { toFun := fun y => ⟨c₁ y.val, ⟨y.val, Finset.mem_filter.mpr ⟨y.prop, rfl⟩⟩⟩
      invFun := fun p => ⟨p.2.val, (Finset.mem_filter.mp p.2.prop).1⟩
      left_inv := fun _ => rfl
      right_inv := fun ⟨k, ⟨y, hy⟩⟩ => by
        have hk : c₁ y = k := (Finset.mem_filter.mp hy).2
        subst hk; rfl }
  let toSig₂ : {y : Fin w // y ∈ S₂} ≃ Σ k : ℕ, {y : Fin w // y ∈ S₂.filter (fun y => c₂ y = k)} :=
    { toFun := fun y => ⟨c₂ y.val, ⟨y.val, Finset.mem_filter.mpr ⟨y.prop, rfl⟩⟩⟩
      invFun := fun p => ⟨p.2.val, (Finset.mem_filter.mp p.2.prop).1⟩
      left_inv := fun _ => rfl
      right_inv := fun ⟨k, ⟨y, hy⟩⟩ => by
        have hk : c₂ y = k := (Finset.mem_filter.mp hy).2
        subst hk; rfl }
  let eS : {y : Fin w // y ∈ S₁} ≃ {y : Fin w // y ∈ S₂} :=
    toSig₁.trans ((Equiv.sigmaCongrRight eK).trans toSig₂.symm)
  have heS_card : ∀ y : {y : Fin w // y ∈ S₁}, c₁ y.val = c₂ (eS y).val := fun y =>
    ((Finset.mem_filter.mp (eK (c₁ y.val) ⟨y.val, Finset.mem_filter.mpr ⟨y.prop, rfl⟩⟩).prop).2).symm
  have hS_card : S₁.card = S₂.card := by
    have := congrArg Multiset.card heq
    unfold fiberMultiset at this
    rw [Multiset.card_map, Multiset.card_map] at this
    exact this
  let eC : {y : Fin w // y ∉ S₁} ≃ {y : Fin w // y ∉ S₂} :=
    Fintype.equivOfCardEq (by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl, Fintype.card_coe,
        Fintype.card_coe, hS_card])
  let π₀ : Equiv.Perm (Fin w) :=
    (Equiv.sumCompl (· ∈ S₁)).symm.trans ((Equiv.sumCongr eS eC).trans (Equiv.sumCompl (· ∈ S₂)))
  have hπ₀_S : ∀ y : {y : Fin w // y ∈ S₁}, π₀ y.val = (eS y).val := by
    intro y
    change Equiv.sumCompl (· ∈ S₂) (Equiv.sumCongr eS eC ((Equiv.sumCompl (· ∈ S₁)).symm y.val)) = (eS y).val
    rw [Equiv.sumCompl_symm_apply_of_pos y.prop]
    rfl
  let eFib : ∀ y : {y : Fin w // y ∈ S₁},
      {x : Fin w // f₁ 0 x = y.val} ≃ {x : Fin w // f₂ 0 x = (eS y).val} :=
    fun y => Fintype.equivOfCardEq (by
      rw [Fintype.card_subtype, Fintype.card_subtype]
      exact heS_card y)
  let eDom₁ : Fin w ≃ Σ y : {y : Fin w // y ∈ S₁}, {x : Fin w // f₁ 0 x = y.val} :=
    { toFun := fun x => ⟨⟨f₁ 0 x, Finset.mem_image.mpr ⟨x, Finset.mem_univ x, rfl⟩⟩, ⟨x, rfl⟩⟩
      invFun := fun p => p.2.val
      left_inv := fun _ => rfl
      right_inv := fun ⟨⟨y, hy⟩, ⟨x, hx⟩⟩ => by
        cases hx; rfl }
  let eDom₂ : Fin w ≃ Σ z : {z : Fin w // z ∈ S₂}, {x : Fin w // f₂ 0 x = z.val} :=
    { toFun := fun x => ⟨⟨f₂ 0 x, Finset.mem_image.mpr ⟨x, Finset.mem_univ x, rfl⟩⟩, ⟨x, rfl⟩⟩
      invFun := fun p => p.2.val
      left_inv := fun _ => rfl
      right_inv := fun ⟨⟨z, hz⟩, ⟨x, hx⟩⟩ => by
        cases hx; rfl }
  let π₁ : Equiv.Perm (Fin w) :=
    eDom₁.trans ((Equiv.sigmaCongr eS eFib).trans eDom₂.symm)
  refine ⟨fun i => if i = 0 then π₀ else π₁, ?_⟩
  funext k x
  fin_cases k
  change π₀ (f₁ 0 (π₁⁻¹ x)) = f₂ 0 x
  set u := π₁⁻¹ x
  have hu : π₁ u = x := π₁.apply_symm_apply x
  rw [← hu]
  have hy : f₁ 0 u ∈ S₁ := Finset.mem_image.mpr ⟨u, Finset.mem_univ u, rfl⟩
  rw [hπ₀_S ⟨f₁ 0 u, hy⟩]
  have hfib : f₂ 0 (π₁ u) = (eS ⟨f₁ 0 u, hy⟩).val :=
    (eFib ⟨f₁ 0 u, hy⟩ ⟨u, rfl⟩).prop
  exact hfib.symm

lemma fiberMultiset_surj {w : ℕ} (lam : List (ℕ × ℕ)) (hlam : lam ∈ genParts w) :
    ∃ f : Fin 1 → (Fin w → Fin w), ofMultiset (fiberMultiset f) = lam := by
  have hv := (genParts_mem w lam).mp hlam
  obtain ⟨L', hL'⟩ := Quotient.exists_rep (toMultiset lam)
  have hL'_sum : L'.sum = w := by
    have : (L' : Multiset ℕ).sum = (toMultiset lam).sum := congrArg Multiset.sum hL'
    rw [Multiset.sum_coe, sum_toMultiset, hv.2.2] at this
    exact this
  have hL'_pos : ∀ a ∈ L', 1 ≤ a := by
    intro a ha
    have ham : a ∈ toMultiset lam := by rw [← hL']; exact ha
    obtain ⟨m, hm⟩ := (mem_toMultiset_iff (fun p hp => (hv.2.1 p hp).2.2) a).mp ham
    exact (hv.2.1 (a, m) hm).1
  have hL'_len : L'.length ≤ w := by
    have hle : L'.length ≤ L'.sum := by
      clear hL'_sum hL'
      induction L' with
      | nil => simp
      | cons a as ih =>
        have ha := hL'_pos a (List.mem_cons_self ..)
        have iha := ih (fun b hb => hL'_pos b (List.mem_cons_of_mem _ hb))
        simp; omega
    omega
  have hcard_sig : Fintype.card (Σ i : Fin L'.length, Fin L'[i.val]) = w := by
    simp only [Fintype.card_sigma, Fintype.card_fin]
    rw [Fin.sum_univ_getElem L', hL'_sum]
  let e : Fin w ≃ Σ i : Fin L'.length, Fin L'[i.val] :=
    Fintype.equivOfCardEq (by simp [hcard_sig])
  let f : Fin 1 → (Fin w → Fin w) := fun _ x => ⟨(e x).1.val, by have := (e x).1.isLt; omega⟩
  refine ⟨f, ?_⟩
  have hfm : fiberMultiset f = toMultiset lam := by
    rw [← hL']
    unfold fiberMultiset
    have himg : Finset.univ.image (f 0) =
        Finset.univ.image (fun i : Fin L'.length => (⟨i.val, by omega⟩ : Fin w)) := by
      ext y
      simp only [Finset.mem_image, Finset.mem_univ, true_and, f]
      constructor
      · rintro ⟨x, rfl⟩; exact ⟨(e x).1, rfl⟩
      · rintro ⟨i, rfl⟩
        have hpos : 0 < L'[i.val] := hL'_pos L'[i.val] (List.getElem_mem i.isLt)
        refine ⟨e.symm ⟨i, ⟨0, hpos⟩⟩, ?_⟩
        simp
    rw [himg]
    rw [Finset.image_val_of_injOn (f := fun i : Fin L'.length => (⟨i.val, by omega⟩ : Fin w))
      (fun a _ b _ h => Fin.ext (by have := congrArg (Fin.val : Fin w → ℕ) h; exact this))]
    rw [Multiset.map_map]
    have hfib_card : ∀ i : Fin L'.length,
        (Finset.univ.filter (fun x : Fin w => f 0 x = ⟨i.val, by omega⟩)).card = L'[i.val] := by
      intro i
      symm
      rw [← Fintype.card_fin L'[i.val], ← Finset.card_univ]
      refine Finset.card_bij (fun (v : Fin L'[i.val]) _ => e.symm ⟨i, v⟩) ?_ ?_ ?_
      · intro v _
        simp [f]
      · intro v₁ _ v₂ _ h
        have h' := e.symm.injective h
        exact eq_of_heq (Sigma.mk.inj_iff.mp h').2
      · intro x hx
        have h1 : (e x).1 = i := Fin.ext (congrArg (Fin.val : Fin w → ℕ) (Finset.mem_filter.mp hx).2)
        refine ⟨h1 ▸ (e x).2, Finset.mem_univ _, ?_⟩
        apply e.injective
        rw [Equiv.apply_symm_apply]
        exact Sigma.ext h1.symm (by cases h1; rfl)
    have hmap : ((Finset.univ : Finset (Fin L'.length)).val.map
        (fun i => (Finset.univ.filter (fun x : Fin w => f 0 x = ⟨i.val, by omega⟩)).card)) =
        (Finset.univ : Finset (Fin L'.length)).val.map (fun i => L'[i.val]) :=
      Multiset.map_congr rfl (fun i _ => hfib_card i)
    change ((Finset.univ : Finset (Fin L'.length)).val.map
        (fun i => (Finset.univ.filter (fun x : Fin w => f 0 x = ⟨i.val, by omega⟩)).card)) = (L' : Multiset ℕ)
    rw [hmap]
    have hfin : (Finset.univ : Finset (Fin L'.length)).val.map (fun i => L'[i.val]) =
        ((List.finRange L'.length).map (fun i => L'[i.val]) : Multiset ℕ) := rfl
    rw [hfin, List.map_getElem_finRange]
  rw [hfm]
  apply toMultiset_inj
    ((genParts_mem w _).mp (ofMultiset_mem_genParts (fun x hx => by
      obtain ⟨m, hm⟩ := (mem_toMultiset_iff (fun p hp => (hv.2.1 p hp).2.2) x).mp hx
      exact (hv.2.1 (x, m) hm).1) (by rw [sum_toMultiset, hv.2.2]))).1
    hv.1
    (fun p hp => ((genParts_mem w _).mp (ofMultiset_mem_genParts (fun x hx => by
      obtain ⟨m, hm⟩ := (mem_toMultiset_iff (fun p hp => (hv.2.1 p hp).2.2) x).mp hx
      exact (hv.2.1 (x, m) hm).1) (by rw [sum_toMultiset, hv.2.2]))).2.1 p hp |>.2.2)
    (fun p hp => (hv.2.1 p hp).2.2)
  exact toMultiset_ofMultiset

lemma card_orbits_h2 (w : ℕ) :
    Fintype.card (MulAction.orbitRel.Quotient (Fin 2 → Equiv.Perm (Fin w))
      (Fin 1 → (Fin w → Fin w))) = (genParts w).length := by
  let toPart : MulAction.orbitRel.Quotient (Fin 2 → Equiv.Perm (Fin w))
      (Fin 1 → (Fin w → Fin w)) → {lam // lam ∈ genParts w} :=
    Quotient.lift (fun f => ⟨ofMultiset (fiberMultiset f),
        ofMultiset_mem_genParts (fiberMultiset_pos f) (fiberMultiset_sum f)⟩)
      (fun f₁ f₂ h => by
        rcases h with ⟨π, rfl⟩
        apply Subtype.ext
        simp only [fiberMultiset_smul])
  have hbij : Function.Bijective toPart := by
    constructor
    · intro q₁ q₂ h
      induction q₁ using Quotient.inductionOn with | h f₁ =>
      induction q₂ using Quotient.inductionOn with | h f₂ =>
      have heq : ofMultiset (fiberMultiset f₁) = ofMultiset (fiberMultiset f₂) :=
        congrArg Subtype.val h
      have hfm : fiberMultiset f₁ = fiberMultiset f₂ := by
        have := congrArg toMultiset heq
        rwa [toMultiset_ofMultiset, toMultiset_ofMultiset] at this
      obtain ⟨π, hπ⟩ := exists_smul_of_fiberMultiset_eq hfm
      exact Quotient.sound ⟨π⁻¹, by change π⁻¹ • f₂ = f₁; rw [← hπ, inv_smul_smul]⟩
    · intro ⟨lam, hlam⟩
      obtain ⟨f, hf⟩ := fiberMultiset_surj lam hlam
      exact ⟨Quotient.mk (MulAction.orbitRel (Fin 2 → Equiv.Perm (Fin w)) (Fin 1 → (Fin w → Fin w))) f, Subtype.ext hf⟩
  rw [Fintype.card_congr (Equiv.ofBijective toPart hbij)]
  have hcard_sub : Fintype.card {lam // lam ∈ genParts w} = (genParts w).toFinset.card := by
    rw [← Fintype.card_coe]
    exact Fintype.card_congr (Equiv.subtypeEquivRight (fun x => List.mem_toFinset.symm))
  rw [hcard_sub, List.toFinset_card_of_nodup (genParts_nodup w)]

-- Main theorem of PermBridge!
theorem card_orbits_eq_burnsideTHW (k w : ℕ) (hw : 1 ≤ w) :
    Fintype.card (MulAction.orbitRel.Quotient (Fin (k + 1) → Equiv.Perm (Fin w))
      (Fin k → (Fin w → Fin w))) = burnsideTHW (k + 1) w := by
  unfold burnsideTHW
  cases k with
  | zero =>
    change _ = 1
    have : Subsingleton (MulAction.orbitRel.Quotient (Fin 1 → Equiv.Perm (Fin w))
        (Fin 0 → (Fin w → Fin w))) :=
      ⟨fun a b => by
        induction a using Quotient.inductionOn with | h f₁ =>
        induction b using Quotient.inductionOn with | h f₂ =>
        rw [Subsingleton.elim f₁ f₂]⟩
    exact Fintype.card_unique
  | succ k' =>
    have hble_h : Nat.ble (k' + 2) 1 = false := by
      rw [Bool.eq_false_iff]
      intro h
      have := Nat.le_of_ble_eq_true h
      omega
    by_cases hw1 : w = 1
    · subst hw1
      have hble_w : Nat.ble 1 1 = true := rfl
      rw [hble_h, hble_w]
      have : Subsingleton (MulAction.orbitRel.Quotient (Fin (k' + 2) → Equiv.Perm (Fin 1))
          (Fin (k' + 1) → (Fin 1 → Fin 1))) :=
        ⟨fun a b => by
          induction a using Quotient.inductionOn with | h f₁ =>
          induction b using Quotient.inductionOn with | h f₂ =>
          rw [Subsingleton.elim f₁ f₂]⟩
      exact Fintype.card_unique
    · have hble_w : Nat.ble w 1 = false := by
        rw [Bool.eq_false_iff]
        intro h
        have := Nat.le_of_ble_eq_true h
        omega
      rw [hble_h, hble_w]
      cases k' with
      | zero =>
        change _ = (genParts w).length
        exact card_orbits_h2 w
      | succ k'' =>
        have hbeq : Nat.beq (k'' + 3) 2 = false := by
          rw [Bool.eq_false_iff]
          intro h
          have := Nat.eq_of_beq_eq_true h
          omega
        rw [hbeq]
        dsimp only
        have hsub : Nat.sub (k'' + 3) 1 = k'' + 2 := rfl
        rw [hsub]
        have hmul := card_orbits_mul_eq_burnside_sum (k'' + 2) w
        have hpos : 0 < w.factorial ^ (k'' + 3) := pow_pos (Nat.factorial_pos w) (k'' + 3)
        have hdiv : Fintype.card (MulAction.orbitRel.Quotient (Fin (k'' + 3) → Equiv.Perm (Fin w))
            (Fin (k'' + 2) → (Fin w → Fin w))) =
            sumList (iterStep (genParts w) ((genParts w).map (classSize w)) (k'' + 2)
              ((genParts w).map (classSize w))) / (w.factorial ^ (k'' + 3)) := by
          rw [← hmul, Nat.mul_div_cancel _ hpos]
        rw [hdiv]
        simp only [powNat_eq, fact_eq]
        rfl

