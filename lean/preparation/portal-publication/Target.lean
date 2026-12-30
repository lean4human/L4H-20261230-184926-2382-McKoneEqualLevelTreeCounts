import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Set.Card

def mcKoneLevel {n : ℕ} (G : SimpleGraph (Fin n)) (r : Fin n) (i : ℕ) :
    Set (Fin n) := {v | G.dist r v = i}

def mcKoneEqual {n : ℕ} (G : SimpleGraph (Fin n)) (r : Fin n) : Prop :=
  ∀ i j : ℕ, 0 < i → 0 < j →
    (mcKoneLevel G r i).Nonempty → (mcKoneLevel G r j).Nonempty →
    (mcKoneLevel G r i).ncard = (mcKoneLevel G r j).ncard

def mcKoneClasses (n : ℕ) : Set (Set (SimpleGraph (Fin n) × Fin n)) :=
  {s | ∃ (G : SimpleGraph (Fin n)) (r : Fin n), G.IsTree ∧ mcKoneEqual G r ∧
    s = {x | ∃ e : G ≃g x.1, e r = x.2}}

noncomputable def mcKoneCount (n : ℕ) : ℕ := (mcKoneClasses n).ncard

def mcKoneData : List ℕ :=
  [1,1,2,2,4,2,9,2,15,14,25,2,142,2,81,388,621,2,1924,2,9827,7005,1082,
   2,130832,116410,4199,138842,1060297,2,6948453,2,11681711,2930199,
   65835,174457247,367905261,2,262636,63984770,6498849836,2,32719442737,2,17664340990]

def wishpool_target_prop : Prop :=
  ∀ i : Fin mcKoneData.length, mcKoneCount (i.val + 1) = mcKoneData.get i
