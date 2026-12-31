-- Pure Init Burnside cycle-type matrix DP for McKone equal-level rooted trees

def fact : Nat → Nat
  | 0 => 1
  | n + 1 => Nat.mul (n + 1) (fact n)

def powNat : Nat → Nat → Nat
  | _, 0 => 1
  | a, k + 1 => Nat.mul a (powNat a k)

def addMultAux (f : Nat → List (List (Nat × Nat))) (d rem total : Nat) :
    Nat → List (List (Nat × Nat)) → List (List (Nat × Nat))
  | 0, acc => acc
  | m' + 1, acc =>
    let mult := Nat.sub total m'
    let sub := f (Nat.sub rem (Nat.mul d mult))
    let mapped := sub.map (fun p => (d, mult) :: p)
    addMultAux f d rem total m' (mapped ++ acc)

def genPartsFuel : Nat → Nat → Nat → List (List (Nat × Nat))
  | _, 0, _ => [[]]
  | 0, _, _ => []
  | _, _, 0 => []
  | fuel + 1, rem, maxPart + 1 =>
    let d := maxPart + 1
    let withoutD := genPartsFuel fuel rem maxPart
    let total := Nat.div rem d
    addMultAux (fun r => genPartsFuel fuel r maxPart) d rem total total withoutD

def genParts (w : Nat) : List (List (Nat × Nat)) :=
  genPartsFuel (Nat.add w 1) w w

def classDenom : List (Nat × Nat) → Nat
  | [] => 1
  | (d, m) :: rest => Nat.mul (Nat.mul (powNat d m) (fact m)) (classDenom rest)

def classSize (w : Nat) (lam : List (Nat × Nat)) : Nat :=
  Nat.div (fact w) (classDenom lam)

def sumDivs (c : Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | (d, m) :: rest =>
    match Nat.beq (Nat.mod c d) 0 with
    | true => Nat.add (Nat.mul d m) (sumDivs c rest)
    | false => sumDivs c rest

def fixCount (lamK : List (Nat × Nat)) : List (Nat × Nat) → Nat
  | [] => 1
  | (c, mc) :: rest => Nat.mul (powNat (sumDivs c lamK) mc) (fixCount lamK rest)

def dotRow (lamJ : List (Nat × Nat)) : List (List (Nat × Nat)) → List Nat → Nat
  | [], _ => 0
  | _, [] => 0
  | lamI :: ps', vI :: vs' =>
    Nat.add (Nat.mul vI (fixCount lamI lamJ)) (dotRow lamJ ps' vs')

def mapCols (ps : List (List (Nat × Nat))) (vec : List Nat) :
    List (List (Nat × Nat)) → List Nat → List Nat
  | [], _ => []
  | _, [] => []
  | lamJ :: ps', cJ :: cs' =>
    Nat.mul (dotRow lamJ ps vec) cJ :: mapCols ps vec ps' cs'

def stepVec (ps : List (List (Nat × Nat))) (cs : List Nat) (vec : List Nat) : List Nat :=
  mapCols ps vec ps cs

def iterStep (ps : List (List (Nat × Nat))) (cs : List Nat) : Nat → List Nat → List Nat
  | 0, vec => vec
  | k + 1, vec => iterStep ps cs k (stepVec ps cs vec)

def sumList : List Nat → Nat
  | [] => 0
  | x :: xs => Nat.add x (sumList xs)

def burnsideTHW (h w : Nat) : Nat :=
  match Nat.ble h 1, Nat.ble w 1 with
  | true, _ => 1
  | _, true => 1
  | false, false =>
    match Nat.beq h 2 with
    | true => (genParts w).length
    | false =>
      let ps := genParts w
      let cs := ps.map (classSize w)
      let finalVec := iterStep ps cs (Nat.sub h 1) cs
      Nat.div (sumList finalVec) (powNat (fact w) h)

def sumDivisorsAux (m : Nat) : Nat → Nat
  | 0 => 0
  | w + 1 =>
    let d := w + 1
    let term := match Nat.beq (Nat.mod m d) 0 with
      | true => burnsideTHW (Nat.div m d) d
      | false => 0
    Nat.add term (sumDivisorsAux m w)

def mcKoneCalc (n : Nat) : Nat :=
  match n with
  | 0 => 0
  | 1 => 1
  | m + 1 => sumDivisorsAux m m
