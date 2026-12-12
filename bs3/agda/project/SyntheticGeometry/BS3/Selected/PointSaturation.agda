{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Selected.PointSaturation where

-- Generate an ordinary cubical term by adding a common contraction face
-- to its point-level hcomp and constant transport operations.  The
-- generated term is checked by Agda; unsupported type shapes fail closed.
open import Cubical.Foundations.Prelude
open import Cubical.Data.List.Base using (List; []; _∷_)
open import Cubical.Data.Nat.Base using (ℕ; zero; suc; _+_)
open import Cubical.Data.Bool.Base using (Bool; true; false)
open import Cubical.Data.Sigma using (Σ; _×_; _,_; fst; snd)
open import Cubical.Reflection.Base using (_>>=_; _>>_; varg; harg; vlam; makeAuxiliaryDef)
import Agda.Builtin.Reflection as R
import Agda.Builtin.Unit as Unit
import Agda.Primitive.Cubical as Prim
import Agda.Builtin.String as String

-- Reified IApply eliminations on a primitive head are printed by the
-- reflection API as ordinary arguments.  An explicitly typed evaluator
-- restores that path application when the term is checked again.
pathAt : ∀ {ℓ} {A : I → Type ℓ} {x : A i0} {y : A i1}
  → PathP A x y → (i : I) → A i
pathAt p i = p i

constantPath : ∀ {ℓ} {A : Type ℓ} (x : A) → x ≡ x
constantPath x = refl

private
  eqNat : ℕ → ℕ → Bool
  eqNat zero zero = true
  eqNat (suc a) (suc b) = eqNat a b
  eqNat _ _ = false

  length : {A : Type₀} → List A → ℕ
  length [] = zero
  length (_ ∷ xs) = suc (length xs)

  mapList : {A B : Type₀} → (A → B) → List A → List B
  mapList f [] = []
  mapList f (x ∷ xs) = f x ∷ mapList f xs

  liftIndex : (ℕ → ℕ) → ℕ → ℕ
  liftIndex f zero = zero
  liftIndex f (suc n) = suc (f n)
  lifts : ℕ → (ℕ → ℕ) → ℕ → ℕ
  lifts zero f = f
  lifts (suc n) f = liftIndex (lifts n f)

  mutual
    rename : (ℕ → ℕ) → R.Term → R.Term
    rename f (R.var n as) = R.var (f n) (renameArgs f as)
    rename f (R.con n as) = R.con n (renameArgs f as)
    rename f (R.def n as) = R.def n (renameArgs f as)
    rename f (R.lam v (R.abs s t)) = R.lam v (R.abs s (rename (liftIndex f) t))
    rename f (R.pat-lam cs as) = R.pat-lam (renameClauses f cs) (renameArgs f as)
    rename f (R.pi a (R.abs s t)) = R.pi (renameArg f a) (R.abs s (rename (liftIndex f) t))
    rename f (R.agda-sort s) = R.agda-sort (renameSort f s)
    rename f (R.meta m as) = R.meta m (renameArgs f as)
    rename f (R.lit l) = R.lit l
    rename f R.unknown = R.unknown

    renameArg : (ℕ → ℕ) → R.Arg R.Term → R.Arg R.Term
    renameArg f (R.arg i t) = R.arg i (rename f t)
    renameArgs : (ℕ → ℕ) → List (R.Arg R.Term) → List (R.Arg R.Term)
    renameArgs f [] = []
    renameArgs f (a ∷ as) = renameArg f a ∷ renameArgs f as
    renameSort : (ℕ → ℕ) → R.Sort → R.Sort
    renameSort f (R.set t) = R.set (rename f t)
    renameSort f (R.prop t) = R.prop (rename f t)
    renameSort f s = s
    renamePattern : (ℕ → ℕ) → R.Pattern → R.Pattern
    renamePattern f (R.con c ps) = R.con c (renamePatterns f ps)
    renamePattern f (R.dot t) = R.dot (rename f t)
    renamePattern f p = p
    renamePatterns : (ℕ → ℕ) → List (R.Arg R.Pattern) → List (R.Arg R.Pattern)
    renamePatterns f [] = []
    renamePatterns f (R.arg i p ∷ ps) = R.arg i (renamePattern f p) ∷ renamePatterns f ps
    renameTelescope : (ℕ → ℕ) → R.Telescope → R.Telescope
    renameTelescope f [] = []
    renameTelescope f ((s , t) ∷ ts) = (s , renameArg f t) ∷ renameTelescope (liftIndex f) ts
    renameClause : (ℕ → ℕ) → R.Clause → R.Clause
    renameClause f (R.clause tel ps t) = R.clause (renameTelescope f tel)
      (renamePatterns (lifts (length tel) f) ps)
      (rename (lifts (length tel) f) t)
    renameClause f (R.absurd-clause tel ps) = R.absurd-clause (renameTelescope f tel)
      (renamePatterns (lifts (length tel) f) ps)
    renameClauses : (ℕ → ℕ) → List R.Clause → List R.Clause
    renameClauses f [] = []
    renameClauses f (c ∷ cs) = renameClause f c ∷ renameClauses f cs

  shift : R.Term → R.Term
  shift = rename suc
  shiftN : ℕ → R.Term → R.Term
  shiftN n = rename (n +_)
  Centers = List (R.Term × R.Term)
  shiftCenters : ℕ → Centers → Centers
  shiftCenters n = mapList (λ { (a , x) → shiftN n a , shiftN n x })

  lookupCenter : ℕ → Centers → R.TC R.Term
  lookupCenter n [] = R.typeError (R.strErr "Point saturation encountered an unsupported point type" ∷ [])
  lookupCenter n ((R.var m [] , x) ∷ cs) with eqNat n m
  ... | true = R.returnTC x
  ... | false = lookupCenter n cs
  lookupCenter n (_ ∷ cs) = lookupCenter n cs

  center : R.Term → Centers → R.TC R.Term
  center (R.var n []) cs = lookupCenter n cs
  center (R.def f (R.arg li lev ∷ R.arg ai (R.lam v (R.abs s a)) ∷ R.arg xi x ∷ R.arg yi y ∷ [])) cs
    with R.primQNameEquality f (quote PathP)
  ... | true = center a (shiftCenters 1 cs) >>= λ point → R.returnTC (vlam s point)
  ... | false = R.typeError (R.strErr "Unsupported composed type headed by " ∷ R.nameErr f ∷ [])
  center (R.pi a (R.abs s b)) cs = center b (shiftCenters 1 cs) >>= λ point → R.returnTC (vlam s point)
  center (R.def f as) cs = R.typeError
    (R.strErr "Point saturation encountered a non-point composition type headed by " ∷ R.nameErr f ∷ [])
  center a cs = R.typeError (R.strErr "Point saturation encountered an unsupported composition type" ∷ [])

  append : {A : Type₀} → List A → List A → List A
  append [] ys = ys
  append (x ∷ xs) ys = x ∷ append xs ys

  apply : R.Term → R.Term → R.TC R.Term
  apply (R.var n as) x = R.returnTC (R.var n (append as (varg x ∷ [])))
  apply (R.con n as) x = R.returnTC (R.con n (append as (varg x ∷ [])))
  apply (R.def n as) x = R.returnTC (R.def n (append as (varg x ∷ [])))
  apply (R.meta n as) x = R.returnTC (R.meta n (append as (varg x ∷ [])))
  apply (R.pat-lam cs as) x = R.returnTC (R.pat-lam cs (append as (varg x ∷ [])))
  apply (R.lam v (R.abs s t)) x = R.typeError (R.strErr "Point saturation requires eta-expanded system application" ∷ [])
  apply t x = R.typeError (R.strErr "Unsupported saturation application" ∷ R.termErr t ∷ [])

  neg : R.Term → R.Term
  neg r = R.def (quote Prim.primINeg) (varg r ∷ [])
  join : R.Term → R.Term → R.Term
  join a b = R.def (quote Prim.primIMax) (varg a ∷ varg b ∷ [])
  hiddenArg : R.Term → R.Arg R.Term
  hiddenArg = R.arg (R.arg-info R.hidden (R.modality R.relevant R.quantity-ω))
  proofArg : R.Term → R.Arg R.Term
  proofArg = R.arg (R.arg-info R.visible (R.modality R.irrelevant R.quantity-ω))

  less : ℕ → ℕ → Bool
  less zero (suc n) = true
  less (suc m) (suc n) = less m n
  less _ _ = false
  pred : ℕ → ℕ
  pred zero = zero
  pred (suc n) = n
  argValue : R.Arg R.Term → R.Term
  argValue (R.arg i t) = t

  appendRaw : R.Term → List (R.Arg R.Term) → R.Term
  appendRaw t [] = t
  appendRaw (R.var n as) bs = R.var n (append as bs)
  appendRaw (R.def f as) bs = R.def f (append as bs)
  appendRaw (R.con f as) bs = R.con f (append as bs)
  appendRaw (R.meta f as) bs = R.meta f (append as bs)
  appendRaw (R.pat-lam cs as) bs = R.pat-lam cs (append as bs)
  appendRaw t bs = R.unknown

  mutual
    instantiateAt : ℕ → R.Term → R.Term → R.Term
    instantiateAt d value (R.var n as) with eqNat d n
    ... | true = appendRaw (shiftN d value) (instantiateArgs d value as)
    ... | false with less d n
    ... | true = R.var (pred n) (instantiateArgs d value as)
    ... | false = R.var n (instantiateArgs d value as)
    instantiateAt d value (R.def f as) = R.def f (instantiateArgs d value as)
    instantiateAt d value (R.con f as) = R.con f (instantiateArgs d value as)
    instantiateAt d value (R.lam v (R.abs s t)) = R.lam v (R.abs s (instantiateAt (suc d) value t))
    instantiateAt d value (R.pi (R.arg ai a) (R.abs s b)) =
      R.pi (R.arg ai (instantiateAt d value a)) (R.abs s (instantiateAt (suc d) value b))
    instantiateAt d value (R.agda-sort (R.set t)) = R.agda-sort (R.set (instantiateAt d value t))
    instantiateAt d value t = t
    instantiateArgs : ℕ → R.Term → List (R.Arg R.Term) → List (R.Arg R.Term)
    instantiateArgs d value [] = []
    instantiateArgs d value (R.arg ai t ∷ ts) =
      R.arg ai (instantiateAt d value t) ∷ instantiateArgs d value ts

  typeApply : R.Term → R.Term → R.Term
  typeApply (R.lam v (R.abs s a)) i = instantiateAt zero i a
  typeApply t i = appendRaw t (varg i ∷ [])

  -- The quoted result type determines whether the next elimination is
  -- an ordinary Pi application or a cubical path evaluation.  Supplying
  -- all pathAt parameters avoids higher-order inference on large cubes.
  typedArguments : R.Term → R.Term → List (R.Arg R.Term) → R.Term
  typedArguments ty t [] = t
  typedArguments (R.def f (R.arg li lev ∷ R.arg ai fam ∷ R.arg xi x ∷ R.arg yi y ∷ []))
    t (R.arg ri r ∷ rs) with R.primQNameEquality f (quote PathP)
  ... | true = typedArguments (typeApply fam r)
    (R.def (quote pathAt) (hiddenArg lev ∷ hiddenArg fam ∷ hiddenArg x ∷ hiddenArg y
      ∷ varg t ∷ varg r ∷ [])) rs
  ... | false = appendRaw t (R.arg ri r ∷ rs)
  typedArguments (R.pi (R.arg ai a) (R.abs s b)) t (R.arg ri r ∷ rs) =
    typedArguments (instantiateAt zero r b) (appendRaw t (R.arg ai r ∷ [])) rs
  typedArguments ty t rs = appendRaw t rs

  repairHead : R.Name → List (R.Arg R.Term) → R.Term
  repairHead f (l ∷ a ∷ phi ∷ u ∷ b ∷ is)
    with R.primQNameEquality f (quote Prim.primHComp)
  ... | true = typedArguments (argValue a) (R.def f (l ∷ a ∷ phi ∷ u ∷ b ∷ [])) is
  repairHead f (l ∷ a ∷ phi ∷ u ∷ b ∷ is) | false
    with R.primQNameEquality f (quote Prim.primTransp)
  ... | true = typedArguments (typeApply (argValue a) (quoteTerm i1))
    (R.def f (l ∷ a ∷ phi ∷ u ∷ [])) (b ∷ is)
  repairHead f (l ∷ a ∷ phi ∷ u ∷ b ∷ is) | false | false
    with R.primQNameEquality f (quote Prim.primPOr)
  ... | true with is
  ... | v ∷ o ∷ rest = typedArguments (typeApply (argValue u) (argValue o))
    (R.def f (l ∷ a ∷ phi ∷ u ∷ b ∷ v ∷ proofArg (argValue o) ∷ [])) rest
  ... | rest = R.def f (l ∷ a ∷ phi ∷ u ∷ b ∷ rest)
  repairHead f (l ∷ a ∷ phi ∷ u ∷ b ∷ is) | false | false | false = R.def f (l ∷ a ∷ phi ∷ u ∷ b ∷ is)
  repairHead f as = R.def f as

  mutual
    repair : R.Term → R.Term
    repair (R.def f as) = repairHead f (repairArgs as)
    repair (R.var n as) = R.var n (repairArgs as)
    repair (R.con n as) = R.con n (repairArgs as)
    repair (R.lam v (R.abs s t)) = R.lam v (R.abs s (repair t))
    repair (R.pi (R.arg ai a) (R.abs s b)) = R.pi (R.arg ai (repair a)) (R.abs s (repair b))
    repair (R.agda-sort (R.set t)) = R.agda-sort (R.set (repair t))
    repair t = t
    repairArgs : List (R.Arg R.Term) → List (R.Arg R.Term)
    repairArgs [] = []
    repairArgs (R.arg i t ∷ ts) = R.arg i (repair t) ∷ repairArgs ts

  below : ℕ → ℕ → Bool
  below zero (suc n) = true
  below (suc m) (suc n) = below m n
  below _ _ = false

  mutual
    scope : ℕ → List R.ErrorPart → R.Term → R.TC Unit.⊤
    scope n trace (R.var m as) with below m n
    ... | true = scopeArgs n trace as
    ... | false = R.typeError (append trace (R.strErr "unbound variable index / context size: "
      ∷ R.termErr (R.lit (R.nat m)) ∷ R.termErr (R.lit (R.nat n)) ∷ []))
    scope n trace (R.def f as) = scopeArgs n (R.nameErr f ∷ trace) as
    scope n trace (R.con f as) = scopeArgs n (R.nameErr f ∷ trace) as
    scope n trace (R.lam v (R.abs s t)) = scope (suc n) trace t
    scope n trace (R.pat-lam clauses as) = scopeClauses n trace clauses >> scopeArgs n trace as
    scope n trace (R.pi (R.arg i a) (R.abs s b)) = scope n trace a >> scope (suc n) trace b
    scope n trace (R.agda-sort (R.set t)) = scope n trace t
    scope n trace (R.meta m as) = scopeArgs n trace as
    scope n trace _ = R.returnTC Unit.tt
    scopeArgs : ℕ → List R.ErrorPart → List (R.Arg R.Term) → R.TC Unit.⊤
    scopeArgs n trace [] = R.returnTC Unit.tt
    scopeArgs n trace (R.arg i t ∷ ts) = scope n trace t >> scopeArgs n trace ts
    scopeClauses : ℕ → List R.ErrorPart → List R.Clause → R.TC Unit.⊤
    scopeClauses n trace [] = R.returnTC Unit.tt
    scopeClauses n trace (R.clause tel ps t ∷ rest) =
      scopeTel n trace tel >> scopePatterns (length tel + n) trace ps >>
      scope (length tel + n) trace t >> scopeClauses n trace rest
    scopeClauses n trace (_ ∷ rest) = scopeClauses n trace rest
    scopeTel : ℕ → List R.ErrorPart → R.Telescope → R.TC Unit.⊤
    scopeTel n trace [] = R.returnTC Unit.tt
    scopeTel n trace ((s , R.arg i t) ∷ ts) = scope n trace t >> scopeTel (suc n) trace ts
    scopePatterns : ℕ → List R.ErrorPart → List (R.Arg R.Pattern) → R.TC Unit.⊤
    scopePatterns n trace [] = R.returnTC Unit.tt
    scopePatterns n trace (R.arg i (R.dot t) ∷ rest) = scope n trace t >> scopePatterns n trace rest
    scopePatterns n trace (R.arg i (R.con c ps) ∷ rest) = scopePatterns n trace ps >> scopePatterns n trace rest
    scopePatterns n trace (_ ∷ rest) = scopePatterns n trace rest

  mutual
    saturate : R.Term → Centers → R.Term → R.TC R.Term
    saturate r cs (R.def f as) with R.primQNameEquality f (quote Prim.primHComp)
    ... | true = hcompTerm r cs as
    ... | false with R.primQNameEquality f (quote Prim.primTransp)
    ... | true = transpTerm r cs as
    ... | false = saturateArgs r cs as >>= λ bs → R.returnTC (R.def f bs)
    saturate r cs (R.var n as) = saturateArgs r cs as >>= λ bs → R.returnTC (R.var n bs)
    saturate r cs (R.con n as) = saturateArgs r cs as >>= λ bs → R.returnTC (R.con n bs)
    saturate r cs (R.lam v (R.abs s t)) = saturate (shift r) (shiftCenters 1 cs) t
      >>= λ u → R.returnTC (R.lam v (R.abs s u))
    saturate r cs (R.pi (R.arg ai a) (R.abs s b)) = saturate r cs a >>= λ a′ →
      saturate (shift r) (shiftCenters 1 cs) b >>= λ b′ → R.returnTC (R.pi (R.arg ai a′) (R.abs s b′))
    saturate r cs (R.pat-lam clauses as) = R.typeError
      (R.strErr "Pattern lambda encountered in saturation" ∷ [])
    saturate r cs (R.meta m as) = R.typeError (R.strErr "Unsolved metavariable in point saturation" ∷ [])
    saturate r cs t = R.returnTC t

    saturateArgs : R.Term → Centers → List (R.Arg R.Term) → R.TC (List (R.Arg R.Term))
    saturateArgs r cs [] = R.returnTC []
    saturateArgs r cs (R.arg i t ∷ ts) = saturate r cs t >>= λ u →
      saturateArgs r cs ts >>= λ us → R.returnTC (R.arg i u ∷ us)

    saturateClauses : R.Term → Centers → List R.Clause → R.TC (List R.Clause)
    saturateClauses r cs [] = R.returnTC []
    saturateClauses r cs (R.clause tel ps t ∷ rest) =
      saturate (shiftN (length tel) r) (shiftCenters (length tel) cs) t >>= λ u →
      saturateClauses r cs rest >>= λ us → R.returnTC (R.clause tel ps u ∷ us)
    saturateClauses r cs (c ∷ rest) = saturateClauses r cs rest >>= λ us → R.returnTC (c ∷ us)

    hcompTerm : R.Term → Centers → List (R.Arg R.Term) → R.TC R.Term
    hcompTerm r cs (R.arg li lev ∷ R.arg ai a ∷ R.arg fi phi ∷ R.arg ui u ∷ R.arg bi b ∷ []) =
      saturate r cs a >>= λ a′ → center a′ cs >>= λ point →
      saturate r cs u >>= λ u′ → saturate r cs b >>= λ b′ →
      systemApplication (shift u′) >>= λ uk →
      R.returnTC (R.def (quote Prim.primHComp)
        (R.arg li lev ∷ R.arg ai a′ ∷ R.arg fi (join phi (neg r))
        ∷ R.arg ui (vlam "k" (R.def (quote Prim.primPOr)
          (hiddenArg (shift lev) ∷ varg (shift phi) ∷ varg (neg (shift r))
          ∷ hiddenArg (vlam "o" (shiftN 2 a′)) ∷ varg uk
          ∷ varg (vlam "o" (shiftN 2 point)) ∷ []))) ∷ R.arg bi b′ ∷ []))
    hcompTerm r cs as = R.typeError (R.strErr "Unexpected hcomp signature in saturation" ∷ [])

    systemApplication : R.Term → R.TC R.Term
    systemApplication (R.lam v (R.abs s t)) = R.returnTC (rename (λ { zero → zero ; (suc n) → n }) t)
    systemApplication t = apply t (R.var zero [])

    transpTerm : R.Term → Centers → List (R.Arg R.Term) → R.TC R.Term
    transpTerm r cs (R.arg li lev ∷ R.arg ai a ∷ R.arg fi phi ∷ R.arg bi b ∷ []) =
      saturate r cs a >>= λ a′ → saturate r cs b >>= λ b′ → R.returnTC (R.def (quote Prim.primTransp)
        (R.arg li lev ∷ R.arg ai a′ ∷ R.arg fi (join phi (neg r)) ∷ R.arg bi b′ ∷ []))
    transpTerm r cs as = R.typeError (R.strErr "Unexpected transp signature in saturation" ∷ [])

  intervalArg : R.Arg R.Type
  intervalArg = varg (R.def (quote I) [])
  faceArg : R.Term → R.Arg R.Type
  faceArg phi = R.arg (R.arg-info R.visible (R.modality R.irrelevant R.quantity-ω))
    (R.def (quote Prim.IsOne) (varg phi ∷ []))

  freshApplication : R.Term → R.TC R.Term
  freshApplication t = systemApplication (shift t)

  proofApplication : R.Term → R.TC R.Term
  proofApplication (R.lam v (R.abs s t)) = R.returnTC (rename (λ { zero → zero ; (suc n) → n }) t)
  proofApplication t = R.returnTC (appendRaw t (proofArg (R.var zero []) ∷ []))
  freshProofApplication : R.Term → R.TC R.Term
  freshProofApplication t = proofApplication (shift t)

  Literal = ℕ × Bool
  Face = List Literal
  Faces = List Face

  meet : R.Term → R.Term → R.Term
  meet a b = R.def (quote Prim.primIMin) (varg a ∷ varg b ∷ [])
  interval : Bool → R.Term
  interval true = quoteTerm i1
  interval false = quoteTerm i0
  flip : Bool → Bool
  flip true = false
  flip false = true

  hasLiteral : Literal → Face → Bool
  hasLiteral x [] = false
  hasLiteral (n , true) ((m , true) ∷ xs) with eqNat n m
  ... | true = true
  ... | false = hasLiteral (n , true) xs
  hasLiteral (n , false) ((m , false) ∷ xs) with eqNat n m
  ... | true = true
  ... | false = hasLiteral (n , false) xs
  hasLiteral x (_ ∷ xs) = hasLiteral x xs

  insertLiteral : Literal → Face → Face
  insertLiteral x xs with hasLiteral x xs
  ... | true = xs
  ... | false = x ∷ xs
  unionFace : Face → Face → Face
  unionFace [] ys = ys
  unionFace (x ∷ xs) ys = insertLiteral x (unionFace xs ys)
  subsetFace : Face → Face → Bool
  subsetFace [] ys = true
  subsetFace (x ∷ xs) ys with hasLiteral x ys
  ... | true = subsetFace xs ys
  ... | false = false
  absorbed : Face → Faces → Bool
  absorbed x [] = false
  absorbed x (y ∷ ys) with subsetFace y x
  ... | true = true
  ... | false = absorbed x ys
  removeAbsorbed : Face → Faces → Faces
  removeAbsorbed x [] = []
  removeAbsorbed x (y ∷ ys) with subsetFace x y
  ... | true = removeAbsorbed x ys
  ... | false = y ∷ removeAbsorbed x ys
  insertFace : Face → Faces → Faces
  insertFace x ys with absorbed x ys
  ... | true = ys
  ... | false = x ∷ removeAbsorbed x ys
  unionFaces : Faces → Faces → Faces
  unionFaces [] ys = ys
  unionFaces (x ∷ xs) ys = insertFace x (unionFaces xs ys)
  productFaces : Faces → Faces → Faces
  productFaces [] ys = []
  productFaces (x ∷ xs) ys = unionFaces (mapList (unionFace x) ys) (productFaces xs ys)

  faces : Bool → R.Term → R.TC Faces
  faces positive (R.var n []) = R.returnTC (((n , positive) ∷ []) ∷ [])
  faces positive (R.def f (R.arg ai a ∷ [])) with R.primQNameEquality f (quote Prim.primINeg)
  ... | true = faces (flip positive) a
  ... | false = R.typeError (R.strErr "Unsupported unary face formula" ∷ R.nameErr f ∷ [])
  faces positive (R.def f (R.arg ai a ∷ R.arg bi b ∷ [])) with R.primQNameEquality f (quote Prim.primIMax)
  ... | true with positive
  ... | true = faces true a >>= λ x → faces true b >>= λ y → R.returnTC (unionFaces x y)
  ... | false = faces false a >>= λ x → faces false b >>= λ y → R.returnTC (productFaces x y)
  faces positive (R.def f (R.arg ai a ∷ R.arg bi b ∷ [])) | false with R.primQNameEquality f (quote Prim.primIMin)
  ... | true with positive
  ... | true = faces true a >>= λ x → faces true b >>= λ y → R.returnTC (productFaces x y)
  ... | false = faces false a >>= λ x → faces false b >>= λ y → R.returnTC (unionFaces x y)
  faces positive (R.def f (R.arg ai a ∷ R.arg bi b ∷ [])) | false | false =
    R.typeError (R.strErr "Unsupported binary face formula" ∷ R.nameErr f ∷ [])
  faces positive (R.def f []) with R.primQNameEquality f (quote i1)
  ... | true with positive
  ... | true = R.returnTC ([] ∷ [])
  ... | false = R.returnTC []
  faces positive (R.def f []) | false with R.primQNameEquality f (quote i0)
  ... | true with positive
  ... | true = R.returnTC []
  ... | false = R.returnTC ([] ∷ [])
  faces positive (R.def f []) | false | false = R.typeError (R.strErr "Unsupported constant face" ∷ R.nameErr f ∷ [])
  faces positive (R.con f []) with R.primQNameEquality f (quote i1)
  ... | true with positive
  ... | true = R.returnTC ([] ∷ [])
  ... | false = R.returnTC []
  faces positive (R.con f []) | false with R.primQNameEquality f (quote i0)
  ... | true with positive
  ... | true = R.returnTC []
  ... | false = R.returnTC ([] ∷ [])
  faces positive (R.con f []) | false | false = R.typeError (R.strErr "Unsupported constant face constructor" ∷ R.nameErr f ∷ [])
  faces positive t = R.typeError (R.strErr "Unsupported face syntax" ∷ [])

  faceTerm : Face → R.Term
  faceTerm [] = interval true
  faceTerm ((n , true) ∷ xs) = meet (R.var n []) (faceTerm xs)
  faceTerm ((n , false) ∷ xs) = meet (neg (R.var n [])) (faceTerm xs)
  facesTerm : Faces → R.Term
  facesTerm [] = interval false
  facesTerm (x ∷ xs) = join (faceTerm x) (facesTerm xs)

  containsTotalFace : Faces → Bool
  containsTotalFace [] = false
  containsTotalFace ([] ∷ xs) = true
  containsTotalFace (_ ∷ xs) = containsTotalFace xs

  proofApply : R.Term → R.Term → R.Term
  proofApply (R.lam v (R.abs s body)) proof = instantiateAt zero proof body
  proofApply t proof = appendRaw t (proofArg proof ∷ [])

  applySyntax : ℕ → R.Term → List (R.Arg R.Term) → R.TC R.Term
  applySyntax fuel t [] = R.returnTC t
  applySyntax zero t as = R.typeError (R.strErr "Reflected lambda application exhausted its bound" ∷ [])
  applySyntax (suc fuel) (R.lam v (R.abs s body)) (R.arg ai x ∷ xs) =
    applySyntax fuel (instantiateAt zero x body) xs
  applySyntax (suc fuel) t as = R.returnTC (appendRaw t as)

  choosePartial : R.Term → R.Term → R.Term → R.Term → R.TC R.Term
  choosePartial phi psi u v = faces true phi >>= λ left → chooseLeft (containsTotalFace left)
    where
    chooseRight : Bool → R.TC R.Term
    chooseRight true = R.returnTC (proofApply v (quoteTerm Prim.itIsOne))
    chooseRight false = R.typeError
      (R.strErr "A specialized partial-or has neither branch total: " ∷ R.termErr phi ∷ R.termErr psi ∷ [])
    chooseLeft : Bool → R.TC R.Term
    chooseLeft true = R.returnTC (proofApply u (quoteTerm Prim.itIsOne))
    chooseLeft false = faces true psi >>= λ right → chooseRight (containsTotalFace right)

  selectPartial : ℕ → R.Term → R.TC R.Term
  selectPartial zero t = R.typeError (R.strErr "Nested partial-or selection exhausted its bound" ∷ [])
  selectPartial (suc fuel) t@(R.def f (lev ∷ R.arg pi phi ∷ R.arg qi psi ∷ a ∷ R.arg ui u ∷ R.arg vi v ∷ o ∷ rest))
    with R.primQNameEquality f (quote Prim.primPOr)
  ... | true = choosePartial phi psi u v >>= λ branch → applySyntax 128 branch rest
    >>= selectPartial fuel
  ... | false = R.returnTC t
  selectPartial (suc fuel) t = R.returnTC t

  shiftFace : Face → Face
  shiftFace = mapList (λ { (n , b) → suc n , b })

  lookupFace : ℕ → Face → R.Term
  lookupFace n [] = R.var n []
  lookupFace n ((m , b) ∷ xs) with eqNat n m
  ... | true = interval b
  ... | false = lookupFace n xs

  mutual
    specialize : Face → R.Term → R.Term
    specialize face (R.var n []) = lookupFace n face
    specialize face (R.var n as) = R.var n (specializeArgs face as)
    specialize face (R.def f as) = R.def f (specializeArgs face as)
    specialize face (R.con f as) = R.con f (specializeArgs face as)
    specialize face (R.lam v (R.abs s t)) = R.lam v (R.abs s (specialize (shiftFace face) t))
    specialize face (R.pi (R.arg ai a) (R.abs s b)) =
      R.pi (R.arg ai (specialize face a)) (R.abs s (specialize (shiftFace face) b))
    specialize face (R.agda-sort (R.set t)) = R.agda-sort (R.set (specialize face t))
    specialize face t = t
    specializeArgs : Face → List (R.Arg R.Term) → List (R.Arg R.Term)
    specializeArgs face [] = []
    specializeArgs face (R.arg i t ∷ ts) = R.arg i (specialize face t) ∷ specializeArgs face ts

  mutual
    replaceProof : ℕ → R.Term → R.Term
    replaceProof depth (R.var n []) with eqNat depth n
    ... | true = quoteTerm Prim.itIsOne
    ... | false = R.var n []
    replaceProof depth (R.var n as) = R.var n (replaceProofArgs depth as)
    replaceProof depth (R.def f as) = R.def f (replaceProofArgs depth as)
    replaceProof depth (R.con f as) = R.con f (replaceProofArgs depth as)
    replaceProof depth (R.lam v (R.abs s t)) = R.lam v (R.abs s (replaceProof (suc depth) t))
    replaceProof depth (R.pi (R.arg ai a) (R.abs s b)) =
      R.pi (R.arg ai (replaceProof depth a)) (R.abs s (replaceProof (suc depth) b))
    replaceProof depth (R.agda-sort (R.set t)) = R.agda-sort (R.set (replaceProof depth t))
    replaceProof depth t = t
    replaceProofArgs : ℕ → List (R.Arg R.Term) → List (R.Arg R.Term)
    replaceProofArgs depth [] = []
    replaceProofArgs depth (R.arg i t ∷ ts) = R.arg i (replaceProof depth t) ∷ replaceProofArgs depth ts

  opposite : Literal → Face → Bool
  opposite (n , b) [] = false
  opposite (n , true) ((m , false) ∷ xs) with eqNat n m
  ... | true = true
  ... | false = opposite (n , true) xs
  opposite (n , false) ((m , true) ∷ xs) with eqNat n m
  ... | true = true
  ... | false = opposite (n , false) xs
  opposite x (_ ∷ xs) = opposite x xs
  inconsistent : Face → Bool
  inconsistent [] = false
  inconsistent (x ∷ xs) with opposite x xs
  ... | true = true
  ... | false = inconsistent xs

  headInfo : R.Term → List R.ErrorPart
  headInfo (R.def f as) = R.nameErr f ∷ R.strErr " with argument count " ∷ R.termErr (R.lit (R.nat (length as))) ∷ []
  headInfo (R.var n as) = R.strErr "variable " ∷ R.termErr (R.lit (R.nat n))
    ∷ R.strErr " with argument count " ∷ R.termErr (R.lit (R.nat (length as))) ∷ []
  headInfo _ = R.strErr "other syntax" ∷ []

  mutual
    shape : ℕ → R.Term → List R.ErrorPart
    shape zero t = headInfo t
    shape (suc n) (R.def f as) = R.nameErr f ∷ R.strErr "(" ∷ append (shapes n as) (R.strErr ")" ∷ [])
    shape (suc n) (R.var x as) = R.strErr "v" ∷ R.termErr (R.lit (R.nat x)) ∷ R.strErr "(" ∷ append (shapes n as) (R.strErr ")" ∷ [])
    shape (suc n) (R.con f as) = R.nameErr f ∷ R.strErr "(" ∷ append (shapes n as) (R.strErr ")" ∷ [])
    shape (suc n) (R.lam v (R.abs s t)) = R.strErr "lam[" ∷ append (shape n t) (R.strErr "]" ∷ [])
    shape (suc n) t = headInfo t
    shapes : ℕ → List (R.Arg R.Term) → List R.ErrorPart
    shapes n [] = []
    shapes n (R.arg i t ∷ ts) = append (shape n t) (R.strErr "; " ∷ shapes n ts)
  pointCenter : R.Term → Centers → R.TC R.Term
  pointCenter (R.var n []) cs = lookupCenter n cs
  pointCenter a cs = R.typeError (append (R.strErr "Non-point hcomp reached point traversal: " ∷ []) (headInfo a))

  mutual
    size : R.Term → ℕ
    size (R.def f as) = suc (sizes as)
    size (R.var n as) = suc (sizes as)
    size (R.con f as) = suc (sizes as)
    size (R.lam v (R.abs s t)) = suc (size t)
    size (R.pi (R.arg ai a) (R.abs s b)) = suc (size a + size b)
    size _ = 1
    sizes : List (R.Arg R.Term) → ℕ
    sizes [] = zero
    sizes (R.arg i t ∷ ts) = size t + sizes ts

  any : Bool → Bool → Bool
  any true b = true
  any false b = b
  mutual
    unknowns : R.Term → Bool
    unknowns R.unknown = true
    unknowns (R.def f as) = unknownArgs as
    unknowns (R.var n as) = unknownArgs as
    unknowns (R.con f as) = unknownArgs as
    unknowns (R.lam v (R.abs s t)) = unknowns t
    unknowns (R.pi (R.arg ai a) (R.abs s b)) = any (unknowns a) (unknowns b)
    unknowns (R.agda-sort (R.set t)) = unknowns t
    unknowns (R.meta m as) = true
    unknowns (R.pat-lam cs as) = any (unknownClauses cs) (unknownArgs as)
    unknowns _ = false
    unknownArgs : List (R.Arg R.Term) → Bool
    unknownArgs [] = false
    -- Non-reconstructing quotation omits inferable hidden parameters of
    -- projections.  These are ordinary implicit arguments; visible
    -- placeholders and all unsolved metavariables still fail closed.
    unknownArgs (R.arg (R.arg-info R.hidden m) R.unknown ∷ ts) = unknownArgs ts
    unknownArgs (R.arg i t ∷ ts) = any (unknowns t) (unknownArgs ts)
    unknownClauses : List R.Clause → Bool
    unknownClauses [] = false
    unknownClauses (R.clause tel ps t ∷ cs) = any (unknowns t) (unknownClauses cs)
    unknownClauses (_ ∷ cs) = unknownClauses cs
  rejectUnknowns : R.Term → R.TC Unit.⊤
  rejectUnknowns t with unknowns t
  ... | true = R.typeError (R.strErr "A reflected placeholder remains after typed path-application repair" ∷ [])
  ... | false = R.returnTC Unit.tt

  mutual
    rebuildSpine : ℕ → R.Term → List (R.Arg R.Term) → R.TC R.Term
    rebuildSpine fuel t [] = R.returnTC t
    rebuildSpine zero t as = R.typeError (R.strErr "Typed named-spine reconstruction exhausted its bound" ∷ [])
    rebuildSpine (suc fuel) t as =
      R.debugPrint "point-saturation" 0 (append (R.strErr "Inferring spine prefix: " ∷ []) (headInfo t)) >>
      R.withExpandLast false (R.inferType t) >>= R.reduce >>= λ ty → rebuildStep fuel ty t as
    rebuildStep : ℕ → R.Term → R.Term → List (R.Arg R.Term) → R.TC R.Term
    rebuildStep fuel (R.pi (R.arg ai a) b) t (R.arg xi x ∷ xs) =
      rebuildSpine fuel (appendRaw t (R.arg ai x ∷ [])) xs
    rebuildStep fuel (R.def f (R.arg li lev ∷ R.arg ai fam ∷ R.arg xi x ∷ R.arg yi y ∷ []))
      t (R.arg ri r ∷ rs) with R.primQNameEquality f (quote PathP)
    ... | true = rebuildSpine fuel
      (R.def (quote pathAt) (hiddenArg (repair lev) ∷ hiddenArg (repair fam) ∷ hiddenArg (repair x) ∷ hiddenArg (repair y)
        ∷ varg t ∷ varg r ∷ [])) rs
    ... | false = R.typeError (R.strErr "Non-function named-spine result type: " ∷ R.nameErr f ∷ [])
    rebuildStep fuel ty t [] = R.returnTC t
    rebuildStep fuel ty t as = R.typeError
      (append (R.strErr "Unsupported named-spine result type: " ∷ []) (headInfo ty))

    evaluatePath : ℕ → R.Term → R.Term → R.Term → R.Term → R.Term → R.Term
      → List (R.Arg R.Term) → R.TC R.Term
    evaluatePath fuel lev fam x y (R.lam v (R.abs s body)) r rs =
      R.debugPrint "point-saturation" 0 (R.strErr "Beta-reducing named path lambda" ∷ []) >>
      rebuildSpine fuel (instantiateAt zero r body) rs
    evaluatePath fuel lev fam x y t r rs =
      R.debugPrint "point-saturation" 0 (append (R.strErr "Named path remained headed by " ∷ []) (headInfo t)) >>
      rebuildSpine fuel
        (R.def (quote pathAt) (hiddenArg (repair lev) ∷ hiddenArg (repair fam) ∷ hiddenArg (repair x) ∷ hiddenArg (repair y)
          ∷ varg t ∷ varg r ∷ [])) rs

  rebuildTop : R.Term → R.TC R.Term
  rebuildTop (R.def f as) = rebuildSpine 128 (R.def f []) as
  rebuildTop (R.var n as) = rebuildSpine 128 (R.var n []) as
  rebuildTop (R.con f as) = rebuildSpine 128 (R.con f []) as
  rebuildTop t = R.returnTC t


  contextShape : R.Telescope → List R.ErrorPart
  contextShape [] = []
  contextShape ((s , R.arg i t) ∷ ts) = R.strErr s ∷ R.strErr " : " ∷
    append (shape 1 t) (R.strErr "\n" ∷ contextShape ts)
  closeType : R.Telescope → R.Term → R.Term
  closeType [] t = t
  closeType ((s , a) ∷ ts) t = R.pi a (R.abs s (closeType ts t))
  closeTerm : R.Telescope → R.Term → R.Term
  closeTerm [] t = t
  closeTerm ((s , R.arg (R.arg-info v m) a) ∷ ts) t = R.lam v (R.abs s (closeTerm ts t))
  contextArguments : R.Telescope → List (R.Arg R.Term)
  contextArguments [] = []
  contextArguments ((s , R.arg ai a) ∷ ts) = R.arg ai (R.var (length ts) []) ∷ contextArguments ts
  contextPatterns : R.Telescope → List (R.Arg R.Pattern)
  contextPatterns [] = []
  contextPatterns ((s , R.arg ai a) ∷ ts) = R.arg ai (R.var (length ts)) ∷ contextPatterns ts

  shareGenerated : R.Term → R.Term → R.TC R.Term
  shareGenerated ty t with less (size t) 1024
  ... | true = R.returnTC t
  ... | false = R.getContext >>= λ ctx →
    R.freshName "radialPoint" >>= λ name →
    R.inContext []
      (R.declareDef (varg name) (closeType ctx ty) >>
       R.defineFun name (R.clause ctx (contextPatterns ctx) t ∷ [])) >>
    R.debugPrint "point-saturation" 0 (R.strErr "Shared cubical point: " ∷ R.nameErr name ∷ []) >>
    R.returnTC (R.def name (contextArguments ctx))

  mutual
    findHfill : R.Term → R.TC R.Definition
    findHfill (R.def f as) with String.primStringEquality (R.primShowQName f)
      "Cubical.Core.Primitives..extendedlambda3"
    ... | true = R.getDefinition f
    ... | false = findHfillArgs as
    findHfill (R.var n as) = findHfillArgs as
    findHfill (R.con n as) = findHfillArgs as
    findHfill (R.lam v (R.abs s t)) = findHfill t
    findHfill (R.pi (R.arg ai a) (R.abs s b)) = R.catchTC (findHfill a) (findHfill b)
    findHfill _ = R.typeError (R.strErr "No named hfill system here" ∷ [])
    findHfillArgs : List (R.Arg R.Term) → R.TC R.Definition
    findHfillArgs [] = R.typeError (R.strErr "No named hfill system in arguments" ∷ [])
    findHfillArgs (R.arg i t ∷ ts) = R.catchTC (findHfill t) (findHfillArgs ts)

macro
  sharePoint : R.Term → R.Term → R.TC Unit.⊤
  sharePoint term hole = R.inferType term >>= λ ty →
    makeAuxiliaryDef "sharedPoint" ty term >>= R.unify hole

  inspectHfill : R.Term → R.Term → R.TC Unit.⊤
  inspectHfill term hole = R.withReconstructed true
    (R.normalise term >>= findHfill >>= R.quoteTC >>= λ d → R.typeError (R.termErr d ∷ []))

  normalPoint : R.Term → R.Term → R.TC Unit.⊤
  normalPoint term hole = R.withReconstructed true (R.normalise term >>= λ t →
    R.debugPrint "point-saturation" 0
      (R.strErr "Normalized point node count: " ∷ R.termErr (R.lit (R.nat (size t))) ∷ []) >> R.unify hole t)

  saturatePoint : R.Term → R.Term → R.Term → R.Term → R.Term → R.Term → R.TC Unit.⊤
  saturatePoint x y z r term hole = R.inferType x >>= R.normalise >>= λ ax →
    R.inferType y >>= R.normalise >>= λ ay → R.inferType z >>= R.normalise >>= λ az →
    R.withReconstructed true (R.normalise term >>= λ t →
      R.debugPrint "point-saturation" 0 (R.strErr "Point saturation: normalized input" ∷ []) >>
      (saturate r ((ax , x) ∷ (ay , y) ∷ (az , z) ∷ []) t >>= λ u →
        R.debugPrint "point-saturation" 0 (R.strErr "Point saturation: generated filler" ∷ []) >>
        R.getContext >>= λ ctx → scope (length ctx) [] u >> R.unify hole u >>
        R.debugPrint "point-saturation" 0 (R.strErr "Point saturation: checked filler" ∷ [])))

-- A rule keeps a named cubical operation intact during normalization and
-- supplies its checked radial filler for the all-point case.
RadialRule : Type₀
RadialRule = R.Name × (R.Term → Centers → List (R.Arg R.Term) → R.TC R.Term)

composition-rule : (operation radial : R.Name) → RadialRule
composition-rule operation radial = operation , expand
  where
  expand : R.Term → Centers → List (R.Arg R.Term) → R.TC R.Term
  expand r cs (lx ∷ ly ∷ lz ∷ a ∷ b ∷ c ∷ f ∷ g ∷ x ∷ y ∷ z ∷ p ∷ q ∷ h ∷ i ∷ j ∷ []) =
    R.debugPrint "point-saturation" 0 (R.strErr "Recognized functor atom type arguments: " ∷ R.termErr (argValue a) ∷ R.termErr (argValue b) ∷ R.termErr (argValue c) ∷ []) >>
    R.reduce (argValue a) >>= λ ax → center ax cs >>= λ x₀ →
    R.noConstraints (R.unify (argValue p)
      (R.def (quote constantPath) (lx ∷ a ∷ varg x₀ ∷ []))) >>
    R.noConstraints (R.unify (argValue q)
      (R.def (quote constantPath) (lx ∷ a ∷ varg x₀ ∷ []))) >>
    R.debugPrint "point-saturation" 0 (R.strErr "Retained exact all-point functor-composition atom" ∷ []) >>
    R.returnTC (R.def radial
      (lx ∷ ly ∷ lz ∷ a ∷ b ∷ c ∷ f ∷ g ∷ varg x₀ ∷ varg r ∷ h ∷ i ∷ j ∷ []))
  expand r cs as = R.typeError
    (R.strErr "Unexpected functor-composition atom arity: " ∷ R.termErr (R.lit (R.nat (length as))) ∷ [])

pair-rule : (operation radial : R.Name) → RadialRule
pair-rule operation radial = operation , expand
  where
  expand : R.Term → Centers → List (R.Arg R.Term) → R.TC R.Term
  expand r cs (lx ∷ ly ∷ a ∷ b ∷ f ∷ x ∷ i ∷ j ∷ k ∷ []) =
    R.reduce (argValue a) >>= λ ax → center ax cs >>= λ x₀ →
    R.noConstraints (R.unify (argValue x) x₀) >>
    R.debugPrint "point-saturation" 0 (R.strErr "Retained exact Pair.unit radial atom" ∷ []) >>
    R.returnTC (R.def radial
      (lx ∷ ly ∷ ly ∷ a ∷ b ∷ b ∷ f ∷ varg (vlam "v" (R.var zero []))
        ∷ varg x₀ ∷ varg r ∷ i ∷ j ∷ k ∷ []))
  expand r cs as = R.typeError
    (R.strErr "Unexpected Pair.unit atom arity: " ∷ R.termErr (R.lit (R.nat (length as))) ∷ [])

module WithRules (rules : List RadialRule) where
  private
    dispatch : R.Name → List RadialRule → R.Term → Centers → List (R.Arg R.Term)
      → R.TC R.Term → R.TC R.Term
    dispatch f [] r cs as fallback = fallback
    dispatch f ((name , expand) ∷ rest) r cs as fallback with R.primQNameEquality f name
    ... | true = expand r cs as
    ... | false = dispatch f rest r cs as fallback

    protect : List RadialRule → R.TC R.Term → R.TC R.Term
    protect [] m = m
    protect rs@(_ ∷ _) m = R.withReduceDefs (false , mapList fst rs) m

    normalizeTemporary : R.Term → R.TC R.Term
    normalizeTemporary term = protect rules
      (selectPartial 128 (repair term) >>= λ t →
      rejectUnknowns (repair t) >>
      R.runSpeculative
        (R.catchTC (R.withReconstructed false (R.noConstraints (R.reduce (repair t))))
          (R.debugPrint "point-saturation" 0 (append (R.strErr "Rebuilding named spine: " ∷ []) (headInfo (repair t))) >>
           rebuildTop (repair t) >>= λ v → rejectUnknowns v >>
           R.debugPrint "point-saturation" 0 (R.strErr "Reducing rebuilt spine" ∷ []) >>
           R.withReconstructed false (R.withExpandLast false (R.noConstraints (R.reduce v))))
         >>= λ u → R.returnTC (u , false)))

    mutual
      saturateValue : ℕ → R.Term → Centers → R.Term → R.TC R.Term
      saturateValue zero r cs term = R.typeError
        (append (R.strErr "Point saturation exhausted its structural expansion bound at " ∷ []) (shape 1 term))
      saturateValue (suc fuel) r cs (R.def f as) = dispatch f rules r cs as
        (normalizeTemporary (R.def f as) >>= saturateValue′ fuel r cs)
      saturateValue (suc fuel) r cs term =
        normalizeTemporary term >>= saturateValue′ fuel r cs

      saturateValue′ : ℕ → R.Term → Centers → R.Term → R.TC R.Term
      saturateValue′ fuel r cs (R.var n as) = saturateValueArgs fuel r cs as >>= λ bs → R.returnTC (R.var n bs)
      saturateValue′ fuel r cs (R.def f as) with R.primQNameEquality f (quote Prim.primHComp)
      ... | true = hcompValue fuel r cs as
      ... | false with R.primQNameEquality f (quote Prim.primTransp)
      ... | true = transpValue fuel r cs as
      ... | false with R.primQNameEquality f (quote Prim.primPOr)
      ... | true = partialValue fuel r cs as
      ... | false = dispatch f rules r cs as
        (R.typeError (R.strErr "Opaque point-valued operation during saturation: " ∷ R.nameErr f ∷ []))
      saturateValue′ fuel r cs term = R.typeError (R.strErr "Unexpected point-value syntax during saturation" ∷ [])

      saturateValueArgs : ℕ → R.Term → Centers → List (R.Arg R.Term) → R.TC (List (R.Arg R.Term))
      saturateValueArgs fuel r cs [] = R.returnTC []
      saturateValueArgs fuel r cs (R.arg i t ∷ ts) = saturateValue fuel r cs t >>= λ u →
        saturateValueArgs fuel r cs ts >>= λ us → R.returnTC (R.arg i u ∷ us)

      saturateSystem : ℕ → R.Term → Centers → R.Term → R.Term → R.Term → R.Term → R.TC R.Term
      saturateSystem fuel r cs lev a phi u = R.extendContext "k" intervalArg
        (freshApplication u >>= λ uk →
          saturatePartial fuel (shift r) (shiftCenters 1 cs) (shift lev) (shift a) (shift phi) uk)
        >>= λ body → R.returnTC (vlam "k" body)

      saturatePartial : ℕ → R.Term → Centers → R.Term → R.Term → R.Term → R.Term → R.TC R.Term
      saturatePartial fuel r cs lev a phi u = faces true phi >>= saturateFaces fuel r cs lev a u

      saturateFace : ℕ → R.Term → Centers → R.Term → R.Term → Face → R.TC R.Term
      saturateFace fuel r cs a u face with inconsistent face
      ... | true = center a cs >>= λ point → R.returnTC (vlam "o" (shift point))
      ... | false = R.extendContext "o" (faceArg (faceTerm face))
        (freshProofApplication u >>= λ value →
          saturateValue fuel (shift r) (shiftCenters 1 cs)
            (specialize (shiftFace face) (replaceProof zero value)))
        >>= λ body → R.returnTC (vlam "o" body)

      saturateFaces : ℕ → R.Term → Centers → R.Term → R.Term → R.Term → Faces → R.TC R.Term
      saturateFaces fuel r cs lev a u [] = center a cs >>= λ point → R.returnTC (vlam "o" (shift point))
      saturateFaces fuel r cs lev a u (face ∷ []) = saturateFace fuel r cs a u face
      saturateFaces fuel r cs lev a u (face ∷ rest@(_ ∷ _)) =
        saturateFace fuel r cs a u face >>= λ first → saturateFaces fuel r cs lev a u rest >>= λ last →
        R.returnTC (R.def (quote Prim.primPOr)
          (hiddenArg lev ∷ varg (faceTerm face) ∷ varg (facesTerm rest)
          ∷ hiddenArg (vlam "o" (shift a)) ∷ varg first ∷ varg last ∷ []))

      hcompValue : ℕ → R.Term → Centers → List (R.Arg R.Term) → R.TC R.Term
      hcompValue fuel r cs (R.arg li lev ∷ R.arg ai a ∷ R.arg fi phi ∷ R.arg ui u ∷ R.arg bi b ∷ []) =
        R.reduce a >>= λ a′ → pointCenter a′ cs >>= λ point → saturateSystem fuel r cs lev a′ phi u >>= λ u′ →
        saturateValue fuel r cs b >>= λ b′ → systemApplication (shift u′) >>= λ uk →
        shareGenerated a (R.def (quote Prim.primHComp)
          (R.arg li lev ∷ R.arg ai a ∷ R.arg fi (join phi (neg r))
          ∷ R.arg ui (vlam "k" (R.def (quote Prim.primPOr)
            (hiddenArg (shift lev) ∷ varg (shift phi) ∷ varg (neg (shift r))
            ∷ hiddenArg (vlam "o" (shiftN 2 a)) ∷ varg uk
            ∷ varg (vlam "o" (shiftN 2 point)) ∷ []))) ∷ R.arg bi b′ ∷ []))
      hcompValue fuel r cs as = R.typeError (R.strErr "Unexpected point hcomp signature" ∷ [])

      transpValue : ℕ → R.Term → Centers → List (R.Arg R.Term) → R.TC R.Term
      transpValue fuel r cs (R.arg li lev ∷ R.arg ai a ∷ R.arg fi phi ∷ R.arg bi b ∷ []) =
        saturateValue fuel r cs b >>= λ b′ →
        let result = R.def (quote Prim.primTransp)
              (R.arg li lev ∷ R.arg ai a ∷ R.arg fi (join phi (neg r)) ∷ R.arg bi b′ ∷ [])
        in R.inferType result >>= λ ty → shareGenerated ty result
      transpValue fuel r cs as = R.typeError (R.strErr "Unexpected point transp signature" ∷ [])

      partialValue : ℕ → R.Term → Centers → List (R.Arg R.Term) → R.TC R.Term
      partialValue fuel r cs (R.arg li lev ∷ R.arg pi phi ∷ R.arg qi psi ∷ R.arg ai a
        ∷ R.arg ui u ∷ R.arg vi v ∷ R.arg oi o ∷ []) =
        R.typeError (R.strErr "A point partial-or remained opaque after face specialization" ∷ [])
      partialValue fuel r cs as = R.typeError (R.strErr "Unexpected point partial-or signature" ∷ [])

  macro
    saturatePointValue : R.Term → R.Term → R.Term → R.Term → R.Term → R.Term → R.TC Unit.⊤
    saturatePointValue x y z r term hole = R.inferType x >>= R.normalise >>= λ ax →
      R.inferType y >>= R.normalise >>= λ ay → R.inferType z >>= R.normalise >>= λ az →
      R.withReconstructed true
        (saturateValue 96 r ((ax , x) ∷ (ay , y) ∷ (az , z) ∷ []) term >>= λ u →
          R.debugPrint "point-saturation" 0 (R.strErr "Point saturation: generated eta-expanded filler" ∷ []) >>
          R.unify hole u >>
          R.debugPrint "point-saturation" 0 (R.strErr "Point saturation: checked eta-expanded filler" ∷ []))

open WithRules [] public
