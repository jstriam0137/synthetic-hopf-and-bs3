{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.ExteriorSquarefreeBasis where

-- The actual iterated-dual exterior ring has its actual F₂ basis of
-- squarefree masks. Its coefficient group is additively equivalent to
-- the genuine direct sum on those masks, with exact basis formulas.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Data.Nat.Base using (ℕ; zero; suc)
open import Cubical.Data.Bool.Base using (Bool; false; true)
open import Cubical.Data.Unit using (Unit; tt)
open import Cubical.Data.Sigma using (_×_; ΣPathP)
open import Cubical.Algebra.CommRing
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Properties using (addGroupHom)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
import Cubical.Algebra.DirectSum.DirectSumHIT.UniversalProperty as UP
import HopfInvariantOne.Algebra.DirectSumSelection as Selection
import HopfInvariantOne.Algebra.ExteriorTensorBasis as E
import HopfInvariantOne.Algebra.AugmentedTensorContraction as AC

Mask : ℕ → Type₀
Mask zero = Unit
Mask (suc n) = Bool × Mask n

emptyMask : (n : ℕ) → Mask n
emptyMask zero = tt
emptyMask (suc n) = false , emptyMask n

module Coefficient (n : ℕ) where
  private module R = CommRingStr (E.Ring n .snd)

  constant linear : AbGroupHom (E.Coefficient n) (E.Coefficient (suc n))
  constant = (λ r → r , R.0r) , makeIsGroupHom
    (λ r s → ΣPathP (refl , sym (R.+IdL R.0r)))
  linear = (λ r → R.0r , r) , makeIsGroupHom
    (λ r s → ΣPathP (sym (R.+IdL R.0r) , refl))

  first second : AbGroupHom (E.Coefficient (suc n)) (E.Coefficient n)
  first = fst , makeIsGroupHom (λ _ _ → refl)
  second = snd , makeIsGroupHom (λ _ _ → refl)

basis : (n : ℕ) → Mask n → AbGroupHom AC.Scalars (E.Coefficient n)
basis zero m = idGroupHom
basis (suc n) (false , m) = compGroupHom (basis n m) (Coefficient.constant n)
basis (suc n) (true , m) = compGroupHom (basis n m) (Coefficient.linear n)

monomial : (n : ℕ) → Mask n → E.Ring n .fst
monomial n m = basis n m .fst true

module At (n : ℕ) where
  private module S = Selection.Construction (Mask n) (λ _ → AC.Scalars)

  Group : AbGroup ℓ-zero
  Group = S.Total

  coefficient : (m : Mask n) → AbGroupHom AC.Scalars Group
  coefficient = S.basis

  decode : AbGroupHom Group (E.Coefficient n)
  decode = UP.⊕HIT→H-hom (Mask n) S.Carrier S.structure (E.Coefficient n) (basis n)

  prefix : Bool → AbGroupHom Group (Selection.Construction.Total (Mask (suc n)) (λ _ → AC.Scalars))
  prefix b = UP.⊕HIT→H-hom (Mask n) S.Carrier S.structure
    (Selection.Construction.Total (Mask (suc n)) (λ _ → AC.Scalars))
    (λ m → Selection.Construction.basis (Mask (suc n)) (λ _ → AC.Scalars) (b , m))

prefix-constant : (n : ℕ) (x : At.Group n .fst)
  → At.decode (suc n) .fst (At.prefix n false .fst x)
    ≡ Coefficient.constant n .fst (At.decode n .fst x)
prefix-constant n = Selection.Construction.hom-agreement (Mask n) (λ _ → AC.Scalars) (E.Coefficient (suc n))
  (compGroupHom (At.prefix n false) (At.decode (suc n)))
  (compGroupHom (At.decode n) (Coefficient.constant n)) (λ m b → refl)

prefix-linear : (n : ℕ) (x : At.Group n .fst)
  → At.decode (suc n) .fst (At.prefix n true .fst x)
    ≡ Coefficient.linear n .fst (At.decode n .fst x)
prefix-linear n = Selection.Construction.hom-agreement (Mask n) (λ _ → AC.Scalars) (E.Coefficient (suc n))
  (compGroupHom (At.prefix n true) (At.decode (suc n)))
  (compGroupHom (At.decode n) (Coefficient.linear n)) (λ m b → refl)

encode : (n : ℕ) → AbGroupHom (E.Coefficient n) (At.Group n)
encode zero = At.coefficient zero tt
encode (suc n) = addGroupHom (E.Coefficient (suc n)) (At.Group (suc n))
  (compGroupHom (compGroupHom (Coefficient.first n) (encode n)) (At.prefix n false))
  (compGroupHom (compGroupHom (Coefficient.second n) (encode n)) (At.prefix n true))

encode-basis : (n : ℕ) (m : Mask n) (b : Bool)
  → encode n .fst (basis n m .fst b) ≡ At.coefficient n m .fst b
encode-basis zero tt b = refl
encode-basis (suc n) (false , m) b = cong₂ (AbGroupStr._+_ (At.Group (suc n) .snd))
    (cong (At.prefix n false .fst) (encode-basis n m b))
    (IsGroupHom.pres1 (compGroupHom (encode n) (At.prefix n true) .snd))
  ∙ AbGroupStr.+IdR (At.Group (suc n) .snd) (At.coefficient (suc n) (false , m) .fst b)
encode-basis (suc n) (true , m) b = cong₂ (AbGroupStr._+_ (At.Group (suc n) .snd))
    (IsGroupHom.pres1 (compGroupHom (encode n) (At.prefix n false) .snd))
    (cong (At.prefix n true .fst) (encode-basis n m b))
  ∙ AbGroupStr.+IdL (At.Group (suc n) .snd) (At.coefficient (suc n) (true , m) .fst b)

encode-decode : (n : ℕ) (x : At.Group n .fst) → encode n .fst (At.decode n .fst x) ≡ x
encode-decode n = Selection.Construction.hom-agreement (Mask n) (λ _ → AC.Scalars) (At.Group n)
  (compGroupHom (At.decode n) (encode n)) idGroupHom (encode-basis n)

decode-encode : (n : ℕ) (r : E.Coefficient n .fst) → At.decode n .fst (encode n .fst r) ≡ r
decode-encode zero r = refl
decode-encode (suc n) (r , s) = IsGroupHom.pres· (At.decode (suc n) .snd)
    (At.prefix n false .fst (encode n .fst r)) (At.prefix n true .fst (encode n .fst s))
  ∙ cong₂ (AbGroupStr._+_ (E.Coefficient (suc n) .snd))
    (prefix-constant n (encode n .fst r) ∙ cong (Coefficient.constant n .fst) (decode-encode n r))
    (prefix-linear n (encode n .fst s) ∙ cong (Coefficient.linear n .fst) (decode-encode n s))
  ∙ ΣPathP (CommRingStr.+IdR (E.Ring n .snd) r , CommRingStr.+IdL (E.Ring n .snd) s)

equivalence : (n : ℕ) → AbGroupEquiv (E.Coefficient n) (At.Group n)
equivalence n .fst = isoToEquiv (iso (encode n .fst) (At.decode n .fst) (encode-decode n) (decode-encode n))
equivalence n .snd = encode n .snd
