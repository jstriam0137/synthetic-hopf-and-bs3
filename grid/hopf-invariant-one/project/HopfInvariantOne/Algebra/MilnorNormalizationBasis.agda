{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Algebra.MilnorNormalizationBasis where

-- Normalization is exactly the genuine monomial subgroup with every
-- tensor slot occupied. This is proved for every polynomial, including
-- all possible cancellations, using diagonal counit erasures.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat.Base using (ℕ; zero; suc)
open import Cubical.Data.Bool.Base using (Bool; true; false; not; _and_)
open import Cubical.Data.Bool.Properties using (false≢true; and-zeroʳ)
open import Cubical.Data.Empty using (⊥)
import Cubical.Data.Empty as Empty
import Cubical.Data.FinData.Base as Fin
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.Subgroup using (kerGroup≡)
import HopfInvariantOne.Algebra.MilnorFullCofaces as Full
import HopfInvariantOne.Algebra.MilnorNormalized as MN
import HopfInvariantOne.Algebra.MilnorSelection as Selection
import HopfInvariantOne.Algebra.PolynomialCoefficients as Coefficients
import HopfInvariantOne.Algebra.MayTensorWeight as Weight

allFin : (n : ℕ) → (Fin.Fin n → Bool) → Bool
allFin zero f = true
allFin (suc n) f = f Fin.zero and allFin n (λ j → f (Fin.suc j))

private
  and-left : (a b : Bool) → a and b ≡ true → a ≡ true
  and-left false b chosen = Empty.rec (false≢true chosen)
  and-left true b chosen = refl
  and-right : (a b : Bool) → a and b ≡ true → b ≡ true
  and-right false b chosen = Empty.rec (false≢true chosen)
  and-right true b chosen = chosen
  not-true→false : (b : Bool) → not b ≡ true → b ≡ false
  not-true→false false chosen = refl
  not-true→false true chosen = Empty.rec (false≢true chosen)

all-sound : (n : ℕ) (f : Fin.Fin n → Bool) → allFin n f ≡ true
  → (j : Fin.Fin n) → f j ≡ true
all-sound zero f chosen ()
all-sound (suc n) f chosen Fin.zero = and-left (f Fin.zero) (allFin n (λ j → f (Fin.suc j))) chosen
all-sound (suc n) f chosen (Fin.suc j) = all-sound n (λ i → f (Fin.suc i))
  (and-right (f Fin.zero) (allFin n (λ i → f (Fin.suc i))) chosen) j

all-complete : (n : ℕ) (f : Fin.Fin n → Bool) → ((j : Fin.Fin n) → f j ≡ true)
  → allFin n f ≡ true
all-complete zero f chosen = refl
all-complete (suc n) f chosen = cong₂ _and_ (chosen Fin.zero)
  (all-complete n (λ j → f (Fin.suc j)) (λ j → chosen (Fin.suc j)))

emptySlot : (n : ℕ) → Fin.Fin n → Selection.At.P.Monomial n → Bool
emptySlot zero ()
emptySlot (suc n) j = Selection.Slot.E.allKept n j

occupied : (n : ℕ) → Fin.Fin n → Selection.At.P.Monomial n → Bool
occupied n j m = not (emptySlot n j m)

normalMonomial : (n : ℕ) → Selection.At.P.Monomial n → Bool
normalMonomial n m = allFin n (λ j → occupied n j m)

module At (n : ℕ) where
  open Selection.At n public
  module W = Weight.Construction n
  module Coefficient = Coefficients.Construction W.Variable W.variable-discrete
  module Basis = S.Subset (normalMonomial n)

  private
    select-all : (x : Full.C n .fst) → S.select (λ _ → true) .fst x ≡ x
    select-all x = cong P.decode (S.S.select-all (P.encode .fst x)) ∙ P.decode-encode x

  fixed-all : (k : ℕ) (predicates : Fin.Fin k → P.Monomial → Bool)
    (x : Full.C n .fst) → ((j : Fin.Fin k) → S.select (predicates j) .fst x ≡ x)
    → S.select (λ m → allFin k (λ j → predicates j m)) .fst x ≡ x
  fixed-all zero predicates x fixed = select-all x
  fixed-all (suc k) predicates x fixed =
    sym (D.select-compose (predicates Fin.zero)
      (λ m → allFin k (λ j → predicates (Fin.suc j) m)) x)
    ∙ cong (S.select (predicates Fin.zero) .fst)
        (fixed-all k (λ j → predicates (Fin.suc j)) x (λ j → fixed (Fin.suc j)))
    ∙ fixed Fin.zero

monomial-normal : (n : ℕ) (m : At.P.Monomial n) → normalMonomial n m ≡ true
  → MN.Normalized n (At.P.monomial-value n m)
monomial-normal zero m chosen ()
monomial-normal (suc n) m chosen j = Selection.Slot.erasure→deletion n j (At.P.monomial-value (suc n) m)
  (Selection.Slot.E.on-monomial n j m
    ∙ cong (λ b → At.D.conditional (suc n) b (At.P.monomial-value (suc n) m))
        (not-true→false (emptySlot (suc n) j m)
          (all-sound (suc n) (λ i → occupied (suc n) i m) chosen j)))

normal-monomial : (n : ℕ) (m : At.P.Monomial n)
  → MN.Normalized n (At.P.monomial-value n m) → normalMonomial n m ≡ true
normal-monomial zero m normal = refl
normal-monomial (suc n) m normal = all-complete (suc n) (λ j → occupied (suc n) j m) slot-occupied
  where
  slot-occupied : (j : Fin.Fin (suc n)) → occupied (suc n) j m ≡ true
  slot-occupied j = cases (emptySlot (suc n) j m) refl
    where
    cases : (b : Bool) → emptySlot (suc n) j m ≡ b → not b ≡ true
    cases false empty = refl
    cases true empty = Empty.rec (At.Coefficient.monomial-nonzero (suc n) m
      (sym (Selection.Slot.E.on-monomial n j m
        ∙ cong (λ b → At.D.conditional (suc n) b (At.P.monomial-value (suc n) m)) empty)
       ∙ Selection.Slot.deletion→erasure n j (At.P.monomial-value (suc n) m) (normal j)))

occupied-fixed : (n : ℕ) (x : Full.C n .fst) → MN.Normalized n x
  → (j : Fin.Fin n) → At.S.select n (occupied n j) .fst x ≡ x
occupied-fixed zero x normal ()
occupied-fixed (suc n) x normal j = sym (At.R.+IdL (suc n) (At.S.select (suc n) (occupied (suc n) j) .fst x))
  ∙ cong (λ z → At.R._+_ (suc n) z (At.S.select (suc n) (occupied (suc n) j) .fst x))
      (sym (sym (Selection.Slot.E.is-selection n j x)
        ∙ Selection.Slot.deletion→erasure n j x (normal j)))
  ∙ At.S.cover (suc n) (emptySlot (suc n) j) x

normal-fixed : (n : ℕ) (x : Full.C n .fst) → MN.Normalized n x
  → At.S.select n (normalMonomial n) .fst x ≡ x
normal-fixed n x normal = At.fixed-all n n (occupied n) x (occupied-fixed n x normal)

private
  empty-disjoint : (n : ℕ) (j : Fin.Fin n) (m : At.P.Monomial n)
    → emptySlot n j m and normalMonomial n m ≡ false
  empty-disjoint n j m = cases (normalMonomial n m) refl
    where
    cases : (b : Bool) → normalMonomial n m ≡ b → emptySlot n j m and b ≡ false
    cases false chosen = and-zeroʳ (emptySlot n j m)
    cases true chosen = cong (_and true)
      (not-true→false (emptySlot n j m) (all-sound n (λ i → occupied n i m) chosen j))

fixed-normal : (n : ℕ) (x : Full.C n .fst)
  → At.S.select n (normalMonomial n) .fst x ≡ x → MN.Normalized n x
fixed-normal zero x fixed ()
fixed-normal (suc n) x fixed j = Selection.Slot.erasure→deletion n j x
  (cong (Selection.Slot.E.hom n j .fst) (sym fixed)
   ∙ Selection.Slot.E.is-selection n j (At.S.select (suc n) (normalMonomial (suc n)) .fst x)
   ∙ At.D.select-compose (suc n) (emptySlot (suc n) j) (normalMonomial (suc n)) x
   ∙ At.D.select-cong (suc n) (λ m → emptySlot (suc n) j m and normalMonomial (suc n) m)
       (λ _ → false) (empty-disjoint (suc n) j) x
   ∙ cong (At.P.decode (suc n)) (At.S.S.select-none (suc n) (At.P.encode (suc n) .fst x)))

module Equivalence (n : ℕ) where
  open At n

  toBasis : AbGroupHom (MN.N n) Basis.Group
  toBasis .fst x = x .fst ,
    (cong (Basis.discard .fst) (sym (normal-fixed n (x .fst) (MN.normal n x)))
      ∙ S.complement-annihilates (normalMonomial n) (x .fst))
  toBasis .snd = makeIsGroupHom λ x y → kerGroup≡ Basis.discard refl

  fromBasis : AbGroupHom Basis.Group (MN.N n)
  fromBasis .fst x = x .fst , funExt (fixed-normal n (x .fst) (Basis.fixed x))
  fromBasis .snd = makeIsGroupHom λ x y → kerGroup≡ (MN.Normalized.tests n) refl

  to-from : (x : Basis.Group .fst) → toBasis .fst (fromBasis .fst x) ≡ x
  to-from x = kerGroup≡ Basis.discard refl

  from-to : (x : MN.N n .fst) → fromBasis .fst (toBasis .fst x) ≡ x
  from-to x = kerGroup≡ (MN.Normalized.tests n) refl

  equivalence : AbGroupEquiv (MN.N n) Basis.Group
  equivalence = isoToEquiv (iso (toBasis .fst) (fromBasis .fst) to-from from-to) , toBasis .snd
