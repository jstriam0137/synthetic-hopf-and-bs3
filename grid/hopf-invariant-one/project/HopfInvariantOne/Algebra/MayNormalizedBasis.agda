{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.MayNormalizedBasis where

-- An explicit genuine monomial-basis model of each positive-weight
-- normalized associated graded group: retain precisely the monomials
-- of that weight with no empty tensor slot. Coefficient homomorphisms
-- and the differential are those of the actual polynomial algebra.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.Data.Bool.Base using (Bool; true; false; _and_)
open import Cubical.Data.Bool.Properties using (false≢true)
open import Cubical.Data.Empty using (⊥)
import Cubical.Data.Empty as Empty
open import Cubical.Algebra.CommRing
open import Cubical.Algebra.CommRing.Instances.Bool using (BoolCR)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.Subgroup using (kerGroup≡)
import HopfInvariantOne.Algebra.MilnorFullCofaces as Full
import HopfInvariantOne.Algebra.MilnorNormalized as MN
import HopfInvariantOne.Algebra.MilnorNormalizationBasis as Normal
import HopfInvariantOne.Algebra.MayNormalizedGraded as Graded
import HopfInvariantOne.Algebra.MayNormalizedWeightSlices as Slices

private
  and-left : (a b : Bool) → a and b ≡ true → a ≡ true
  and-left false b chosen = Empty.rec (false≢true chosen)
  and-left true b chosen = refl
  and-right : (a b : Bool) → a and b ≡ true → b ≡ true
  and-right false b chosen = Empty.rec (false≢true chosen)
  and-right true b chosen = chosen
  absorb-left : (a b : Bool) → a and (a and b) ≡ a and b
  absorb-left false b = refl
  absorb-left true b = refl
  absorb-right : (a b : Bool) → b and (a and b) ≡ a and b
  absorb-right false false = refl
  absorb-right false true = refl
  absorb-right true false = refl
  absorb-right true true = refl

module Positive (p n : ℕ) where
  module Q = Slices.Positive p n
  module N = Normal.At n
  module D = N.D
  module S = N.S
  module P = N.P
  module R = N.R
  module Coefficient = N.Coefficient

  selected : P.Monomial → Bool
  selected m = Normal.normalMonomial n m and Q.exact m

  module Basis = S.Subset selected

  selected-normal : (m : P.Monomial) → selected m ≡ true
    → MN.Normalized n (P.monomial-value m)
  selected-normal m chosen = Normal.monomial-normal n m
    (and-left (Normal.normalMonomial n m) (Q.exact m) chosen)

  selected-weight : (m : P.Monomial) → selected m ≡ true → Q.F.W.weight m ≡ suc p
  selected-weight m chosen = Q.exact-sound m
    (and-right (Normal.normalMonomial n m) (Q.exact m) chosen)

  selected-complete : (m : P.Monomial) → MN.Normalized n (P.monomial-value m)
    → Q.F.W.weight m ≡ suc p → selected m ≡ true
  selected-complete m normal weight = cong₂ _and_ (Normal.normal-monomial n m normal)
    (Q.exact-complete m weight)

  private
    basis-normal-fixed : (x : Basis.Group .fst)
      → S.select (Normal.normalMonomial n) .fst (x .fst) ≡ x .fst
    basis-normal-fixed x = cong (S.select (Normal.normalMonomial n) .fst) (sym (Basis.fixed x))
      ∙ D.select-compose (Normal.normalMonomial n) selected (x .fst)
      ∙ D.select-cong (λ m → Normal.normalMonomial n m and selected m) selected
          (λ m → absorb-left (Normal.normalMonomial n m) (Q.exact m)) (x .fst)
      ∙ Basis.fixed x

    basis-weight-fixed : (x : Basis.Group .fst)
      → S.select Q.exact .fst (x .fst) ≡ x .fst
    basis-weight-fixed x = cong (S.select Q.exact .fst) (sym (Basis.fixed x))
      ∙ D.select-compose Q.exact selected (x .fst)
      ∙ D.select-cong (λ m → Q.exact m and selected m) selected
          (λ m → absorb-right (Normal.normalMonomial n m) (Q.exact m)) (x .fst)
      ∙ Basis.fixed x

    slice-selected-fixed : (x : Q.Slice .fst)
      → S.select selected .fst (x .fst .fst) ≡ x .fst .fst
    slice-selected-fixed x = sym (D.select-compose (Normal.normalMonomial n) Q.exact (x .fst .fst))
      ∙ cong (S.select (Normal.normalMonomial n) .fst) (cong fst (Q.Exact.fixed x))
      ∙ Normal.normal-fixed n (x .fst .fst) (MN.normal n (x .fst))

  sliceToBasis : AbGroupHom Q.Slice Basis.Group
  sliceToBasis .fst x = x .fst .fst ,
    (cong (Basis.discard .fst) (sym (slice-selected-fixed x))
      ∙ S.complement-annihilates selected (x .fst .fst))
  sliceToBasis .snd = makeIsGroupHom λ x y → kerGroup≡ Basis.discard refl

  basisToSlice : AbGroupHom Basis.Group Q.Slice
  basisToSlice .fst x =
    (x .fst , funExt (Normal.fixed-normal n (x .fst) (basis-normal-fixed x))) ,
    (cong (S.Subset.discard Q.exact .fst) (sym (basis-weight-fixed x))
      ∙ S.complement-annihilates Q.exact (x .fst))
  basisToSlice .snd = makeIsGroupHom λ x y → kerGroup≡ Q.Exact.discard
    (kerGroup≡ (MN.Normalized.tests n) refl)

  slice-to-from : (x : Basis.Group .fst) → sliceToBasis .fst (basisToSlice .fst x) ≡ x
  slice-to-from x = kerGroup≡ Basis.discard refl

  slice-from-to : (x : Q.Slice .fst) → basisToSlice .fst (sliceToBasis .fst x) ≡ x
  slice-from-to x = kerGroup≡ Q.Exact.discard (kerGroup≡ (MN.Normalized.tests n) refl)

  toBasis : AbGroupHom (Graded.Gr (suc p) n) Basis.Group
  toBasis = compGroupHom Q.toSlice sliceToBasis

  fromBasis : AbGroupHom Basis.Group (Graded.Gr (suc p) n)
  fromBasis = compGroupHom basisToSlice Q.fromSlice

  to-from : (x : Basis.Group .fst) → toBasis .fst (fromBasis .fst x) ≡ x
  to-from x = cong (sliceToBasis .fst) (Q.to-from (basisToSlice .fst x)) ∙ slice-to-from x

  from-to : (x : Graded.Gr (suc p) n .fst) → fromBasis .fst (toBasis .fst x) ≡ x
  from-to x = cong (Q.fromSlice .fst) (slice-from-to (Q.toSlice .fst x)) ∙ Q.from-to x

  equivalence : AbGroupEquiv (Graded.Gr (suc p) n) Basis.Group
  equivalence = isoToEquiv (iso (toBasis .fst) (fromBasis .fst) to-from from-to) , toBasis .snd

  coefficient : P.Monomial → AbGroupHom (Graded.Gr (suc p) n) (CommRing→AbGroup BoolCR)
  coefficient m = compGroupHom (compGroupHom toBasis Basis.inclusion) (Coefficient.coefficient-hom m)

  coefficient-self : (m : P.Monomial) (normal : MN.Normalized n (P.monomial-value m))
    (weight : Q.F.W.weight m ≡ suc p)
    → coefficient m .fst (Q.monomialClass m normal weight) ≡ true
  coefficient-self m normal weight = cong (Coefficient.coefficient m) (Q.on-monomial m normal weight)
    ∙ Coefficient.coefficient-self m

  coefficient-other : (m l : P.Monomial) → (m ≡ l → ⊥)
    → (normal : MN.Normalized n (P.monomial-value l)) (weight : Q.F.W.weight l ≡ suc p)
    → coefficient m .fst (Q.monomialClass l normal weight) ≡ false
  coefficient-other m l different normal weight = cong (Coefficient.coefficient m) (Q.on-monomial l normal weight)
    ∙ Coefficient.coefficient-other m l different

module Differential (p : ℕ) where
  module B (n : ℕ) = Positive p n

  d : (n : ℕ) → AbGroupHom (B.Basis.Group n) (B.Basis.Group (suc n))
  d n = compGroupHom (compGroupHom (B.fromBasis n) (Graded.d (suc p) n)) (B.toBasis (suc n))

  d-squared : (n : ℕ) (x : B.Basis.Group n .fst)
    → d (suc n) .fst (d n .fst x) ≡ AbGroupStr.0g (B.Basis.Group (suc (suc n)) .snd)
  d-squared n x = cong (λ y → B.toBasis (suc (suc n)) .fst (Graded.d (suc p) (suc n) .fst y))
      (B.from-to (suc n) (Graded.d (suc p) n .fst (B.fromBasis n .fst x)))
    ∙ cong (B.toBasis (suc (suc n)) .fst) (Graded.d-squared (suc p) n (B.fromBasis n .fst x))
    ∙ IsGroupHom.pres1 (B.toBasis (suc (suc n)) .snd)

  d-underlying : (n : ℕ) (x : B.Basis.Group n .fst)
    → d n .fst x .fst
      ≡ B.S.select (suc n) (B.Q.exact (suc n)) .fst (Full.d n .fst (x .fst))
  d-underlying n x = refl
