{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ElevenEtaExact where

-- Precomposition by η₁₆ is onto, with a specified section of sets.
-- It has no homomorphic section. Stabilization identifies its kernel
-- with the subgroup of the stable eleventh stem killed by 252.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; secEq; retEq)
open import Cubical.Data.Sum as Sum using (_⊎_; inl; inr; isProp⊎)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.Data.Empty as Empty using (isProp⊥)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'-comm; π'Gr)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.Subgroup using (kerGroup; kerGroup≡)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤ/2-elim)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; rUnitℤ·)
open import StemSeven.TorsionTransfer using (module Torsion)
open import StemThree.TwoPrimaryReadout using (multiply)
open import ThreeByThree using (send)
open import MuClassification using (C₂; Candidate; exists)
open import MuProduct using (Nine; by-η²; μη²; module EtaSquaredPlane; module Right)
open import NineClassification using (stable)
open import EleventhDescent using (A)
open import ElevenStability using (stabilize; Stable)
open import ElevenEtaPlane using (r; joint)
open import ElevenEtaPullback using (chart; relation)
open import ElevenCanonicalTwo using (d)
open import ElevenOrderEight using (nonzero)
open import ElevenLowChoices using (FiveChoice; five-exists)
open import ElevenLiftChoice using (detects)
open import ElevenEtaIdentity using (generator)
import ElevenEtaResidue
import NineSplitting
import TwelfthFifthImage
open IsGroupHom

B = π'Gr 16 (S₊∙ 5)

η : GroupHom A B
η = Right.by-η (S₊∙ 5) 13

axis : GroupEquiv B Nine
axis = compGroupEquiv (invGroupEquiv TwelfthFifthImage.split) NineSplitting.stable

module Half = Torsion Stable (π'-comm 22 {A = S₊∙ 13}) 252

private
  module Y = GroupStr (snd Stable)
  module N = GroupStr (snd Nine)
  module U = GroupStr (snd B)
  h = GroupEquiv→GroupHom axis

  opaque
    half : fst Half.scale d ≡ μη²
    half = T.rec (Y.is-set _ _) (λ { a@(x , p) →
      cong (fst Half.scale) (sym p) ∙ relation x ∙ generator x (detects a) }) five-exists

    binary : (n : fst Nine) → (fst by-η² n ≡ Y.1g) ⊎ (fst by-η² n ≡ μη²)
    binary n = T.rec (isProp⊎ (Y.is-set _ _) (Y.is-set _ _) (λ p q → nonzero (sym q ∙ p)))
      decide exists
      where
      decide : (c : Candidate) → (fst by-η² n ≡ Y.1g) ⊎ (fst by-η² n ≡ μη²)
      decide c = ℤ/2-elim {A = λ i → fst by-η² n ≡ P.read i →
        (fst by-η² n ≡ Y.1g) ⊎ (fst by-η² n ≡ μη²)}
        inl inr (snd (snd (invEq (fst (stable c)) n)))
        (cong (fst by-η²) (sym (secEq (fst (stable c)) n)) ∙ P.action (invEq (fst (stable c)) n))
        where
        module P = EtaSquaredPlane c


  assign : (n : fst Nine) → Σ[ y ∈ fst Stable ] fst Half.scale y ≡ fst by-η² n
  assign n = Sum.rec (λ p → Y.1g , pres1 (snd Half.scale) ∙ sym p)
    (λ q → d , half ∙ sym q) (binary n)

  mono : isMono h
  mono = isInjective→isMono h (λ y p → sym (retEq (fst axis) y)
    ∙ cong (invEq (fst axis)) (p ∙ sym (pres1 (snd h))) ∙ retEq (fst axis) U.1g)

section : (y : fst B) → Σ[ x ∈ fst A ] fst η x ≡ y
section y = invEq (fst chart) t , mono (cong (λ u → snd (fst u)) (secEq (fst chart) t))
  where
  n = fst h y
  t : fst ElevenEtaPullback.Compatible.product
  t = (fst (assign n) , n) , snd (assign n)

onto : isSurjective η
onto y = T.∣ section y ∣₁

opaque
  nonsplit : (f : GroupHom B A) → ¬ ((y : fst B) → fst η (fst f y) ≡ y)
  nonsplit f p = T.rec isProp⊥ refute five-exists
    where
    refute : FiveChoice → Empty.⊥
    refute a@(x , q) = nonzero (sym (generator x (detects a))
      ∙ cong (λ z → fst by-η² (fst h z)) (sym (p y))
      ∙ ElevenEtaResidue.even (fst f y) (multiply A (fst f y) 126 2
        ∙ cong (pos 126 ℤ[ A ]·_) (send {n = 2} f y (Right.twice (S₊∙ 5) 13 x))
        ∙ rUnitℤ· A _))
      where
      y : fst B
      y = fst η x

private
  include : GroupHom (kerGroup η) Half.group
  fst include (x , p) = fst stabilize x , relation x
    ∙ cong (fst by-η²) (cong (fst h) p ∙ pres1 (snd h)) ∙ pres1 (snd by-η²)
  snd include = makeIsGroupHom λ x y → kerGroup≡ Half.scale (pres· (snd stabilize) (fst x) (fst y))

  opaque
    injective : isMono include
    injective {x , p} {y , q} e = kerGroup≡ η (joint x y (cong fst e) (cong (fst h) (p ∙ sym q)))

    covers : isSurjective include
    covers (y , p) = T.∣ (invEq (fst chart) t , mono
      (cong (λ z → snd (fst z)) (secEq (fst chart) t) ∙ sym (pres1 (snd h)))) ,
      kerGroup≡ Half.scale (cong (λ z → fst (fst z)) (secEq (fst chart) t)) ∣₁
      where
      t : fst ElevenEtaPullback.Compatible.product
      t = (y , N.1g) , p ∙ sym (pres1 (snd by-η²))

kernel : GroupEquiv (kerGroup η) Half.group
kernel = BijectionIsoToGroupEquiv (bijIso include (isMono→isInjective include injective) covers)
