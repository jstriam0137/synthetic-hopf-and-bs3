{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module UnstableOctonion where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed using (_→∙_; _≃∙_)
open import Cubical.Foundations.Equiv using (_≃_; invEq; retEq; propBiimpl→Equiv)
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Sn using (S₊∙; sphereConnected)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Relation.Nullary using (¬_; isProp¬)
open import Cubical.Homotopy.Connected using (isConnectedSubtr)
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'Iso; 1π')
open import Cubical.Homotopy.Group.LES using (module π'LES)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import TwoClassGroup using (module Covered)
open import HopfStable.Connectivity using (connected-pi'-contractible)
import StableStems.Sixth as Six
open import UnstableHopf using (module Boundary)

G = π'Gr 12 (S₊∙ 7)
module Given (p : S₊∙ 15 →∙ S₊∙ 8) (chart : π'LES.fib p ≃∙ S₊∙ 7) where
  private
    module B = Boundary p 12
    c = connected-pi'-contractible {A = S₊∙ 15} 13 (sphereConnected 15)
    d = connected-pi'-contractible {A = S₊∙ 15} 12 (isConnectedSubtr 15 1 (sphereConnected 15))

  -- In this degree the connecting homomorphism in the octonionic
  -- sequence is invertible. No calculation of ν² is used here.
  comparison : GroupEquiv (π'Gr 13 (S₊∙ 8)) (π'Gr 12 (S₊∙ 7))
  comparison = compGroupEquiv (B.boundary c d) (π'Iso 12 chart)

  mark : π' 13 (S₊∙ 7)
  mark = fst (fst comparison) ST.∣ Six.ν² ∣₂

  private
    f = fst (fst comparison)
    zero-law = IsGroupHom.pres1 (snd comparison)
    module Bottom = Covered (π'Gr 13 (S₊∙ 8)) ST.∣ Six.ν² ∣₂ Six.two-classes

  abstract
    mark-β : mark ≡ fst (fst (π'Iso 12 chart)) (fst (π'LES.B→fib p 12) ST.∣ Six.ν² ∣₂)
    mark-β = cong (λ g → fst (fst (π'Iso 12 chart)) (g ST.∣ Six.ν² ∣₂)) (B.boundary-β c d)

    two-classes : (x : fst G) → T.∥ (x ≡ 1π' 13) ⊎ (x ≡ mark) ∥₁
    two-classes = Bottom.image comparison mark refl

    exponent-two : (x : fst G) → pos 2 ℤ[ G ]· x ≡ 1π' 13
    exponent-two = Covered.exponent-two G mark two-classes

    detects-zero : (ST.∣ Six.ν² ∣₂ ≡ (1π' 14 {A = S₊∙ 8})) ≃ isContr (fst G)
    detects-zero = propBiimpl→Equiv (ST.squash₂ _ _) isPropIsContr
      (λ r → 1π' 13 , λ x → T.rec (ST.squash₂ _ _)
        (λ { (inl t) → sym t ; (inr t) → sym (t ∙ cong f r ∙ zero-law) }) (two-classes x))
      (λ h → sym (retEq (fst comparison) _)
        ∙ cong (invEq (fst comparison)) (isContr→isProp h mark _ ∙ sym zero-law)
        ∙ retEq (fst comparison) _)

    detector : Six.Nonzero ≃ (¬ isContr (fst G))
    detector = propBiimpl→Equiv (isProp¬ _) (isProp¬ _)
      (λ nz h → nz (invEq detects-zero h)) (λ nh z → nh (fst detects-zero z))

    thirteen-seven : Six.Nonzero → GroupEquiv (ℤGroup/ 2) (π'Gr 12 (S₊∙ 7))
    thirteen-seven nz = compGroupEquiv (Six.sixth-stem nz) comparison

    at-one : (nz : Six.Nonzero) → fst (fst (thirteen-seven nz)) (1 , tt) ≡ mark
    at-one nz = cong f (Six.sixth-stem-at-one nz)
