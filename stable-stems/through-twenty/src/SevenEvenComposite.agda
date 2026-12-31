{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SevenEvenComposite where

-- Double suspension from S⁷ in stem seven has even coordinate.
-- Composing with an arbitrary class in the ninth stem therefore
-- gives zero after those two suspensions.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Sigma using (≡-×)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as S
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; 1π')
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (GroupEquiv→GroupHom)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤ/2-elim; ℤGroup/_)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import StableStems.Range using (module Stem)
open import MarkedSeventh using (seventh-stem)
open import StemSeven.Parity using (double; χ; vanishes; module On)
open import BS3OctonionicProjection using (projection; spherical)
open import SuspensionComposition using (iterate; module Post)
open import ThreeByThree using (send; Period)
import StemSeven.EtaPre as Pre
import NineClassification as N
import CyclicParityKernel as Kernel
open S using (∣_∣₂)

E² = iterate 22 6 2
B = π'Gr 24 (S₊∙ 9)
private
  F₂ = ℤGroup/ 2
  bit : (x : fst F₂) → Period 2 F₂ x
  bit = ℤ/2-elim {A = Period 2 F₂} refl refl
  abstract
    nine : (x : fst (Stem.G 9 5)) → Period 2 (Stem.G 9 5) x
    nine x = T.rec (S.squash₂ _ _) (λ c →
      let v = invEq (fst c) x in
      cong (pos 2 ℤ[ Stem.G 9 5 ]·_) (sym (secEq (fst c) x))
      ∙ send {n = 2} (GroupEquiv→GroupHom c) v
        (≡-× (bit (fst v)) (≡-× (bit (fst (snd v))) (bit (snd (snd v)))))) (N.classified 5)

  module At (g : S₊∙ 23 →∙ S₊∙ 14) where
    pre = Pre.With.At.by (suspMap 22 g) (S₊∙ 9)
    abstract
      order : (x : fst (Stem.G 7 0)) → Period 2 B (fst pre x)
      order = S.elim (λ _ → S.isSetPathImplicit) λ u →
        send {n = 2} (π'∘∙Hom 24 u) ∣ suspMap 23 (suspMap 22 g) ∣₂ (nine _)

    module K = Kernel.At 239 (seventh-stem 0) χ (On.onto projection spherical) pre order

abstract
  killed : (k : S₊∙ 14 →∙ S₊∙ 7) (g : S₊∙ 23 →∙ S₊∙ 14) →
    fst E² ∣ k ∘∙ g ∣₂ ≡ 1π' 25
  killed k g = Post.natural 22 13 6 k 2 ∣ g ∣₂ ∙ At.K.kill g (fst double ∣ k ∣₂) (vanishes ∣ k ∣₂)
