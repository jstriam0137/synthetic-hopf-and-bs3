{-# OPTIONS --safe --cubical --guardedness #-}
module HopfInvariantOne.Continuation.CartesianNativeCohomology where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (isEquiv)
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Algebra.AbGroup.Base using (AbGroup; AbGroupEquiv)
open import Cubical.Algebra.Group.Morphisms using (isInjective; IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (isInjective→isMono)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRedGr; coHomFun∙; 0ₕ∙)
open import Cubical.Functions.Embedding using (injEmbedding)
open import Cubical.Functions.Surjection using (isEmbedding×isSurjection→isEquiv)
open import Cubical.HITs.Pushout.Base using (cofib)
open import Cubical.HITs.Truncation.Properties using (isContr→isContrTrunc)
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.SetTruncation as ST
import HopfInvariantOne.Geometry.CofiberCohomologyConnecting as LES
import HopfInvariantOne.Continuation.ConnectedReducedRestriction as Contract
import HopfInvariantOne.Continuation.CartesianCofiberIncidence as Cart
import HopfInvariantOne.Continuation.CartesianNativeCofiberAcyclic as Acyclic

module Restriction {ℓ : Level} {X Y : Pointed ℓ} (h : X →∙ Y) (acyclic : isContr (cofib (h .fst)))
  (G : AbGroup ℓ) (d : ℕ) where
  private
    module L = LES.Sequence h G d
    module E = L.E
    module C (n : ℕ) = Contract.At E.C.Cofiber G n (isContr→isContrTrunc _ acyclic)
    trivial : isInjective E.restriction
    trivial x k = PT.rec (ST.squash₂ _ _) (λ { (v , p) → sym p ∙
      cong (E.quotient-pullback .fst) (isContr→isProp (C.contractible d) v (0ₕ∙ d))
      ∙ IsGroupHom.pres1 (E.quotient-pullback .snd) }) (E.kernel-to-image x k)

  iso : isEquiv (coHomFun∙ {G = G} d h)
  iso = isEmbedding×isSurjection→isEquiv (injEmbedding ST.squash₂ (isInjective→isMono E.restriction trivial)
    , λ x → L.kernel-connecting-image-restriction x (isContr→isProp (C.contractible (suc d)) _ _))

  equivalence : AbGroupEquiv (coHomRedGr d G Y) (coHomRedGr d G X)
  equivalence = (E.restriction .fst , iso) , E.restriction .snd

module At {ℓ : Level} {A B C D : Pointed ℓ} (f : A →∙ B) (g : C →∙ D) where
  module N = Cart.Native f g
  module With (G : AbGroup ℓ) (d : ℕ) = Restriction N.comparison (Acyclic.acyclic f g) G d
