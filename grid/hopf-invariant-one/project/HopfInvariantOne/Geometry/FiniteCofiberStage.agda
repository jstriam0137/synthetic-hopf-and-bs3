{-# OPTIONS --safe --cubical --guardedness #-}
module HopfInvariantOne.Geometry.FiniteCofiberStage where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Sigma using (Σ-cong-equiv-snd)
open import Cubical.Data.FinSet.Base
open import Cubical.Data.FinSet.Properties
open import Cubical.Data.FinSet.Constructors using (isFinSetFiber)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms using (isInIm; isInKer; Im; Ker)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomRedGr)
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.SetTruncation as ST
import HopfInvariantOne.Algebra.FiniteExactImage as I
import HopfInvariantOne.Algebra.FiniteKernelExtension as Ext
import HopfInvariantOne.Geometry.CofiberCohomologyConnecting as LES

module At {A B : Pointed₀} (f : A →∙ B) (G : AbGroup ℓ-zero) (n : ℕ) where
  d = suc n
  module L = LES.Sequence f G n
  module U = LES.Sequence f G d
  p = L.connecting
  q = U.E.quotient-pullback
  r = U.E.restriction
  v = U.connecting

  finite-stage : isFinSet (coHomRed n G A) → isFinSet (coHomRed d G U.C.Cofiber)
    → isFinSet (coHomRed d G A) → isFinSet (coHomRed (suc d) G U.C.Cofiber)
    → isFinSet (coHomRed d G B)
  finite-stage fn fl fa fu = Ext.At.finite {X = coHomRedGr d G B} {C = coHomRedGr d G A} r kernel image
    where
    presentation = I.Exact.finite-image {A = coHomRedGr n G A} {B = coHomRedGr d G U.C.Cofiber} {X = coHomRedGr d G B} p q fn fl L.kernel-quotient-image-connecting L.image-connecting-kernel-quotient
    im-ker : Im q ≃ Ker r
    im-ker = Σ-cong-equiv-snd λ x → propBiimpl→Equiv PT.squash₁ (ST.squash₂ _ _)
      (U.E.image-to-kernel x) (U.E.kernel-to-image x)
    kernel = EquivPresIsFinSet im-ker presentation
    ker-im : Ker v ≃ Im r
    ker-im = Σ-cong-equiv-snd λ x → propBiimpl→Equiv (ST.squash₂ _ _) PT.squash₁
      (U.kernel-connecting-image-restriction x) (U.image-restriction-kernel-connecting x)
    image = EquivPresIsFinSet ker-im (isFinSetFiber (_ , fa) (_ , fu) (v .fst) _)
