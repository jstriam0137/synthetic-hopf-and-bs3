{-# OPTIONS --safe --cubical --guardedness #-}
module HopfInvariantOne.Continuation.AcyclicCellChart where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Properties using (post∘∙equiv)
open import Cubical.Foundations.Equiv using (isEquiv; secEq)
open import Cubical.Foundations.Isomorphism using (isoToEquiv; invIso)
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Algebra.AbGroup.Base using (AbGroup; AbGroupEquiv)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupEquiv; invGroupEquiv)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRedGr; coHomRed; coHomFun∙; coHomHom∙)
import Cubical.HITs.SetTruncation as ST
import HopfInvariantOne.Geometry.CofiberCohomologyExact as Exact

pull : {ℓ : Level} {X Y : Pointed ℓ} (G : AbGroup ℓ) (d : ℕ) (e : X ≃∙ Y) →
  AbGroupEquiv (coHomRedGr d G Y) (coHomRedGr d G X)
pull G d e = isoToEquiv (ST.setTruncIso (invIso (post∘∙equiv e))) , coHomHom∙ d (≃∙map e) .snd

module Across {ℓ : Level} {U Y X T : Pointed ℓ} (i : U →∙ Y) (k : Y →∙ X)
  (e : X ≃∙ T) (j : Y ≃∙ T) (commutes : ≃∙map j ≡ ≃∙map e ∘∙ k) where
  private
    v = compEquiv∙ j (invEquiv∙ e)
    computation : ≃∙map v ≡ k
    computation = cong (≃∙map (invEquiv∙ e) ∘∙_) commutes ∙ sym (∘∙-assoc (≃∙map (invEquiv∙ e)) (≃∙map e) k)
      ∙ cong (_∘∙ k) (≃∙→ret/sec∙ e .fst) ∙ ∘∙-idʳ k
  abstract
    iso : isEquiv (k .fst)
    iso = subst isEquiv (cong fst computation) (v .fst .snd)

  module With (G : AbGroup ℓ) (d : ℕ) (excise : isEquiv (coHomFun∙ {G = G} d i)) where
    private
      module P = Exact.Functor G d
      forward = coHomHom∙ {G = G} d (k ∘∙ i)
      first = pull G d ((k .fst , iso) , k .snd)
      second : AbGroupEquiv (coHomRedGr d G Y) (coHomRedGr d G U)
      second = (coHomFun∙ d i , excise) , coHomHom∙ d i .snd
      both = compGroupEquiv first second
    abstract
      reads-equiv : isEquiv (forward .fst)
      reads-equiv = subst isEquiv (funExt (P.compose i k)) (both .fst .snd)
    read : AbGroupEquiv (coHomRedGr d G X) (coHomRedGr d G U)
    read = (forward .fst , reads-equiv) , forward .snd
    module Coordinates (c : U ≃∙ T) where
      chart = compGroupEquiv (pull G d c) (invGroupEquiv read)
      reads : (z : coHomRed d G T) → forward .fst (chart .fst .fst z) ≡ coHomFun∙ d (≃∙map c) z
      reads z = secEq (read .fst) (coHomFun∙ d (≃∙map c) z)
