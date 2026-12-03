{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.AdamsStageFiniteKernel where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Sigma using (Σ≡Prop)
open import Cubical.Data.FinSet.Base using (isFinSet)
open import Cubical.Data.FinSet.Properties using (EquivPresIsFinSet)
open import Cubical.Data.FinSet.Constructors using (isFinSetFiber)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Morphisms using (Ker)
open import Cubical.Algebra.Group.MorphismProperties using (isInjective→isMono)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; 0ₕ∙)
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.SetTruncation as ST
import HopfInvariantOne.Geometry.CofiberCohomologyConnecting as LES

module At {A X : Pointed₀} (f : A →∙ X) (d : ℕ) where
  module C = LES.Sequence f ℤ/2 d using (module C; module E; module E⁺; connecting;
    quotient-connecting-zero; kernel-quotient-image-connecting; connecting-injective-if-restriction-zero)
  module Zero (kill : (x : coHomRed d ℤ/2 X) → C.E.restriction .fst x ≡ 0ₕ∙ d) where
    private
      δ = C.connecting .fst
      mono = isInjective→isMono C.connecting (C.connecting-injective-if-restriction-zero kill)
      choose : (z : Ker C.E⁺.quotient-pullback) → fiber δ (z .fst)
      choose (y , ker) = PT.rec (λ x x' → Σ≡Prop (λ _ → ST.squash₂ _ _) (mono (x .snd ∙ sym (x' .snd)))) (λ z → z)
        (C.kernel-quotient-image-connecting y ker)
    abstract
      equivalence : coHomRed d ℤ/2 A ≃ Ker C.E⁺.quotient-pullback
      equivalence = isoToEquiv (iso (λ x → δ x , C.quotient-connecting-zero x)
        (λ z → choose z .fst) (λ z → Σ≡Prop (λ _ → ST.squash₂ _ _) (choose z .snd))
        (λ x → mono (choose (δ x , C.quotient-connecting-zero x) .snd)))
      finite : isFinSet (coHomRed (suc d) ℤ/2 C.C.Cofiber) → isFinSet (coHomRed (suc d) ℤ/2 X) → isFinSet (coHomRed d ℤ/2 A)
      finite fl fx = EquivPresIsFinSet (invEquiv equivalence) (isFinSetFiber (_ , fl) (_ , fx) (C.E⁺.quotient-pullback .fst) _)
