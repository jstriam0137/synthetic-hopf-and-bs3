{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Serre.SphereCrossDetection where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Transport
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Data.Nat
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.CommRing using (CommRing→Ring)
open import Cubical.Algebra.CommRing.Instances.IntMod using (ℤ/2CommRing)
open import Cubical.Homotopy.EilenbergMacLane.Base
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHom; 0ₕ; subst-EM-0ₖ)
open import Cubical.Cohomology.EilenbergMacLane.Groups.Sn using (gen-HⁿSⁿ-raw)
import Cubical.Cohomology.EilenbergMacLane.Gysin as Gysin
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as PT
open import HopfInvariantOne.SteenrodSource.CupArithmetic
open PlusBis

module At (p q : ℕ) (Y : Type₀) where
  S = S₊∙ p
  generator = gen-HⁿSⁿ-raw (CommRing→Ring ℤ/2CommRing) p
  X = typ S × Y
  private
    module G = Gysin.⌣Eq ℤ/2CommRing
    change : EM∙ ℤ/2 (p +' q) ≃∙ EM∙ ℤ/2 (p + q)
    change = substEquiv (EM ℤ/2) (+'≡+ p q) , subst-EM-0ₖ (+'≡+ p q)
    e = compEquiv (G.g-comm p q , G.isEquivBiImpl p q .snd (G.g-cute-equiv q p))
      (isoToEquiv (pre∘∙equiv change))
    recover : (a : EM ℤ/2 q) → ((s : typ S) → mul p q (generator .fst s) a ≡ 0ₖ (p + q)) → a ≡ 0ₖ q
    recover a null = isoFunInjective (equivToIso e) _ _ (→∙Homogeneous≡ (isHomogeneousEM (p + q)) (funExt λ s →
      sym (mul-source p q (generator .fst s) a) ∙ null s ∙ sym (mul-zero-right p q (generator .fst s))
        ∙ mul-source p q (generator .fst s) (0ₖ q)))

  cross : coHom q ℤ/2 Y → coHom (p + q) ℤ/2 X
  cross = ST.map λ f z → mul p q (generator .fst (z .fst)) (f (z .snd))

  abstract
    reflects-zero : (x : coHom q ℤ/2 Y) → cross x ≡ 0ₕ (p + q) → x ≡ 0ₕ q
    reflects-zero = ST.elim (λ _ → isProp→isSet (isPropΠ λ _ → ST.squash₂ _ _)) λ f zero →
      PT.rec (ST.squash₂ _ _) (λ p → cong ST.∣_∣₂ (funExt λ r → recover (f r) (λ s → funExt⁻ p (s , r))))
        (Iso.fun ST.PathIdTrunc₀Iso zero)
