{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module HopfFaithful where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base
open import Cubical.Algebra.Group.Morphisms

-- Postcomposition by the complex Hopf fibration reflects nullity
-- for all source spheres of dimension at least two.
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism using (Iso; isoToEquiv; invIso)
open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn; sphereElim)
open import Cubical.HITs.S1 using (isGroupoidS¹)
open import Cubical.Homotopy.HopfInvariant.HopfMap using (HopfMap; S¹Hopf; hopfMap≡HopfMap')
open import Cubical.Homotopy.Group.Pi3S2 using (IsoTotalSpaceJoin')

module At (n : ℕ) where
  private
    d = suc (suc n)
    chart = isoToEquiv (invIso IsoTotalSpaceJoin')
    abstract
      mono : (g : S₊∙ d →∙ S₊∙ 3) → ST.∣ HopfMap ∘∙ g ∣₂ ≡ 1π' d → ST.∣ g ∣₂ ≡ 1π' d
      mono g p = T.rec (ST.squash₂ _ _) (λ q →
        let h : (x : S₊ d) → fst (fst chart (fst g x)) ≡ ptSn 2
            h x = cong (λ k → fst k x) q
            a : S₊ d → S¹Hopf (ptSn 2)
            a x = subst S¹Hopf (h x) (snd (fst chart (fst g x)))
            r : (x : S₊ d) → a x ≡ a (ptSn d)
            r = sphereElim (suc n) (λ x → isOfHLevelPlus' {n = n} 2 (isGroupoidS¹ _ _)) refl
            v : (x : S₊ d) → fst g x ≡ invEq chart (ptSn 2 , a (ptSn d))
            v x = sym (retEq chart _) ∙ cong (invEq chart)
              ((λ i → h x i , subst-filler S¹Hopf (h x) (snd (fst chart (fst g x))) i)
                ∙ cong (ptSn 2 ,_) (r x))
        in cong ST.∣_∣₂ (constantPointed≡ g (funExt λ x → v x ∙ sym (v (ptSn d)) ∙ snd g)))
        (Iso.fun (ST.PathIdTrunc₀Iso {a = (Cubical.Homotopy.HopfInvariant.HopfMap.HopfMap' , refl) ∘∙ g}
          {b = const∙ _ _}) (cong ST.∣_∣₂ (cong (_∘∙ g) (sym hopfMap≡HopfMap')) ∙ p))

  abstract
    injective : isInjective (π'∘∙Hom (suc n) HopfMap)
    injective = ST.elim (λ _ → isProp→isSet (isPropΠ λ _ → ST.squash₂ _ _)) mono
