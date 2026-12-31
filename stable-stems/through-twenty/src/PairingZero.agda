{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module PairingZero where

-- Converse to ReadPairing.At.vanishes. Testing the composite on
-- maps suffices for arbitrary sphere-spectrum classes.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.HLevels using (isPropΠ2)
open import Cubical.Data.Nat.Base using (ℕ; suc; _+_)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.Base using (π'Gr; 1π')
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupEquiv)
open import SpectrumPairings using (module Pair)
open ST using (∣_∣₂)

module At (m n : ℕ) (B : Pointed₀) {F G H : Group₀}
  (left : GroupEquiv F (π'Gr (suc m) B))
  (right : GroupEquiv G (π'Gr n (S₊∙ (suc m))))
  (out : GroupEquiv (π'Gr (suc n) B) H) where
  open Pair m n B left right out public using (product; by-left; by-right; agrees; evaluate)
  private module U = GroupStr (snd H)

  abstract
    zero : ((f : S₊∙ (2 + m) →∙ B) (g : S₊∙ (suc n) →∙ S₊∙ (suc m)) →
      ∣ f ∘∙ suspMap n g ∣₂ ≡ 1π' (suc (suc n))) →
      (x : fst F) (y : fst G) → product x y ≡ U.1g
    zero test x y = check (fst (fst left) x) (fst (fst right) y) refl refl
      where
      check : (u : fst (π'Gr (suc m) B)) (v : fst (π'Gr n (S₊∙ (suc m)))) →
        fst (fst left) x ≡ u → fst (fst right) y ≡ v → product x y ≡ U.1g
      check = ST.elim2 (λ _ _ → isProp→isSet (isPropΠ2 λ _ _ → U.is-set _ _))
        (λ f g p q → evaluate x y f g p q ∙ cong (fst (fst out)) (test f g) ∙ IsGroupHom.pres1 (snd out))
