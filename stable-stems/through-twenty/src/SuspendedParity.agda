{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SuspendedParity where

-- Precomposition by η detects the parity of the coefficient on an
-- integral sphere. Any involution factors through this parity.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; 1π')
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import HopfStable.PositiveHopf using (degree-basis; degree-basis-at-one)
import StemSeven.EtaPre as Pre
import StemThree.CyclicPower as Power
import CyclicParity
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
open IsGroupHom
open ST using (∣_∣₂)

module Over (r : ℕ) where
  n = suc r
  module At {X : Pointed₀} (w : S₊∙ (suc n) →∙ X)
    (period : pos 2 ℤ[ π'Gr n X ]· ∣ w ∣₂ ≡ 1π' (suc n))
    (u : S₊∙ (suc n) →∙ S₊∙ n)
    (e : GroupEquiv (ℤGroup/ 2) (π'Gr (suc n) (S₊∙ (suc n))))
    (t : fst (fst e) (1 , tt) ≡ ∣ suspMap n u ∣₂) where
    p = π'∘∙Hom n w
    h = Pre.With.At.by u (S₊∙ (suc n))
    abstract
      even : (x : π' (suc n) (S₊∙ (suc n))) → isInKer h x → isInKer p x
      even = CyclicParity.At.even p h (degree-basis n) e
        ∣ idfun∙ (S₊∙ (suc n)) ∣₂ ∣ suspMap n u ∣₂ ∣ w ∣₂
        (degree-basis-at-one n) t (cong ∣_∣₂ (∘∙-idˡ w))
        (cong ∣_∣₂ (∘∙-idʳ (suspMap n u))) period

module At (r : ℕ) = Over.At r
