{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module OddRemoval where

-- An odd-torsion-free finitely generated group has no nonzero
-- infinitely 2-divisible summand. In a bounded tower one only
-- needs halving on the image of its last dyadic power.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Data.Nat using (ℕ; suc; _·_)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupEquiv; GroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (GroupEquiv→GroupHom)
open import StemThree.FiniteFamilyBound using (Bound; surjection-bound)
open import GeneratedFrames using (Generated)
open import PrimaryVanishing using (Free)
open import DyadicPowers using (dyadic; natural; size)
open import ReadPrimary using (Primary)
import OddComplement
import DyadicSplitting

module For (V : AbGroup ℓ-zero) (r : ℕ) where
  module A = AbGroupStr (snd V)
  open DyadicSplitting.For V r using (G; Halves)
  abstract
    kill : Generated V → Halves → ((j : ℕ) → Free (suc (2 · j)) G)
      → (x : fst V) → dyadic G r x ≡ A.0g
    kill gen halves away x = T.rec (A.is-set _ _) (λ { (j , h) → away j _ (h x) })
      (OddComplement.For.Bound.exponent V r gen halves)

module Along {V X : Group₀} (r : ℕ) (e : GroupEquiv V X)
  (d : (x : fst V) → dyadic V r x ≡ GroupStr.1g (snd V)) where
  private
    f : GroupHom V X
    f = GroupEquiv→GroupHom e
  abstract
    exponent : (x : fst X) → dyadic X r x ≡ GroupStr.1g (snd X)
    exponent x = subst (λ y → dyadic X r y ≡ GroupStr.1g (snd X)) (secEq (fst e) x)
      (sym (natural f r _) ∙ cong (fst f) (d (invEq (fst e) x)) ∙ IsGroupHom.pres1 (snd f))

    primary : (x : fst X) → Primary X x
    primary x = T.∣ r , exponent x ∣₁

    bound : Bound (size r) (Σ[ x ∈ fst X ] Primary X x) → Bound (size r) (fst X)
    bound = surjection-bound fst (λ x → T.∣ (x , primary x) , refl ∣₁)
