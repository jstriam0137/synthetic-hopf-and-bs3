{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module OddScalar where

-- An explicit nonzero scalar relation on any finitely generated
-- image on which doubling is onto.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc; zero; _·_)
open import Cubical.Data.Int.Base using (ℤ; pos; negsuc)
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; rUnitℤ·)
open import Cubical.Algebra.AbGroup.Base
import Cubical.HITs.PropositionalTruncation as T
open import StemThree.TwoPrimaryReadout using (multiply)
open import GeneratedFrames using (Generated)
open import FiniteDivision using (Ab; module For)

length : ℤ → ℕ
length (pos zero) = 0
length (pos (suc k)) = k
length (negsuc k) = suc k

module _ (G : Group₀) (x : fst G) where
  private
    module A = GroupStr (snd G)
    module V = GroupTheory G
    t : ℕ → fst G
    t n = pos n ℤ[ G ]· x
    cancel : (u : fst G) → x A.· u ≡ x → u ≡ A.1g
    cancel u p = V.·CancelL x (p ∙ sym (A.·IdR x))
    double : (u : fst G) → pos 2 ℤ[ G ]· u ≡ u A.· u
    double u = cong (u A.·_) (A.·IdR u)

    positive : (k : ℕ) → pos 2 ℤ[ G ]· t (suc k) ≡ x → t (suc (2 · k)) ≡ A.1g
    positive k p = cancel _ (cong t (sym (cong suc (Cubical.Data.Nat.+-suc k (k Cubical.Data.Nat.+ 0))))
      ∙ multiply G x 2 (suc k) ∙ p)

  abstract
    scalar-period : (a : ℤ) → pos 2 ℤ[ G ]· (a ℤ[ G ]· x) ≡ x →
      t (suc (2 · length a)) ≡ A.1g
    scalar-period (pos zero) p = A.·IdR x ∙ sym p ∙ rUnitℤ· G (pos 2)
    scalar-period (pos (suc k)) = positive k
    scalar-period (negsuc k) p = cong (A._· t (2 · suc k)) (sym p)
      ∙ cong₂ A._·_ (double _ ∙ cong₂ A._·_ (neg k) (neg k) ∙ sym (V.invDistr _ _))
        (multiply G x 2 (suc k) ∙ double _)
      ∙ A.·InvL _
      where
      neg : (n : ℕ) → negsuc n ℤ[ G ]· x ≡ A.inv (t (suc n))
      neg zero = sym (cong A.inv (A.·IdR x))
      neg (suc n) = cong (A.inv x A.·_) (neg n)
        ∙ sym (V.invDistr (t (suc n)) x) ∙ cong A.inv (commute (suc n))
        where
        commute : (m : ℕ) → t m A.· x ≡ x A.· t m
        commute zero = A.·IdL _ ∙ sym (A.·IdR _)
        commute (suc m) = sym (A.·Assoc _ _ _) ∙ cong (x A.·_) (commute m)

module Image (V W : Ab) (g : AbGroupHom W V) where
  module F = For V (pos 2)
  A = AbGroup→Group V

  abstract
    bound : Generated W → F.Covers g →
      T.∥ Σ[ k ∈ ℕ ] ((x : fst W) → pos (suc (2 · k)) ℤ[ A ]· fst g x ≡ GroupStr.1g (snd A)) ∥₁
    bound gen c = T.map (λ { (a , e) → length a , λ x → scalar-period A (fst g x) a (e x) })
      (F.scalar g gen c)
