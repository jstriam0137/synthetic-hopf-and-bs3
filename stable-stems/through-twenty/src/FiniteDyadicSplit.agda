{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module FiniteDyadicSplit where

-- On a group of bounded exponent, a uniform bound on the
-- 2-primary exponent gives halves on the complementary image.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Data.Nat using (ℕ; suc; _^_; _·_; ·-comm)
open import Cubical.Data.Int.Base using (pos)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv; GroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom)
open import Cubical.Algebra.Group.Subgroup using (kerGroup≡)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; rUnitℤ·)
open import StemSeven.TorsionTransfer using (module Torsion; two)
open import ThreeByThree using (Period)
open import PrimeTransfer using (Reduced)
open import DyadicPowers using (module At; natural)
open import DyadicScale using (doubles)
open import BoundedSuspension using (Bounded)
import ReducedOddPeriod
import DyadicSplitting

module For (V : AbGroup ℓ-zero) (r : ℕ) where
  module A = AbGroupStr (snd V)
  module B = DyadicSplitting.For V (suc r)
  open At V
  G = AbGroup→Group V
  module X = Torsion G A.+Comm (2 ^ suc r)
  private
    to : fst X.group → fst B.K
    to (x , p) = x , doubles G (suc r) x ∙ p
    from : fst B.K → fst X.group
    from (x , p) = x , sym (doubles G (suc r) x) ∙ p

  chart : GroupEquiv X.group B.K
  fst chart = isoToEquiv (iso to from (λ _ → kerGroup≡ (mul (suc r)) refl)
    (λ _ → kerGroup≡ X.scale refl))
  snd chart = makeIsGroupHom (λ _ _ → kerGroup≡ (mul (suc r)) refl)

  module Given (bound : Bounded G) (small : Reduced (2 ^ suc r) G) where
    private
      m = 2 ^ r
      eq : 2 ^ suc r ≡ m · 2
      eq = ·-comm 2 m
      module P = ReducedOddPeriod.On G m (subst (λ n → Reduced n G) eq small)

    abstract
      exponent : T.∥ Σ[ t ∈ ℕ ] ((x : fst V) → Period (suc (2 · t)) G (D (suc r) x)) ∥₁
      exponent = T.map (λ { (t , p) → t , λ x → subst (Period (suc (2 · t)) G)
        (sym (doubles G (suc r) x ∙ cong (λ n → pos n ℤ[ G ]· x) eq)) (p x) }) (P.odd bound)

      halves : B.Halves
      halves x = T.map (λ { (t , p) → let f = Torsion.scale G A.+Comm (fst (two t)) in
        fst f x , sym (natural f (suc (suc r)) x) ∙ cong (fst f) (doubles G 1 (D (suc r) x))
          ∙ snd (two t) G (D (suc r) x) (p x) }) exponent

      cancel : B.Cancels
      cancel x im h = T.rec2 (A.is-set _ _) (λ { (y , e) (t , p) →
        sym (snd (two t) G x (subst (Period (suc (2 · t)) G) e (p y)))
          ∙ cong (pos (fst (two t)) ℤ[ G ]·_) (sym (doubles G 1 x) ∙ h)
          ∙ rUnitℤ· G (pos (fst (two t))) }) im exponent

    open B.Split halves cancel public using (splitting; twice)
