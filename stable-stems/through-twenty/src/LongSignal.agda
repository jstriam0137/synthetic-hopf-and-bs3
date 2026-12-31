{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module LongSignal where

-- A dyadic order test that pulls back along arbitrary homomorphisms.
-- An odd multiple of an element can be chosen locally, even when
-- only a mere bound on the exponent of the whole group is given.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc; _·_; ·-comm)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Relation.Nullary using (¬_; Discrete; Dec)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemSeven.TorsionTransfer using (Comm; module Torsion)
open import StemThree.TwoPrimaryReadout using (multiply)
open import ThreeByThree using (send; Period)
open import PrimeTransfer using (Reduced)
import FiniteSelector
import ReducedOddPeriod

odd : ℕ → ℕ
odd n = suc (2 · n)

Tall : (G : Group₀) → fst G → Type₀
Tall G x = (n : ℕ) → ¬ Period 4 G (pos (odd n) ℤ[ G ]· x)

module At (G : Group₀) (c : Comm G) where
  private module A = GroupStr (snd G)
  minus : GroupHom G G
  minus = A.inv , makeIsGroupHom (λ x y → GroupTheory.invDistr G x y ∙ c _ _)

  abstract
    commute : (a b : ℕ) (x : fst G) →
      pos a ℤ[ G ]· (pos b ℤ[ G ]· x) ≡ pos b ℤ[ G ]· (pos a ℤ[ G ]· x)
    commute a b x = homPresℤ· (Torsion.scale G c a) x (pos b)

    eight : (x : fst G) → Period 8 G x → (¬ Period 4 G x) → Tall G x
    eight x p q n t = q (sym (cong (u A.·_) clear ∙ A.·IdR u) ∙ sym (commute 4 (odd n) x) ∙ t)
      where
      u : fst G
      u = pos 4 ℤ[ G ]· x
      clear : Period (2 · n) G u
      clear = multiply G u 2 n ∙ commute 2 n u
        ∙ cong (pos n ℤ[ G ]·_) (sym (multiply G x 2 4) ∙ p) ∙ rUnitℤ· G (pos n)

  module Bounded (small : Reduced 8 G) (d : Discrete (fst G))
      (bound : T.∥ ReducedOddPeriod.On.Finite G 4 small ∥₁) where
    private
      module R = ReducedOddPeriod.On G 4 small
      P : fst G → ℕ → Type₀
      P x n = Period 8 G (pos (odd n) ℤ[ G ]· x)
      test : (x : fst G) (n : ℕ) → Dec (P x n)
      test x n = d _ _
      abstract
        pick : (x : fst G) → Σ ℕ (P x)
        pick x = FiniteSelector.Scan.first (λ n → n) (P x) (λ _ → A.is-set _ _) (test x)
          (T.map (λ { (r , t) → r , commute 8 (odd r) x ∙ t x }) (R.odd bound))

    part : fst G → fst G
    part x = pos (odd (fst (pick x))) ℤ[ G ]· x

    abstract
      period : (x : fst G) → Period 8 G (part x)
      period x = snd (pick x)

      keeps : {H : Group₀} (f : GroupHom G H) (x : fst G) →
        Tall H (fst f x) → ¬ Period 4 H (fst f (part x))
      keeps {H} f x high p = high (fst (pick x))
        (subst (Period 4 H) (homPresℤ· f x (pos (odd (fst (pick x))))) p)

abstract
  pull : {G H : Group₀} (f : GroupHom G H) (x : fst G) → Tall H (fst f x) → Tall G x
  pull {G} {H} f x high n p = high n
    (subst (Period 4 H) (homPresℤ· f x (pos (odd n))) (send {n = 4} f (pos (odd n) ℤ[ G ]· x) p))
