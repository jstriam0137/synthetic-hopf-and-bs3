{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module FourthPowerLine where

-- When a group has a single cyclic factor of order eight and
-- exponent at most four on the complement, every fourth power is
-- either zero or the fourth power of any element of order eight.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Data.Sum as Sum using (_⊎_; inl; inr; isProp⊎)
open import Cubical.Data.Sigma using (≡-×)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Fin.Base using (fzero; fone)
open import Cubical.Data.Fin.Arithmetic using (+ₘ-comm)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.Data.Empty as Empty
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StemThree.TwoPrimaryReadout using (multiply)
open import ChosenCharts using (C; _⊕_)
open import ThreeByThree using (send; Period)
open import PeriodCharts using (period)
import CyclicInvolutionLine
open IsGroupHom

First = (C 2 ⊕ C 8) ⊕ C 2
Second = C 2 ⊕ C 4 ⊕ C 8
private module Bit = CyclicInvolutionLine.At {C 8} +ₘ-comm 7 4 idGroupEquiv refl

module In (G : Group₀) where
  module A = GroupStr (snd G)
  Pair : fst G → fst G → Type
  Pair z y = Period 4 G y ⊎ (pos 4 ℤ[ G ]· y ≡ z)
  Unique : Type
  Unique = (x y : fst G) → ¬ Period 4 G x → Pair (pos 4 ℤ[ G ]· x) y

  abstract
    prop : isProp Unique
    prop = λ f g i x y h → isProp⊎ (A.is-set _ _) (A.is-set _ _)
      (λ p q → h (sym q ∙ p)) (f x y h) (g x y h) i

    classify : (z : fst G) → ((y : fst G) → Pair z y) → Unique
    classify z d x y h = Sum.rec (λ p → Empty.rec (h p))
      (λ q → Sum.map (λ p → p) (λ t → t ∙ sym q) (d y)) (d x)

    along : {M : Group₀} (e : GroupEquiv M G) (z : fst M) →
      ((x : fst M) → Period 4 M x ⊎ (pos 4 ℤ[ M ]· x ≡ z)) → Unique
    along {M} e z d = classify (fst f z) λ y →
      let u = invEq (fst e) y
          p = cong (pos 4 ℤ[ G ]·_) (sym (secEq (fst e) y)) ∙ sym (homPresℤ· f u (pos 4))
      in Sum.map (λ t → p ∙ cong (fst f) t ∙ pres1 (snd f))
        (λ t → p ∙ cong (fst f) t) (d u)
      where
      f : GroupHom M G
      f = GroupEquiv→GroupHom e

private
  abstract
    eight : (x : fst (C 8)) → In.Pair (C 8) Bit.involution x
    eight x = Sum.map (cong fst) (cong fst) (Bit.cases (pos 4 ℤ[ C 8 ]· x ,
      sym (multiply (C 8) x 2 4) ∙ period 7 1 x))

    first : (x : fst First) → In.Pair First ((fzero , Bit.involution) , fzero) x
    first ((a , b) , c) = Sum.map (λ p → ≡-× (≡-× (period 1 2 a) p) (period 1 2 c))
      (λ p → ≡-× (≡-× (period 1 2 a) p) (period 1 2 c)) (eight b)

    second : (x : fst Second) → In.Pair Second (fzero , fzero , Bit.involution) x
    second (a , b , c) = Sum.map (λ p → ≡-× (period 1 2 a) (≡-× (period 3 1 b) p))
      (λ p → ≡-× (period 1 2 a) (≡-× (period 3 1 b) p)) (eight c)

abstract
  from-first : {G : Group₀} → T.∥ GroupEquiv First G ∥₁ → In.Unique G
  from-first {G} = T.rec (In.prop G) (λ e → In.along G e _ first)

  from-second : {G : Group₀} → T.∥ GroupEquiv Second G ∥₁ → In.Unique G
  from-second {G} = T.rec (In.prop G) (λ e → In.along G e _ second)
