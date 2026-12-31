{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ThirdCubicRegular where

-- Since π₁₇(S⁵) has exponent two and π₁₈(S⁵) has exponent six,
-- multiplication by three on π₁₇ of the cubic James fibre is bijective.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; 1π')
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemThree.TwoPrimaryReadout using (multiply)
open import RelativeMultiple using (Divisible; Killed)
open import ThreeByThree using (send; Period; Reflects)
open import ThirdCubicInvariant using (James)
open import ThirdCubicBridge using (Bridge; Extended)
open import ThirdCubicValue using (Element)
import TorsionLifts as L
open IsGroupHom

Five = π'Gr 16 (S₊∙ 5)
Upper = π'Gr 17 (S₊∙ 5)

module On (m : Element) (five : Killed 2 Five) (upper : Killed 6 Upper)
  (h : James) (e : Extended h) where
  open Extended e
  open Bridge basic using (q; k; X; to-sphere; to-fibre)
  private
    module A = GroupStr (snd Five)
    Q = π'∘∙Hom 15 q
    K = π'∘∙Hom 15 k
    Q⁺ = π'∘∙Hom 16 q
    K⁺ = π'∘∙Hom 16 k

    abstract
      six : Killed 6 Five
      six x = multiply Five x 3 2 ∙ cong (pos 3 ℤ[ Five ]·_) (five x) ∙ rUnitℤ· Five _

      identity : (x : fst Five) → pos 3 ℤ[ Five ]· x ≡ x
      identity x = cong (x A.·_) (five x) ∙ A.·IdR _

      divide-X : Divisible 3 (π'Gr 16 X)
      divide-X x = T.map (λ { (v , t , _) → v , t }) (to-sphere 13 x _ (identity (fst Q⁺ x)))

      cancel-X : (x : fst (π'Gr 16 X)) → Period 3 (π'Gr 16 X) x → x ≡ 1π' 17
      cancel-X x a = reflect-q 13 upper x a (sym (identity _) ∙ send {n = 3} Q⁺ x a)

      reflect-K : Reflects 3 K
      reflect-K x a b = reflect-q 12 six x a (T.rec (S.squash₂ _ _) (λ { (v , t) →
        cong (fst Q) (sym t) ∙ homPresℤ· Q v (pos 9)
          ∙ Element.reduce m _ (send {n = 27} Q v
            (multiply (π'Gr 15 X) v 3 9 ∙ cong (pos 3 ℤ[ π'Gr 15 X ]·_) t ∙ a)) })
          (L.kernel K 9 (L.nine K (to-fibre 12 0 refl)) x b))

  D = π'Gr 16 F.fib
  abstract
    divide : Divisible 3 D
    divide = raises divide-X reflect-K

    cancel : (x : fst D) → Period 3 D x → x ≡ 1π' 17
    cancel x t = T.rec (S.squash₂ _ _) (λ { (y , p , q) → sym q
      ∙ cong (fst K⁺) (cancel-X y p) ∙ pres1 (snd K⁺) })
      (L.lift K⁺ 3 to-fibre₁₇ x t)
