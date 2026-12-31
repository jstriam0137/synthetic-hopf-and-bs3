{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TwentyNinthStable where

-- Stabilization π₂₉(S⁹) → π₂₀ˢ is an equivalence.
-- Faithfulness at two follows from the fourth-multiple test.
-- The cubic assertion comes from the successive odd-sphere columns.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; retEq)
open import Cubical.Data.Int.Base using (pos)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemSeven.Cyclic120 using (module Chart)
open import StemThree.TwoPrimaryReadout using (multiply)
open import StemThree.BoundExhaustion using (exhausts)
open import SuspensionComposition using (iterate)
open import SuspensionThrough using (split)
open import ThreeByThree using (send; Period)
open import MultipleLift using (module By)
open import PrimeTransfer using (module Along)
open import TwentyRimTransfer using (A; c)
open import KappaNuSquare using (X)
open import TwentyNinthFourth using (high; exists)
open import TwentySevenIntegral using (twenty-nine-nine)
open import TwentyIntegral using (merely-cyclic)
import TwentySeventhLong as Long
import TwentyOddTernary as T₃
import IndexedSuspensions as I
import StableIterate
open IsGroupHom

private
  module A₉ = GroupStr (snd (A 9))
  module Transfer = Along 3 (c 9) (c 23)
    (compGroupHom T₃.Eleven.E² (T₃.D.E 6))
    (By.compose 3 T₃.Eleven.E² (T₃.D.E 6) T₃.Eleven.square T₃.twenty-three)
    T₃.Nine.reduced using (reflect)

  abstract
    binary : (x : fst (A 9)) → Period 8 (A 9) x → isInKer high x → x ≡ A₉.1g
    binary x p e = T.rec (A₉.is-set _ _) (λ { (v , t) → Long.From.faithful v t 3 x p e }) exists

    ternary : (x : fst (A 9)) → Period 3 (A 9) x → isInKer high x → x ≡ A₉.1g
    ternary x p e = Transfer.reflect x p (StableIterate.At.mono 42 22 1 refl 23 _
      (sym (I.Classes.unpack 65 45 _ _ (split 28 8 14 23 x)) ∙ e))

    period : (x : fst (A 9)) → Period 24 (A 9) x
    period x = T.rec (A₉.is-set _ _) (λ e → Chart.period 23 (A 9) e x) twenty-nine-nine

abstract
  injective : isInjective high
  injective x t = ternary x (binary (pos 3 ℤ[ A 9 ]· x)
    (sym (multiply (A 9) x 8 3) ∙ period x)
    (homPresℤ· high x (pos 3) ∙ cong (pos 3 ℤ[ X ]·_) t ∙ rUnitℤ· X _)) t

  onto : isSurjective high
  onto z = T.rec2 T.squash₁ (λ e d → T.map
    (λ { (i , t) → fst (fst e) i , t })
    (exhausts (Chart.bound 23 X d) (λ i → fst high (fst (fst e) i))
      (λ {i} {j} p → sym (retEq (fst e) i)
        ∙ cong (invEq (fst e)) (isInjective→isMono high injective p) ∙ retEq (fst e) j) z))
    twenty-nine-nine (merely-cyclic 24)

equivalence : GroupEquiv (A 9) X
equivalence = BijectionIsoToGroupEquiv (bijIso high injective onto)
