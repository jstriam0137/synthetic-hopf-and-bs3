{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module SixthRimPrimitive where

-- The height-nine class on S⁶ drops in order under suspension.
-- Its triple is seen by the degree-16 projection of the relative
-- fibre. Cyclicity makes every class killed by this projection
-- divisible by three.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; retEq)
open import Cubical.Data.Nat using (snotz)
open import Cubical.Data.Fin.Base using (fzero)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Unit using (tt)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'-comm; 1π')
open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties using (GroupEquiv→GroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StemSeven.TorsionTransfer using (inverse)
open import StemThree.CyclicPower using (module Generated)
open import StemThree.TwoPrimaryReadout using (multiply)
open import ThreeByThree using (send; Period)
open import PrimaryHeight using (cancel)
open import ChosenCharts using (C; _⊕_)
open import RelativeMultiple using (Killed)
open import SixthRimBase using (module M)
open import SixthRimSection using (H; p; F; module Given)
import CyclicProjectionKernel
import CyclicTests
open IsGroupHom

G = π'Gr 15 (S₊∙ 6)
B = π'Gr 16 (S₊∙ 7)
i = M.Q.A→B 15
E = suspMapπ'Hom {A = S₊∙ 6} 15
module R = M.InDegree 15
A = (C 8 ⊕ C 2) ⊕ C 9

module At (low : isContr (π' 15 (S₊∙ 11))) (high : isContr (π' 16 (S₊∙ 11)))
  (e : GroupEquiv A G) (small : Killed 24 B) where
  private
    r = GroupEquiv→GroupHom e
    t : fst A
    t = (fzero , fzero) , (3 , tt)
    u = fst r t
    g = R.equiv (0 , refl)
    module V = GroupStr (snd G)
    module Test = CyclicTests.Test 2 (1 , tt) (1 , tt)

    abstract
      nonzero : ¬ (u ≡ 1π' 16)
      nonzero h = snotz (cong (λ j → fst (snd j))
        (sym (retEq (fst e) t) ∙ cong (invEq (fst e)) (h ∙ sym (pres1 (snd r)))
          ∙ retEq (fst e) (GroupStr.1g (snd A))))

      order : Period 3 G u
      order = send {n = 3} r t refl

      on-sphere : isInKer E u
      on-sphere = cancel {B} 3 8 (inverse 3 8 2 5 refl) _ (send {n = 3} E _ order)
        (cong (pos 8 ℤ[ B ]·_) (cong (fst E) (cong (fst r) refl
          ∙ homPresℤ· r x (pos 3)) ∙ homPresℤ· E (fst r x) (pos 3))
          ∙ sym (multiply B (fst E (fst r x)) 8 3) ∙ small _)
        where
        x : fst A
        x = (fzero , fzero) , (1 , tt)

      hit : isInIm p u
      hit = M.Q.Ker-A→B⊂Im-fib→A 15 u
        (sym (retEq (fst g) (fst i u))
          ∙ cong (invEq (fst g)) (R.realize-bottom u ∙ on-sphere ∙ sym (pres1 (snd g)))
          ∙ retEq (fst g) (1π' 16))

      live : ¬ isInKer (Generated.hom G u 2 order) (1 , tt)
      live t = nonzero (sym (V.·IdR u) ∙ t)

  abstract
    divide : (x : fst H) → isInKer p x → T.∥ Σ[ y ∈ fst H ] pos 3 ℤ[ H ]· y ≡ x ∥₁
    divide = CyclicProjectionKernel.Along.divide (π'-comm 14 {A = F})
      p 1 u order (λ x q → Test.For.mono tt (Generated.hom G u 2 order) live live
        (q ∙ sym (pres1 (snd (Generated.hom G u 2 order)))))
      hit (Given.cyclic low high)
