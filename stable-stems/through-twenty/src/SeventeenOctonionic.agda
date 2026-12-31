{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SeventeenOctonionic where

-- The projection summand in π₂₅(S⁸) can be divided after one
-- suspension, whether or not its own 3-torsion vanishes.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import MultipleLift using (Divides)

private module ProjectedDivision where
  -- Divide the suspended projection summand in a Hopf splitting.
  -- Only the low sphere carrying the projection needs a lifting square.
  open import Cubical.Data.Nat using (ℕ; suc; _+_; _·_)
  open import Cubical.HITs.Sn.Base using (S₊∙)
  import Cubical.HITs.SetTruncation as S
  open import Cubical.Homotopy.Group.Base using (π'Gr; π'-comm; π'∘∙Hom)
  open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom; suspMap)
  open import Cubical.Algebra.Group.Morphisms using (isSurjective)
  open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
  open import RelativeMultiple using (Divisible; Killed)
  open import StemThree.TwoPrimaryReadout using (multiply)
  open import HopfLiftDesuspension using (suspend-composite-at)
  import StemSeven.EtaPre as Pre
  import ScalarDivision
  import TorsionLifts
  open S using (∣_∣₂)

  module At (n d r p : ℕ) (u : S₊∙ (2 + d) →∙ S₊∙ (2 + n)) where
    A = π'Gr d (S₊∙ (suc n))
    B = π'Gr (2 + d) (S₊∙ (3 + n))
    X = π'Gr r (S₊∙ (suc n))
    Y = π'Gr (2 + r) (S₊∙ (3 + n))
    Z = π'Gr (suc r) (S₊∙ (2 + d))
    E² = λ (j : ℕ) → compGroupHom (suspMapπ'Hom {A = S₊∙ (suc n)} j)
      (suspMapπ'Hom {A = S₊∙ (2 + n)} (suc j))
    i = suspMapπ'Hom {A = S₊∙ (suc d)} r
    read = compGroupHom (π'∘∙Hom (suc r) u) (suspMapπ'Hom {A = S₊∙ (2 + n)} (suc r))
    module D = ScalarDivision.At Y (π'-comm (suc r) {A = S₊∙ (3 + n)}) p

    module Given (k a b : ℕ) (e : a · k ≡ suc (p · b)) (low : Killed (p · k) B)
      (lift-low : Divides p (E² d)) (divide : Divisible p X) where
      private
        σ = ∣ suspMap (suc d) u ∣₂
        module On (w : S₊∙ (suc r) →∙ S₊∙ (suc d)) where
          l = Pre.With.At.by (suspMap r w) (S₊∙ (3 + n))
          post : fst A → fst X
          post = S.map (_∘∙ w)
          y = fst read ∣ suspMap r w ∣₂

          abstract
            square : (z : fst A) → fst (E² r) (post z) ≡ fst l (fst (E² d) z)
            square = S.elim {B = λ z → fst (E² r) (post z) ≡ fst l (fst (E² d) z)} (λ _ → S.isSetPathImplicit) λ f → cong ∣_∣₂
              (cong (suspMap (suc r)) (suspend-composite-at d r f w)
              ∙ suspend-composite-at (suc d) (suc r) (suspMap d f) (suspMap r w))

            good : D.Has y
            good = D.drop k a b e y (T.rec T.squash₁ (λ { (z , t , h) →
              subst D.Has (square z ∙ cong (fst l) h ∙ homPresℤ· l σ (pos k)
                ∙ cong (D.times k) (sym (cong ∣_∣₂
                  (suspend-composite-at (suc d) (suc r) u (suspMap r w)))))
                (D.along (E² r) divide (post z)) })
              (TorsionLifts.lift (E² d) p lift-low (pos k ℤ[ B ]· σ)
                (sym (multiply B σ p k) ∙ low σ)))

      abstract
        projected : isSurjective i → (x : fst Z) → D.Has (fst read x)
        projected cover x = T.rec T.squash₁ (λ { (z , h) → subst (λ q → D.Has (fst read q)) h
          (S.elim {B = λ z → D.Has (fst read (fst i z))} (λ _ → isProp→isSet T.squash₁) On.good z) }) (cover x)

open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Data.Nat using (isSetℕ; module PlusBis)
open import Cubical.HITs.Sn using (S₊∙; sphereConnected)
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Homotopy.Group.Base using (π'-comm)
open import StemSeven.TorsionTransfer using (module Torsion)
open import ThreeByThree using (send)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupEquiv; isSurjective; isInIm)
open import Cubical.Algebra.Group.DirProd using (DirProd)
open import Cubical.ZCohomology.Base using (coHom)
open import Cubical.ZCohomology.RingStructure.CupProduct using (_⌣_)
open import Cubical.ZCohomology.RingStructure.GradedCommutativity using (gradedComm-⌣)
open import RelativeMultiple using (Killed; Divisible)
open import StemSeven.TorsionTransfer using (inverse)

import SuspendedClasses
import DoubleWordRange
import WordIntervals
open IsGroupHom

module At (σ : S₊∙ 15 →∙ S₊∙ 8) where
  module A = ProjectedDivision.At 6 13 23 3 σ
  open A using (module D; X; Y; Z)
  W = π'Gr 24 (S₊∙ 8)
  module H = GroupStr (snd W)
  post = π'∘∙Hom 24 σ
  E = suspMapπ'Hom {A = S₊∙ 7} 23
  E' = suspMapπ'Hom {A = S₊∙ 8} 24

  private
    abstract
      commute : {B : Type₀} (x y : coHom 8 B) → x ⌣ y ≡ y ⌣ x
      commute {B} x y = gradedComm-⌣ 8 8 x y
        ∙ cong (λ p → subst (λ n → coHom n B) p (y ⌣ x)) (isSetℕ _ _ (PlusBis.+'-comm 8 8) refl)
        ∙ transportRefl _

      low : Divides 3 (A.E² 13)
      low = DoubleWordRange.At.transfer 4 10 3 columns
        where
        columns : DoubleWordRange.At.Test 4 10 3
        columns B h = tail 1 2 5 refl (block 0 (inverse 3 2 2 1 refl) first)
          where open WordIntervals.On 4 commute 3 B h

      cover : isSurjective A.i
      cover x = T.∣ invEq (fst e) x , secEq (fst e) x ∣₁
        where
        e : GroupEquiv (π'Gr 23 (S₊∙ 14)) Z
        e = SuspendedClasses.step (S₊∙ 14) 13 23 (sphereConnected 14) (2 , refl)

  module By (splitting : GroupEquiv (DirProd Z X) W)
    (formula : (z : fst Z) (x : fst X) →
      fst (fst splitting) (z , x) ≡ fst post z H.· fst E x)
    (exponent : Killed 240 A.B) (d : Divisible 3 X) where
    private
      module L = A.Given 80 2 53 refl exponent low d
      module Y' = GroupStr (snd Y)

    abstract
      suspended : (x : fst W) → D.Has (fst E' x)
      suspended x = subst D.Has (sym (pres· (snd E') (fst post z) (fst E y))
        ∙ cong (fst E') (sym (formula z y) ∙ secEq (fst splitting) x))
        (D.combine _ _ (L.projected cover z) (D.along (A.E² 23) d y))
        where
        z : fst Z
        z = fst (invEq (fst splitting) x)
        y : fst X
        y = snd (invEq (fst splitting) x)

    abstract
      sixfold : Killed 6 Z → (x : fst W) → isInIm E (pos 6 ℤ[ W ]· x)
      sixfold small x = T.∣ pos 6 ℤ[ X ]· y ,
        homPresℤ· E y (pos 6) ∙ sym (H.·IdL _)
          ∙ cong (H._· (pos 6 ℤ[ W ]· fst E y)) (sym (send {n = 6} post z (small z)))
          ∙ sym (pres· (snd (Torsion.scale W (π'-comm 23 {A = S₊∙ 8}) 6)) _ _)
          ∙ cong (pos 6 ℤ[ W ]·_) (sym (formula z y) ∙ secEq (fst splitting) x) ∣₁
        where
        z : fst Z
        z = fst (invEq (fst splitting) x)
        y : fst X
        y = snd (invEq (fst splitting) x)
