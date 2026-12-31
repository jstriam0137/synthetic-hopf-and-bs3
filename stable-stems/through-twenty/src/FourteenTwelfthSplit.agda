{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module FourteenTwelfthSplit where

-- A direct calculation at the odd primes in the upper diagonal.
-- Only S¹² contributes an odd term, with generator 8 W₁₂ν.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; _·_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Group.Base using (π'-comm; π'Gr; 1π')
open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.Subgroup using (kerGroup≡)
open import Cubical.Algebra.Group.DirProd using (DirProd)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StableStems.Vanishing using (fourth-stem; fifth-stem)
open import StemThree.FiniteFamilyBound using (Bound)
open import StemThree.BoundTransfers using (group-surjection-bound; fin-bound)
open import StemThree.TwoPrimaryReadout using (multiply)
open import StemThree.CyclicPower using (module Generated)
open import ThreeByThree using (send; Period)
open import FourteenthCorrection
open import FourteenthDescent using (module Ten; ten)
open import FourteenTwelfthColumn
open import FourteenTopAxes
import FifteenSquareMark as Mark
import NineKernel as K
import StemSeven.TorsionTransfer as TT
import StemSeven.CoprimeSplit as CRT
import StemSeven.ThirdChart as Third
open IsGroupHom

module D₁₀ = K.James.Degree 8 22 using (attaching; preimage)
module D₁₁ = K.James.Degree 9 23 using (attaching; preimage)
A₁₀ = π'Gr 23 (S₊∙ 10)
A₁₁ = π'Gr 24 (S₊∙ 11)
E₁₀ = Ten.E
q = compGroupHom E₁₁ E₁₂

abstract
  ten-inj : isInjective E₁₀
  ten-inj x p = T.rec (S.squash₂ _ _) (λ { (v , t) → sym t
    ∙ cong (fst D₁₀.attaching) (isContr→isProp (fifth-stem 12) v (1π' 24))
    ∙ pres1 (snd D₁₀.attaching) }) (D₁₀.preimage (4 , refl) (3 , refl) x p)

  eleven-inj : isInjective E₁₁
  eleven-inj x p = T.rec (S.squash₂ _ _) (λ { (v , t) → sym t
    ∙ cong (fst D₁₁.attaching) (isContr→isProp (fourth-stem 15) v (1π' 25))
    ∙ pres1 (snd D₁₁.attaching) }) (D₁₁.preimage (6 , refl) (5 , refl) x p)

  intersection : (x : fst A₁₂) → isInKer E₁₂ x → isInKer H₁₂ x → Period 2 A₁₂ x
  intersection x p h = T.rec (V.is-set _ _) (λ { (v , t) → cong (pos 2 ℤ[ A₁₂ ]·_) (sym t)
    ∙ sym (multiply A₁₂ (fst d v) 2 12) ∙ send {n = 24} d v (U.period v) }) (residual x p h)

  kernel-q : (x : fst A₁₁) → isInKer q x → Period 2 A₁₁ x
  kernel-q x p = eleven-inj _ (homPresℤ· E₁₁ x (pos 2)
    ∙ intersection _ p (J.suspends x))

ten-equiv : GroupEquiv A₁₀ A₁₁
ten-equiv = BijectionIsoToGroupEquiv (bijIso E₁₀ ten-inj ten)

Exponent : ℕ → Group₀ → Type₀
Exponent n A = (x : fst A) → Period n A x

private
  module Upper = GroupStr (snd A₁₅)
  twice₁₅ = TT.Torsion.scale A₁₅ (π'-comm 27 {A = S₊∙ 15}) 2

  abstract
    lift-two : (x : fst A₁₅) → isInKer E₁₅ x → Period 2 A₁₅ x
    lift-two x p = T.rec (Upper.is-set _ _) (λ { (z , a) →
      cong (fst twice₁₅) (sym a) ∙ homPresℤ· twice₁₅ Mark.square z
      ∙ cong (z ℤ[ A₁₅ ]·_) Mark.twice-square ∙ rUnitℤ· A₁₅ z })
      (Mark.Critical.kernel→multiple x p)

    twice-up : {A B : Group₀} (f : GroupHom A B) →
      ((x : fst A) → isInKer f x → Period 2 A x) →
      (m : ℕ) → Exponent m B → Exponent (2 · m) A
    twice-up {A} f k m b x = multiply A x 2 m ∙ k _
      (homPresℤ· f x (pos m) ∙ b (fst f x))

comm = π'-comm 24 {A = S₊∙ 12}
module P = TT.At (π'-comm 24 {A = S₊∙ 23}) comm d 3
module Split = CRT.On A₁₂ comm
module Decompose = Split.Split 3 32 (TT.inverse 3 32 2 21 refl) using (equivalence)
Binary = Split.L.group 32
axis = pos 8 ℤ[ A₁₂ ]· wν

abstract
  ternary : Period 3 A₁₂ axis
  ternary = sym (multiply A₁₂ wν 3 8) ∙ period

module At (exponent : Exponent 2 Mark.Stable) where
  abstract
    exp₁₅ : Exponent 4 A₁₅
    exp₁₅ = twice-up E₁₅ lift-two 2 exponent

    exp₁₄ : Exponent 8 A₁₄
    exp₁₄ = twice-up E₁₄ Q₁₄.two 4 exp₁₅

    exp₁₃ : Exponent 16 A₁₃
    exp₁₃ = twice-up E₁₃ Q₁₃.two 8 exp₁₄

    exp₁₁ : Exponent 32 A₁₁
    exp₁₁ = twice-up q kernel-q 16 exp₁₃

    exp₁₀ : Exponent 32 A₁₀
    exp₁₀ x = ten-inj _ (homPresℤ· E₁₀ x (pos 32) ∙ exp₁₁ _)

    exp₁₂ : Exponent 96 A₁₂
    exp₁₂ x = multiply A₁₂ x 2 48 ∙ intersection _
      (homPresℤ· E₁₂ x (pos 48) ∙ multiply A₁₃ (fst E₁₂ x) 3 16
        ∙ cong (pos 3 ℤ[ A₁₃ ]·_) (exp₁₃ _) ∙ rUnitℤ· A₁₃ (pos 3))
      (homPresℤ· H₁₂ x (pos 48) ∙ multiply J.Z (fst H₁₂ x) 2 24
        ∙ cong (pos 2 ℤ[ J.Z ]·_) (C.period _) ∙ rUnitℤ· J.Z (pos 2))

  private
    module Small = P.Kernel 2 (TT.two 1) two using (correct)
    module Point = Third.On A₁₂ axis ternary eight-live using (module Inside)
    module Inside = Point.Inside P.Y.scale ternary using (at-one; chart)
    module Power = Generated A₁₂ axis 2 ternary using (hom; map)
    cover : GroupHom (ℤGroup/ 3) P.Y.group
    fst cover i = Power.map i , send {n = 3} (Split.L.scale (fst i)) axis ternary
    snd cover = makeIsGroupHom λ i j → kerGroup≡ P.Y.scale (pres· (snd Power.hom) i j)

    abstract
      hit : (y : fst P.Y.group) → isInIm P.restriction y
      hit (y , p) = Small.correct (y , p) (kernel y
        (sym (snd (TT.inverse 3 16 1 5 refl) A₁₃ (fst E₁₂ y) (send {n = 3} E₁₂ y p))
        ∙ cong (pos 1 ℤ[ A₁₃ ]·_) (exp₁₃ _) ∙ rUnitℤ· A₁₃ (pos 1)))

      onto : isSurjective cover
      onto y = T.map (λ { ((v , p) , t) →
        let x , a = U.divide 2 8 refl v p
            n , b = powers x
            z = pos n ℤ[ ℤGroup/ 3 ]· (1 , tt)
        in z , kerGroup≡ P.Y.scale
          (homPresℤ· Power.hom (1 , tt) (pos n)
          ∙ cong (pos n ℤ[ A₁₂ ]·_) (V.·IdR axis)
          ∙ sym (homPresℤ· (Split.L.scale 8) wν (pos n))
          ∙ cong (pos 8 ℤ[ A₁₂ ]·_) b
          ∙ sym (homPresℤ· d x (pos 8)) ∙ cong (fst d) a ∙ cong fst t) }) (hit y)

      small : Bound 3 (fst P.Y.group)
      small = group-surjection-bound cover onto (fin-bound 3)

  odd : GroupEquiv (ℤGroup/ 3) P.Y.group
  odd = Inside.chart small

  split : GroupEquiv (DirProd (ℤGroup/ 3) Binary) A₁₂
  split = compGroupEquiv (CRT.product odd idGroupEquiv)
    (compGroupEquiv Decompose.equivalence (Split.full 96 exp₁₂))

  abstract
    marked : fst (fst split) ((1 , tt) , GroupStr.1g (snd Binary)) ≡ axis
    marked = V.·IdR _ ∙ Inside.at-one small
