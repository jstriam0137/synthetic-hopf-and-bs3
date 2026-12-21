{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ConeThreeCells where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_; idfun)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Data.Nat using (ℕ; suc; _+_; _·_; ·-identityʳ; ·-comm; _∸_)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn; sphereConnected)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.Pushout as P
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; 1π')
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInIm; isInKer; GroupHom; GroupEquiv)
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom; idGroupHom)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; distrℤ·; rUnitℤ·)
open import StemSeven.Cyclic120 using (module Chart)
open import StemThree.FiniteFamilyBound
open import StemThree.GroupImageBound using (extension-from-lift)
open import StemThree.TwoPrimaryReadout using (multiply)
open IsGroupHom

open import Cubical.Foundations.Equiv using (invEquiv; idEquiv)
open import Cubical.Data.Sigma using (≡-×)
open import Cubical.Algebra.Group.MorphismProperties using (GroupEquiv→GroupHom)
open import StemSeven.NineRunExcision using (up; c-up; quotient; move-exp)
open import StemSeven.PairCollapse using (inc)
open import StemSeven.CircleExponents using (Exponent)
open import ThreeByThree using (send)
open import CircleLayer using (S; first)
open import StemSeven.EnhancedChain using (Enhanced)
open import SevenIncidence using (Long)
open import EightIncidence using (Model)
open import NuConeExact using (Cν; Nine)
open import ConePairClearance using (move; Clear; natural; module Eighteen)
import LongMoorePairs as Old
import EnhancedDegrees as D
import StemSeven.InitialDegree as Initial
import MooreIncidence
import CircleOddImage
import CircleOddFactors as Odd
import CellExponent
import NineClassification as N

private
  abstract
    twice : Exponent 2 Nine
    twice x = T.rec (ST.squash₂ _ _) (λ e →
      let u = invEq (fst e) x in
      cong (pos 2 ℤ[ Nine ]·_) (sym (secEq (fst e) x))
      ∙ send {n = 2} (GroupEquiv→GroupHom e) u
        (≡-× (bit (fst u)) (≡-× (bit (fst (snd u))) (bit (snd (snd u)))))) (N.classified 8)
      where
      bit : Exponent 2 (ℤGroup/ 2)
      bit = Odd.Three.bit (idfun _)

module On (s : Model) where
  open Model s using (earlier)
  open Long earlier using (e)
  open Enhanced e using (a₃; a₄; a₅)
  X = S (P.cofib a₃)
  Y = S (P.cofib a₄)
  Z = S (P.cofib a₅)
  module F = MooreIncidence.Pair.First 14 (up 12 a₃) (14 , refl) (14 , refl)

  abstract
    first-exp : Exponent 2 (π'Gr 16 X)
    first-exp = move-exp 16 2 (invEquiv (quotient 13 a₃ (idEquiv _)))
      (isConnectedSubtr 2 3 (Old.bottom 11 (up 13 a₃))) (pt (P.cofib∙ (up 13 a₃)))
      (λ x → T.rec (ST.squash₂ _ _) (λ { (p , d) →
         F.first 1 (D.suspend-degree 13 2 2 (a₃ , p) d) (D.first 13) x }) (Initial.On.pointed e)) (pt X)
    start : Clear 2 X
    start f x = cong (fst (π'∘∙Hom 27 f)) (CircleOddImage.period (idGroupHom {G = π'Gr 27 X})
      2 (CircleOddImage.On.base s) x) ∙ pres1 (snd (π'∘∙Hom 27 f))
    c : isConnected 17 (typ Y)
    c = c-up 13 4 (isConnectedFun→isConnected 4 (isConnectedFunCancel (inc a₄) (λ _ → tt) 3
      (inrConnected 3 (λ _ → tt) a₄ (isConnected→isConnectedFun 3 (isConnectedSubtr 3 2 (sphereConnected 4))))
      (isConnected→isConnectedFun 4 (first a₃))))

  module L = Eighteen {X} (c-up 13 4 (first a₃)) (up 13 a₄ , refl) first-exp
  module A = CellExponent.At {Y} 11 (up 13 a₅) (isConnectedSubtr 8 9 c)
  module B = A.Exact 27 16 13 refl c
    (inrConnected 14 (λ _ → tt) (up 13 a₅) (isConnected→isConnectedFun 14
      (isConnectedSubtr 14 5 (sphereConnected 18)))) refl

  abstract
    lower-cell : Clear 4 Y
    lower-cell = move {X = Y} {Y = L.Attach.Y} (invEquiv (quotient 13 a₄ (idEquiv _)))
      (isConnectedSubtr 2 6 L.Attach.next) (L.clear start)

    upper-cell : Clear 8 A.Y
    upper-cell f x = T.rec (ST.squash₂ _ _) (λ { (v , t) →
      cong (fst (π'∘∙Hom 27 f)) (multiply B.G x 4 2 ∙ cong (pos 4 ℤ[ B.G ]·_) (sym t)
        ∙ sym (homPresℤ· B.inc v (pos 4))) ∙ natural B.i f (pos 4 ℤ[ π'Gr 27 Y ]· v) ∙ lower-cell (f ∘∙ B.i) v })
      (B.kernel _ (homPresℤ· B.top x (pos 2) ∙ twice (fst B.top x)))

    clear : Clear 8 Z
    clear = move {X = Z} {Y = A.Y} (invEquiv (quotient 13 a₅ (idEquiv _)))
      (isConnectedSubtr 2 6 A.next) upper-cell
