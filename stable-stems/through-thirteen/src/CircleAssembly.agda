{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module CircleAssembly where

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

-- The seven pair bounds are 2, 3, 16, 1, 6, 1 and 8.
-- In particular the cells of incidence 5 and 7 cost nothing.
open import CircleLayer using (Size; first; initial; module Pair)
open import StemSeven.EnhancedChain using (Enhanced)
open import SevenIncidence using (Long)
open import EightIncidence using (Model)
import StemSeven.InitialDegree as Initial
import StemSeven.MiddleDegree as Middle
import EnhancedDegrees as D
import CircleSixPair
import CirclePairBounds as B

module On (s : Model) where
  open Model s using (earlier; a₁₅)
  open Long earlier using (e; a₁₁; a₁₂; a₁₃; a₁₄)
  open Enhanced e using (t; r₆; e₆; r₈; e₈; a₃; a₄; a₅; a₆; a₇; a₈; a₉; a₁₀)

  module M = Middle.On t r₆ e₆ r₈ e₈
  module A₃ = Pair 0 a₄ a₅ (first a₃)
  module A₄ = Pair 2 a₆ a₇ A₃.next
  module A₅ = Pair 4 a₈ a₉ A₄.next
  module A₆ = Pair 6 a₁₀ a₁₁ A₅.next
  module A₇ = Pair 8 a₁₂ a₁₃ A₆.next
  module A₈ = Pair 10 a₁₄ a₁₅ A₇.next

  abstract
    two : Size 2 (P.cofib a₃)
    two = initial a₃ (B.Two.bound a₃ (Initial.On.pointed e))

    three : Size 6 A₃.B
    three = A₃.carry 2 3 two (B.Three.bound A₃.g M.degree₃)

    four : Size 96 A₄.B
    four = A₄.carry 6 16 three (B.Four.bound A₄.g M.degree₄)

    five : Size 96 A₅.B
    five = A₅.carry 96 1 four (B.Five.bound A₅.g (D.On.five e))

    six : Size 576 A₆.B
    six = A₆.carry 96 6 five (B.Six.bound A₆.g (CircleSixPair.On.pointed earlier))

    seven : Size 576 A₇.B
    seven = A₇.carry 576 1 six (B.Seven.bound A₇.g (Long.pointed earlier))

    eight : Size 4608 A₈.B
    eight = A₈.carry 576 8 seven (B.Eight.bound A₈.g (Model.pointed s))
