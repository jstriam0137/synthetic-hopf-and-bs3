{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SixteenRimCorrection where

-- The parity of a Hopf value is its twelfth multiple in C₂₄.
-- Every even value occurs already on the suspension kernel.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq)
open import Cubical.Data.Sum using (_⊎_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Nat using (ℕ; snotz)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'-comm; 1π')
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StableStems.Third using (third-stem)
open import StableStems.TwoValues using (module Pair)
open import StemSeven.TorsionTransfer using (module Torsion)
open import StemThree.TwoPrimaryReadout using (multiply)
open import ThreeByThree using (Period)
open import SixteenRimDouble
import Cubical.Data.Empty as Empty

t = Torsion.scale J.Z (π'-comm 26 {A = S₊∙ 25}) 12
b = fst t C.generator

abstract
  live : b ≡ 1π' 28 → Empty.⊥
  live p = snotz (C.detect 12 p)

  period : Period 2 J.Z b
  period = sym (multiply J.Z C.generator 2 12) ∙ C.period _

module D = Pair J.Z b period

private
  abstract
    twice-multiple : (x : fst J.Z) → isInKer t x →
      Σ[ m ∈ ℕ ] pos m ℤ[ J.Z ]· twice-ν ≡ x
    twice-multiple x p =
      let v , q = C.divide 11 2 refl x p
          m = fst (invEq (fst (third-stem 20)) v)
          f = Torsion.scale J.Z (π'-comm 26 {A = S₊∙ 25}) m
      in m , homPresℤ· f C.generator (pos 2) ∙ cong (pos 2 ℤ[ J.Z ]·_) (C.generates v) ∙ q

abstract
  cases : (x : fst J.Z) → isInKer t x ⊎ (fst t x ≡ b)
  cases x = let m = fst (invEq (fst (third-stem 20)) x)
    in subst D.Either (sym (homPresℤ· t C.generator (pos m)) ∙ cong (fst t) (C.generates x)) (D.times m)

  high : (x : fst J.Z) → isInKer t x → T.∥ Σ[ v ∈ fst A₁₄ ] isInKer E₁₄ v × (fst H₁₄ v ≡ x) ∥₁
  high x z = T.map (λ { (k , q) →
    let m , p = twice-multiple x z
        u = k ℤ[ A₁₄ ]· wν
    in pos m ℤ[ A₁₄ ]· u ,
      (homPresℤ· E₁₄ u (pos m) ∙ cong (pos m ℤ[ A₁₅ ]·_)
        (homPresℤ· E₁₄ wν k ∙ cong (k ℤ[ A₁₅ ]·_) killed ∙ rUnitℤ· A₁₅ k)
        ∙ rUnitℤ· A₁₅ (pos m)) ,
      (homPresℤ· H₁₄ u (pos m) ∙ cong (pos m ℤ[ J.Z ]·_) (homPresℤ· H₁₄ wν k ∙ q) ∙ p)
      }) twice
