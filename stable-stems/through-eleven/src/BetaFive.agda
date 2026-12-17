{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module BetaFive where

-- The Toda bracket on S⁵ need not have zero indeterminacy.
-- After double suspension every defining system gives the mark on S⁷.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn using (S₊∙; sphereConnected)
open import Cubical.HITs.Susp using (suspFun∙)
open import Cubical.HITs.SetTruncation using (∣_∣₂)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Connected using (isConnectedSubtr)
open import Cubical.Homotopy.Group.Base using (π'∘∙Hom; π'Gr; 1π')
open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInIm; GroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StemSeven.Cyclic120 using (module Chart)
open import UnstableClient using (eleven-five)
open import MarkedSixth using (sixth-stem)
open import SuspendedClasses using (normalize)
open import HigherStems.HopfPrimary using (module Three)
open import TenthSuspensions using (A)
open import TenthDescent using (to-seven; E₆)
open import BetaOne as B using (α₁)
import BetaSeven as Seven
import HigherStems.Toda as Toda
import TodaSuspension as Suspension
import TodaTorsion

module Bracket = Toda.Bracket (α₁ 0) (α₁ 3) (α₁ 6)
open Bracket public using (Member; Candidate)
private
  module K = TodaTorsion.For (α₁ 0) (α₁ 3) (α₁ 6)
  module Shift = K.Shift (isConnectedSubtr 3 3 (sphereConnected 5)) 3 (B.three 6)
  module S₀ = Suspension.Between (α₁ 0) (α₁ 3) (α₁ 6)
  module S₁ = Suspension.Between (α₁ 1) (α₁ 4) (α₁ 7)
  module V = GroupStr (snd (A 7))
  open IsGroupHom

  abstract
    cancel : {X Y : Group₀} (f : GroupHom X Y) (x : fst X) →
      pos 3 ℤ[ X ]· x ≡ GroupStr.1g (snd X) →
      ((y : fst Y) → pos 2 ℤ[ Y ]· y ≡ GroupStr.1g (snd Y)) →
      fst f x ≡ GroupStr.1g (snd Y)
    cancel {X} {Y} f x p two =
      sym (GroupStr.·IdR (snd Y) (fst f x))
      ∙ cong (GroupStr._·_ (snd Y) (fst f x)) (sym (two (fst f x)))
      ∙ sym (homPresℤ· f x (pos 3)) ∙ cong (fst f) p ∙ pres1 (snd f)

    step : (k : ℕ) → ∣ suspFun∙ (fst (α₁ k)) ∣₂ ≡ ∣ α₁ (suc k) ∣₂
    step k = cong ∣_∣₂ (normalize (Three.index k) (α₁ k)) ∙ B.step k

    even : (x : fst (A 6)) → V.inv (fst E₆ (GroupStr.inv (snd (A 6)) x)) ≡ fst E₆ x
    even x = cong V.inv (presinv (snd E₆) x) ∙ GroupTheory.invInv (A 7) (fst E₆ x)

abstract
  left-zero : ∣ α₁ 0 ∘∙ α₁ 3 ∣₂ ≡ 1π' 11
  left-zero = cancel (π'∘∙Hom 10 (α₁ 0)) ∣ α₁ 3 ∣₂ (B.three 3)
    (Chart.period 1 (π'Gr 10 (S₊∙ 5)) eleven-five)

  right-zero : ∣ α₁ 3 ∘∙ α₁ 6 ∣₂ ≡ 1π' 14
  right-zero = cancel (π'∘∙Hom 13 (α₁ 3)) ∣ α₁ 6 ∣₂ (B.three 6)
    (Chart.period 1 (π'Gr 13 (S₊∙ 8)) (sixth-stem 0))

  exists : T.∥ Candidate ∥₁
  exists = Bracket.from-null-classes left-zero right-zero

  member : (x : fst (A 5)) → Member x → Seven.Member (fst to-seven x)
  member x p = subst Seven.Member (even _)
    (S₁.member-at (α₁ 2) (α₁ 5) (α₁ 8) (step 1) (step 4) (step 7) _
      (S₀.member-at (α₁ 1) (α₁ 4) (α₁ 7) (step 0) (step 3) (step 6) x p))

  image : (x : fst (A 5)) → Member x → fst to-seven x ≡ Seven.β₁
  image x p = cong fst (isContr→isProp Seven.singleton (_ , member x p) Seven.mark)

  -- Shuffling the rightmost degree-three map gives a factorization
  -- through α₁(5). Its source is the unstable π₁₅(S⁸).
  triple : (x : fst (A 5)) → Member x → isInIm (π'∘∙Hom 14 (α₁ 0)) (pos 3 ℤ[ A 5 ]· x)
  triple = Shift.factor
