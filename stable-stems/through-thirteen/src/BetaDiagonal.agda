{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module BetaDiagonal where

-- A specified class of order nine on S⁵. The full Toda bracket
-- there has three members. Choose via the diagonal bracket on S⁶,
-- where the two indeterminacy maps have opposite signs.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (_≃_; invEq; secEq)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.HITs.Susp using (suspFun∙)
open import Cubical.HITs.SetTruncation as ST using (∣_∣₂)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'Gr; 1π')
open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupEquiv)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import BetaOne as B using (α₁)
open import TenthSuspensions using (A)
open import TenthDescent using (to-seven; E₅; E₆)
open import TenthCharts using (five-six)
open import TenthChoices using (Live; bracket; Full)
open import TenthComplete using (module Lower)
open import ThirdStageRaise using (step)
open import BetaAnticommutativity using (L; R; E³; interchange)
open import BetaTriple using (post)
open import DiagonalToda using (shift; up; module Powers)
open import NineDetector using (Choice)
import TenthChoices
import TenthBetaFibre as Fibre
import TodaSuspension
import BetaFive as Five
import BetaSeven as Seven
import StemSeven.EtaPre as Pre

module D = Powers 3 5 (α₁ 1)
private
  open IsGroupHom
  module X = GroupStr (snd (A 6))
  module Y = GroupStr (snd R)
  module S = TodaSuspension.Between (α₁ 1) D.g D.h
  module First = TodaSuspension.Between (α₁ 0) (α₁ 3) (α₁ 6)
  E = suspMapπ'Hom {A = S₊∙ 6} 12
  E' = suspMapπ'Hom {A = S₊∙ 7} 13
  E'' = suspMapπ'Hom {A = S₊∙ 8} 14

  abstract
    g : ∣ D.g ∣₂ ≡ ∣ α₁ 4 ∣₂
    g = cong (ST.map (up 2)) (step 1) ∙ cong (ST.map (up 1)) (step 2) ∙ step 3

    h : ∣ D.h ∣₂ ≡ ∣ α₁ 7 ∣₂
    h = cong (ST.map (up 3)) g ∙ cong (ST.map (up 2)) (step 4)
      ∙ cong (ST.map (up 1)) (step 5) ∙ step 6

    signed : (x : fst L) → shift 11 5 3 x ≡ Y.inv (fst E³ x)
    signed x = cong (λ z → Y.inv (fst E'' z))
      (cong (GroupStr.inv (snd (π'Gr 14 (S₊∙ 8)))) (presinv (snd E') (fst E x))
        ∙ GroupTheory.invInv (π'Gr 14 (S₊∙ 8)) (fst E' (fst E x)))

    compatibility : D.Interchange
    compatibility x = T.rec (X.is-set _ _) (λ p →
      cong (λ z → fst (Pre.With.At.by z (S₊∙ 6)) x) p ∙ interchange x
        ∙ sym (cong (fst post) (signed x) ∙ presinv (snd post) (fst E³ x)))
      (Iso.fun ST.PathIdTrunc₀Iso h)

    square : T.∥ D.P.Null 0 ∥₁
    square = T.rec2 T.squash₁ (λ p → λ { (x , m) → T.map
      (λ c → transport (λ i → α₁ 1 ∘∙ p (~ i) ≡ const∙ _ _) (fst (fst c)))
      (First.member-at (α₁ 1) (α₁ 4) (α₁ 7) (step 0) (step 3) (step 6) x m) })
      (Iso.fun ST.PathIdTrunc₀Iso g) Five.exists

module Canonical = D.Canonical compatibility

opaque
  β₆ : fst (A 6)
  β₆ = fst (Canonical.choose square)

  member-six : D.C.B.K.Member β₆
  member-six = snd (Canonical.choose square)

opaque
  β₅ : fst (A 5)
  β₅ = invEq (fst five-six) (X.inv β₆)

opaque
  unfolding β₅
  suspension : fst E₅ β₅ ≡ X.inv β₆
  suspension = secEq (fst five-six) (X.inv β₆)

  image : fst to-seven β₅ ≡ Seven.β₁
  image = cong (fst E₆) suspension ∙ presinv (snd E₆) β₆
    ∙ cong fst (isContr→isProp Seven.singleton (_ , S.member-at (α₁ 2) (α₁ 5) (α₁ 8)
      (step 1) (cong (ST.map (up 1)) g ∙ step 4) (cong (ST.map (up 1)) h ∙ step 7)
      β₆ member-six) Seven.mark)

  member : Five.Member β₅
  member = transport (sym (Fibre.fibre β₅)) image

  nine : pos 9 ℤ[ A 5 ]· β₅ ≡ 1π' 15
  nine = Lower.nine-times β₅ member

  three : ¬ (pos 3 ℤ[ A 5 ]· β₅ ≡ 1π' 15)
  three = Lower.order-nine β₅ member

  live : Live β₅
  live = bracket β₅ member

  enumerate : Fin 3 ≃ Five.Candidate
  enumerate = Fibre.enumerate (β₅ , member)

-- The only remaining input to both charts is the binary choice.
module With (c : Choice) where
  open TenthChoices.With (fst c) (fst (snd c)) (snd (snd c))
  open AtOdd β₅ live public using (fifteen-five; sixteen-six)
