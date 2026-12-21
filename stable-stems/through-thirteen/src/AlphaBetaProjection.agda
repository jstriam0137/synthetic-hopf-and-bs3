{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module AlphaBetaProjection where

-- The two axes in the quaternionic splitting are independent on S⁴.
-- The Hopf axis ν₄β₁(7) and the suspended axis E(α₁(3) Eβ₁(5))
-- coincide after one more suspension, giving an explicit kernel class.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.Base using (1π'; π'∘∙Hom)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInKer)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemThree.TwoPrimaryReadout using (multiply)
open import HigherStems.HopfPrimary using (ν)
open import SuspensionComposition using (iterate; module Post)
open import TenthSuspensions using (A)
open import ThreeByThree using (send; Period)
import BetaOne as B
import BetaSeven as Seven
import StemSeven.EtaPre as Pre
open import AlphaBetaFive using (second; β₈; on-first)
open import FiveSuspensionReflection using (module Degree)
open Degree 16 using (G; E₄)
open import StemSeven.TripledStem using (q)
open ST using (∣_∣₂)
open IsGroupHom


post = π'∘∙Hom 16 q
hopf = fst post Seven.β₁

private
  module Y = GroupStr (snd G)
  H = π'∘∙Hom 17 (ν 0)
  abstract
    expand : (x : fst (A 7)) → fst (π'∘∙Hom 17 (B.α₁ 0)) (fst (iterate 16 6 1) x)
      ≡ pos 16 ℤ[ G ]· fst H (fst (iterate 16 6 1) x)
    expand = ST.elim (λ _ → ST.isSetPathImplicit) λ u →
      let f = Pre.With.At.by u (S₊∙ 5) in
        cong (fst f) (B.α₁-class 0) ∙ homPresℤ· f ∣ ν 0 ∣₂ (pos 16)

    reduce : (x : fst G) → Period 3 G x → pos 16 ℤ[ G ]· x ≡ x
    reduce x t = cong (x Y.·_) (multiply G x 5 3 ∙ cong (pos 5 ℤ[ G ]·_) t ∙ rUnitℤ· G _) ∙ Y.·IdR x


abstract
  on-hopf : fst E₄ hopf ≡ second
  on-hopf = Post.natural 16 6 3 q 1 Seven.β₁
    ∙ sym (reduce (fst H β₈) (send {n = 3} H β₈
      (send {n = 3} (iterate 16 6 1) Seven.β₁ Seven.three)))
    ∙ sym (expand Seven.β₁)
