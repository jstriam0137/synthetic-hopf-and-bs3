{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module CircleEtaTop where

-- The involution μη in π₂₆(S¹⁶) still has nonzero η-product
-- after one more suspension. This supplies a test for a Moore lift.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (retEq)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (1π')
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap; suspMapπ'Hom)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (GroupEquiv→GroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import StableStems.Range using (module Stem)
open import ThreeByThree using (send)
open import LowProducts using (η)
open import SuspensionComposition using (module Post)
import TenthMarks as Marks
import MuClassification as Mu
import MarkedNullHopf as H
import MuProduct as M
import ElevenOrderEight
open IsGroupHom
open ST using (∣_∣₂)

a : fst (Stem.G 10 4)
a = fst (fst (Stem.stabilize 10 4)) Marks.μη

E = suspMapπ'Hom {A = S₊∙ 16} 25
right = M.Right.by-η (S₊∙ 17) 24

private
  e = Stem.stabilize 11 4
  abstract
    marked : fst M.again Marks.μη ≡ M.μη²
    marked = T.rec (ST.squash₂ _ _) (λ c →
      cong (fst M.again) (H.Eta.computes c) ∙ sym (M.μη²-computes c)) Mu.exists

    natural : (x : fst M.Ten) →
      fst (fst e) (fst M.again x) ≡ fst right (fst (fst (Stem.stabilize 10 5)) x)
    natural = ST.elim (λ _ → ST.isSetPathImplicit) λ g →
      Post.natural 23 22 12 (suspMap 21 g) 4 ∣ η 20 ∣₂

abstract
  two : pos 2 ℤ[ Stem.G 10 4 ]· a ≡ 1π' 26
  two = send {n = 2} (GroupEquiv→GroupHom (Stem.stabilize 10 4)) Marks.μη Marks.two

  live : ¬ (fst right (fst E a) ≡ 1π' 28)
  live z = ElevenOrderEight.nonzero (sym marked ∙ sym (retEq (fst e) _)
    ∙ cong (Cubical.Foundations.Equiv.invEq (fst e))
      (natural Marks.μη ∙ z ∙ sym (pres1 (snd e)))
    ∙ retEq (fst e) (1π' 24))
