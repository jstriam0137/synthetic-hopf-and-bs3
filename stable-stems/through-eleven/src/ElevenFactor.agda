{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ElevenFactor where

-- Compare the two brackets ⟨σ₂,16,ν₂⟩ and ⟨σ₂,16,η⟩ at S¹³.
-- After taking four times the first or multiplying the second by η²,
-- *every* pair of members gives the same answer.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.HITs.Susp using (suspFun∙)
open import Cubical.HITs.SetTruncation as ST using (∣_∣₂)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import StableStems.Range using (module Stem)
open import StemThree.TwoPrimaryReadout using (multiply)
open import HigherStems.ScalarComposition using (degree; source-degree; target-degree; pinchMultiple-class)
open import Cubical.Homotopy.Group.Base using (π'Gr)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; GroupEquiv→GroupHom)
open import Cubical.Algebra.Group.ZAction using (homPresℤ·)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import HigherStems.HopfPrimary using (σ; σ₂; σ₂-class)
import HigherStems.TodaNullVariation as Variation
import NinthStemCandidate as N
import HigherStems.Toda as Toda
import TodaSlide
open import HigherStems.SuspendedDegree using (ordinary-source-degree)
open import HopfLiftDesuspension using (suspend-composite-at)
import StemSeven.EtaPre as Pre
import HigherStems.EtaCube as Cube
import HigherStems.FourthVanishing as Fourth
import HigherStems.NullhomotopyUniqueness as Nulls
import HigherStems.TodaFactorization as Factorization
import EleventhStemCandidate as E
import EleventhCoset as Coset

module D = E.Companion
private
  module J = GroupStr (snd (Stem.G 11 0))
  last = degree 22 4
  module F = Factorization.For E.left E.middle E.right last E.eta-right E.eta-tail
  module V = Nulls.FromVanishing (S₊∙ 23) (S₊∙ 20) Fourth.class-zero

four : E.Candidate → fst (Stem.G 11 0)
four c = pos 4 ℤ[ (Stem.G 11 0) ]· fst c

private
  abstract
    canonical : (c : E.Candidate) → four c ≡ pos 2 ℤ[ (Stem.G 11 0) ]· Coset.twice-bracket
    canonical c = multiply (Stem.G 11 0) (fst c) 2 2
      ∙ cong (pos 2 ℤ[ (Stem.G 11 0) ]·_) (sym (Coset.computes c))

    factor : T.∥ F.Factor ∥₁
    factor = Iso.fun ST.PathIdTrunc₀Iso
      (source-degree 22 4 E.right ∙ sym Cube.at-fifteen-suspended)

    suspended-tail : suspFun∙ (fst E.eta-tail) ≡ E.eta-square
    suspended-tail = Pre.With.to-normal E.eta-tail
      ∙ suspend-composite-at 21 22 (Cube.eta 16) (Cube.eta 17)

    -- Any left nullhomotopy of the companion can be reused in the
    -- first bracket. The discrepancy on the right lives in π₄ˢ = 0.
    shared : (p : D.LeftNull) (q : E.Bracket.RightNull) (r : D.RightNull) →
      four (E.Bracket.from-choices (p , q)) ≡ E.companion-product (D.from-choices (p , r))
    shared p q r = sym (ordinary-source-degree 22 4 (E.representative p q))
      ∙ T.rec (J.is-set _ _) (λ e → F.class-factor e p q r
          (V.equal (F.right-null e q) (F.Through.right-null r))) factor
      ∙ cong ∣_∣₂ (cong (D.representative p r ∘∙_) suspended-tail)

abstract
  four-every : (c : E.Candidate) (d : D.Candidate) → four c ≡ E.companion-product d
  four-every c (y , m) = T.rec2 (J.is-set _ _) (λ { ((p , r) , path) q →
    canonical c ∙ sym (canonical (E.Bracket.from-choices (p , q)))
      ∙ shared p q r ∙ cong (ST.map E.product-representative) path })
    m (Iso.fun ST.PathIdTrunc₀Iso E.right-zero)

-- The reverse order of the ninth bracket at S¹³. Its outer map is
-- literally the suspension of the last entry in ⟨η,2,8σ₂⟩.
module Reverse where
  outer = suspMap 18 N.right
  middle = degree 19 2
  module Bracket = Toda.Bracket outer middle E.eta-right

  private
    eight = degree 19 8
    Y = Stem.G 9 2
    module H = GroupStr (snd Y)
    module Replace = Variation.SameLeftClass outer (E.left ∘∙ eight) middle E.eta-right
    module Slide = TodaSlide.Left E.left eight middle E.eta-right
    up = compGroupHom (GroupEquiv→GroupHom (Stem.step 7 2))
      (GroupEquiv→GroupHom (Stem.step 7 3))
    G = Stem.G 7 4
    K = π'Gr 19 (S₊∙ 20)

    abstract
      suspended : fst up ∣ σ₂ 2 ∣₂ ≡ ∣ E.left ∣₂
      suspended = cong (fst up) (σ₂-class 2)
        ∙ homPresℤ· up ∣ σ 2 ∣₂ (pos 225) ∙ sym (σ₂-class 4)

      first : ∣ outer ∣₂ ≡ ∣ E.left ∘∙ eight ∣₂
      first = cong (fst up) (sym (pinchMultiple-class 17 8 (σ₂ 2)))
        ∙ homPresℤ· up ∣ σ₂ 2 ∣₂ (pos 8)
        ∙ cong (pos 8 ℤ[ G ]·_) suspended ∙ sym (source-degree 19 8 E.left)

      sixteen : ∣ eight ∘∙ middle ∣₂ ≡ ∣ E.middle ∣₂
      sixteen = source-degree 19 2 eight
        ∙ cong (pos 2 ℤ[ K ]·_) (sym (pinchMultiple-class 19 8 (idfun∙ _)))
        ∙ sym (multiply K ∣ idfun∙ _ ∣₂ 2 8)
        ∙ pinchMultiple-class 19 16 (idfun∙ _)

  abstract
    exists : T.∥ Bracket.Candidate ∥₁
    exists = Bracket.from-null-classes
      (cong (ST.map (_∘∙ middle)) first
        ∙ cong ∣_∣₂ (∘∙-assoc E.left eight middle)
        ∙ cong (ST.map (E.left ∘∙_)) sixteen ∙ E.left-zero)
      (target-degree (Cube.eta 14) 2 ∙ Cube.two-eta 15)

    slide : (y : Bracket.Classes) → Bracket.Member y → D.Member y
    slide y m = Slide.middle E.middle sixteen y (Replace.member first y m)

    -- The sign of bracket reversal is immaterial.
    negative : (y : Bracket.Classes) → Bracket.Member y → D.Member (H.inv y)
    negative y m = subst D.Member (sym fixed) d
      where
      d : D.Member y
      d = slide y m
      fixed : H.inv y ≡ y
      fixed = sym (GroupTheory.invUniqueL Y {g = y} {h = y}
        (cong (y H.·_) (sym (H.·IdR y)) ∙ E.two-companion-member y d))
