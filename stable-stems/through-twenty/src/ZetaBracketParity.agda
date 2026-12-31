{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ZetaBracketParity where

-- The two-by-two matrix calculation on S⁹ determines a single
-- residue for the bracket on S¹¹. The kernel of E² is a split
-- involution, and both indeterminacies at S¹¹ are killed by 252.
open import Cubical.Foundations.Prelude hiding (lift)
open import Cubical.Foundations.Pointed
import Cubical.Data.Sum.Base as Sum
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Relation.Nullary using (¬_; isProp¬)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as S
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'; π'-comm)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap; suspMapπ'Hom)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInKer)
open import Cubical.Algebra.Group.MorphismProperties using (GroupEquiv→GroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; rUnitℤ·)
open import StemSeven.TorsionTransfer using (module Torsion)
open import StemSeven.Cyclic120 using (module Chart)
open import StemThree.TwoPrimaryReadout using (multiply)
open import ThreeByThree using (send; Period)
open import SuspensionComposition using (iterate)
open import SuspendedClasses using (normalize)
open import HigherStems.ScalarComposition using (degree; target-degree)
open import HigherStems.SuspendedDegree using (ordinary-degree-class)
open import StableStems.SeventhRange using () renaming (projection to σ)
open import StableSecond using (second-stem)
open import LowProducts using (η; η²)
open import SixteenSixExact using (Y)
open import ElevenHighKernel using (A₉; E₁₀)
open import ElevenStability using (Stable; section; lifts; eleven)
open import NineNu using (to-stable; kernel; order)
open import FourteenSixComplete using (primitive-value)
open import ZetaDescent using (onto-ten)
import ElevenComplete
import TodaCoset
import TodaSuspension
import HigherStems.Toda as Toda
open IsGroupHom
open S using (∣_∣₂)

a = η² 6 ∘∙ σ 3
b = suspMap 18 a
c = suspMap 19 b
module Low = Toda.Bracket (degree 8 2) (η 6) a
module High = Toda.Bracket (degree 10 2) (η 8) c
up = iterate 19 8 2

private
  module A = GroupStr (snd A₉)
  module B = GroupStr (snd Y)
  module F = TodaSuspension.Between (degree 8 2) (η 6) a using (member-at)
  module G = TodaSuspension.Between (degree 9 2) (η 7) b using (member-at)
  module K = TodaCoset.For (degree 10 2) (η 8) c using (module Read; L; R; post; pre)
  scale = Torsion.scale Y (π'-comm 20 {A = S₊∙ 11}) 252
  E = suspMapπ'Hom {A = S₊∙ 10} 20

  abstract
    lift : (x : fst A₉) → Low.Member x → High.Member (fst up x)
    lift x m = subst High.Member (cong B.inv (presinv (snd E) _) ∙ GroupTheory.invInv Y _)
      (G.member-at (degree 10 2) (η 8) c (ordinary-degree-class 9 2)
        (cong ∣_∣₂ (normalize 10 (η 7))) (cong ∣_∣₂ (normalize 19 b)) _
        (F.member-at (degree 9 2) (η 7) b (ordinary-degree-class 8 2)
          (cong ∣_∣₂ (normalize 9 (η 6))) (cong ∣_∣₂ (normalize 18 a)) x m))

    two : (x : fst A₉) → isInKer to-stable x → Period 2 A₉ x
    two x q = T.rec (A.is-set _ _) (Sum.rec
      (λ p → cong (pos 2 ℤ[ A₉ ]·_) p ∙ rUnitℤ· A₉ (pos 2))
      (λ p → cong (pos 2 ℤ[ A₉ ]·_) p ∙ order)) (kernel x q)

    preserve : (x : fst A₉) → Period 252 Y (fst up x) → Period 252 A₉ x
    preserve x p = cong (pos 252 ℤ[ A₉ ]·_) split
      ∙ pres· (snd (Torsion.scale A₉ (π'-comm 18 {A = S₊∙ 9}) 252)) z y
      ∙ cong₂ A._·_ (multiply A₉ z 126 2 ∙ cong (pos 126 ℤ[ A₉ ]·_) (two z q)
        ∙ rUnitℤ· A₉ (pos 126))
        (send {n = 252} section (fst to-stable x)
          (send {n = 252} (GroupEquiv→GroupHom eleven) (fst up x) p))
      ∙ A.·IdL _
      where
      y z : fst A₉
      y = fst section (fst to-stable x)
      z = x A.· A.inv y
      split : x ≡ z A.· y
      split = sym (A.·IdR x) ∙ cong (x A.·_) (sym (A.·InvL y)) ∙ A.·Assoc x (A.inv y) y
      module M = GroupStr (snd Stable)
      q : isInKer to-stable z
      q = pres· (snd to-stable) x (A.inv y) ∙ cong (fst to-stable x M.·_)
        (presinv (snd to-stable) y ∙ cong M.inv (lifts (fst to-stable x))) ∙ M.·InvR _

    pre : (u : fst K.L) → Period 252 Y (fst K.pre u)
    pre u = multiply Y (fst K.pre u) 126 2 ∙ cong (pos 126 ℤ[ Y ]·_)
      (send {n = 2} K.pre u (Chart.period 1 K.L (second-stem 7) u)) ∙ rUnitℤ· Y (pos 126)

    twice : (x : π' 21 (S₊∙ 10)) → fst K.post (fst E₁₀ x) ≡ pos 2 ℤ[ Y ]· fst E₁₀ x
    twice = S.elim (λ _ → S.isSetPathImplicit) λ u → target-degree u 2

    post : (u : fst K.R) → Period 252 Y (fst K.post u)
    post u = T.rec (B.is-set _ _) (λ { (v , t) → cong (pos 252 ℤ[ Y ]·_)
      (cong (fst K.post) (sym t) ∙ twice v) ∙ sym (multiply Y (fst E₁₀ v) 252 2)
      ∙ full (fst E₁₀ v) }) (onto-ten u)
      where
      full : (x : fst Y) → Period 504 Y x
      full x = T.rec (B.is-set _ _) (λ e → Chart.period 503 Y e x)
        (ElevenComplete.Along.cyclic (Cubical.Algebra.Group.MorphismProperties.invGroupEquiv eleven))

  module Read = K.Read scale pre post using (independent)

abstract
  odd : (y : fst Y) → High.Member y → ¬ Period 252 Y y
  odd y m = T.rec (isProp¬ _) (λ { (x , q , r) t →
    r (preserve x (Read.independent (fst up x , lift x q) (y , m) ∙ t)) }) primitive-value
