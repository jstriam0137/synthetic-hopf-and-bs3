{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TodaDegreeRead where

-- The two outside indeterminacies reduce to multiples of three.
-- Multiplication by 80 kills both of them on the seventh stem.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'-comm; 1π')
open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
open import Cubical.Algebra.Group.Morphisms using (GroupHom; IsGroupHom; isInKer)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import StableStems.Vanishing using (fourth-stem)
open import StemSeven.TorsionTransfer using (module Torsion)
open import StemSeven.Cyclic120 using (module Chart)
open import StemThree.TwoPrimaryReadout using (multiply)
open import MarkedSeventh using (seventh-stem)
open import HigherStems.ScalarComposition using (degree; target-degree)
open import HigherStems.SuspendedDegree using (suspended-source-degree)
open import HopfKernel.Brunerie using (module Critical)
open import TodaDegreeSum using (F; G; H)
import TodaDegreeSum
import TodaCoset

read = Torsion.scale H (π'-comm 14 {A = S₊∙ 9}) 80

private
  module A = Critical 6
  module C = Chart 239 H (seventh-stem 0)
  module U = GroupStr (snd H)
  open IsGroupHom

  abstract
    triple : (x : fst H) → isInKer read (pos 3 ℤ[ H ]· x)
    triple x = sym (multiply H x 80 3) ∙ C.period x

    contract : {B : Group₀} (f : GroupHom B H) → isContr (fst B) →
      (x : fst B) → isInKer read (fst f x)
    contract f p x = cong (fst read) (cong (fst f) (isContr→isProp p x _)
      ∙ pres1 (snd f)) ∙ pres1 (snd read)

module At (f : F) (g : G) where
  open TodaDegreeSum.At f g
  private
    module X = TodaCoset.For (degree 8 3) f g
    module Y = TodaCoset.For f (degree 11 3) g
    module Z = TodaCoset.For f g (degree 14 3)

    abstract
      suspended : (x : fst A.G) → fst X.post (fst A.E x) ≡ pos 3 ℤ[ H ]· fst A.E x
      suspended = ST.elim (λ _ → ST.isSetPathImplicit) (λ t → target-degree t 3)

      left : (x : fst H) → isInKer read (fst X.post x)
      left x = T.rec (U.is-set _ _) (λ { (t , p) → cong (fst read)
        (cong (fst X.post) (sym p) ∙ suspended t ∙ cong (pos 3 ℤ[ H ]·_) p) ∙ triple x })
        (A.suspension-onto x)

      pre : (x : fst H) → fst Z.pre x ≡ pos 3 ℤ[ H ]· x
      pre = ST.elim (λ _ → ST.isSetPathImplicit) (suspended-source-degree 14 3)

      right : (x : fst H) → isInKer read (fst Z.pre x)
      right x = cong (fst read) (pre x) ∙ triple x

    module P = X.Read read (contract X.pre (fourth-stem 3)) left
    module Q = Y.Read read (contract Y.pre (fourth-stem 3)) (contract Y.post (fourth-stem 6))
    module S = Z.Read read right (contract Z.post (fourth-stem 6))

  abstract
    vanish : Law → L.Member U.1g → R.Member U.1g → (x : fst H) → M.Member x → isInKer read x
    vanish law l r x m = T.rec (U.is-set _ _) (λ { (a , b , c , e) →
      Q.independent (x , m) c ∙ cong (fst read) e ∙ pres· (snd read) (fst a) (fst b)
      ∙ cong₂ U._·_ (P.independent a (_ , l) ∙ pres1 (snd read))
        (S.independent b (_ , r) ∙ pres1 (snd read))
      ∙ U.·IdL _ }) (law l r)
