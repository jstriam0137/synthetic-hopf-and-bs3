{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StableStems.QuaternionicSquare where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Foundations.Pointed using (_→∙_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn.Base using (S₊; S₊∙)
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupEquiv)
open import Cubical.Algebra.Group.MorphismProperties using (GroupEquiv→GroupHom; invGroupEquiv)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StableStems.Range using (module Stem)
open import StableStems.JoinSquareGeometry using (module Square)
open import CayleyDicksonPointedProjection using (projection-pointed)

private
  module R = Stem 6
  module Transport (e : GroupEquiv (R.G 0) (R.G 3)) (f : S₊ 8 → S₊ 5) where
    self-join : S₊∙ 17 →∙ S₊∙ 11
    self-join = Square.pointed f

    y = ST.∣ self-join ∣₂
    down = GroupEquiv→GroupHom (invGroupEquiv e)
    abstract
      sixth-class : fst (R.G 0)
      sixth-class = invEq (fst e) y

      three-suspensions : fst (fst e) sixth-class ≡ y
      three-suspensions = secEq (fst e) y

      twice-sixth : pos 2 ℤ[ R.G 0 ]· sixth-class ≡ GroupStr.1g (snd (R.G 0))
      twice-sixth = sym (homPresℤ· down y (pos 2)) ∙ cong (fst down) (Square.twice f) ∙ IsGroupHom.pres1 (snd down)

open Transport (R.stabilize 3) (fst (suspMap 6 projection-pointed)) public
  using (self-join; sixth-class; three-suspensions; twice-sixth)
