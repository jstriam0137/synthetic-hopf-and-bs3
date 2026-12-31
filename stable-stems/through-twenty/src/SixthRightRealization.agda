{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module SixthRightRealization where

-- Adjunction at both ends of the James reading cancels the two
-- signs in the suspension law for Toda brackets.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.HITs.Susp using (suspFun∙)
open import Cubical.HITs.SetTruncation as S using (∣_∣₂)
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Group.Base using (π'Gr)
open import Cubical.Homotopy.Group.SuspensionMap using (botᵣ)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import SixthRimBase using (module M)
open import SixthStageGenerator using (module R; G)
open import SixthStageBottom using (Z)
open import SixthRightBasis using (a; b)
open import HigherStems.ScalarComposition using (degree)
open import HigherStems.SuspendedDegree using (ordinary-degree-class)
open import ThirdStageRaise using (step)
open import BetaOne using (α₁)
import AdditiveAdjunction
import HigherStems.Toda as Toda
import HigherStems.TodaNaturality as Natural
import TodaLoopAdjunction
import TodaAdjunction

module J = AdditiveAdjunction.On.At M.stage
Input = S₊∙ 20 →∙ M.stage
First = S₊∙ 21 →∙ S₊∙ 7
W = π'Gr 22 (Ω M.stage)
up = Iso.inv (fst (J.adj 22))
module Bracket (f : First) = Toda.Bracket f (α₁ 16) (degree 23 3)

module At (x : Input) where
  f = J.down 18 x
  g = M.read ∘∙ x
  first = botᵣ {A = S₊∙ 6} 20 g
  module U = Toda.Bracket f a b
  private
    module A = TodaLoopAdjunction.On M.stage f a b x (α₁ 15) (degree 22 3)
    module B = Natural.Post M.read x (α₁ 15) (degree 22 3)
    module C = TodaAdjunction.On (S₊∙ 6) g (α₁ 15) (degree 22 3) first (α₁ 16) (degree 23 3)
    module V = GroupStr (snd G)
    module Y = GroupStr (snd Z)
    open IsGroupHom

  abstract
    send : (w : fst W) → U.Member w → Bracket.Member first (fst R.realize (up w))
    send w h = subst (Bracket.Member first)
      (cong V.inv (presinv (snd R.realize) (up w)) ∙ GroupTheory.invInv G (fst R.realize (up w)))
      (C.send refl (step 15) (ordinary-degree-class 22 3) _ (B.member (Y.inv (up w))
        (A.send (Iso.ret (fst (J.adj 18)) ∣ x ∣₂) (step 14) (ordinary-degree-class 21 3) w h)))
