{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ElevenEtaRaise where

-- Raise the quaternionic projection of the unstable Toda value
-- to ⟨2,120σ,η⟩. The suspension sign disappears already on S⁹.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.HITs.SetTruncation as ST using (∣_∣₂)
open import Cubical.Homotopy.Group.Base using (π')
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import LowProducts using (η)
open import HigherStems.ScalarComposition using (degree)
open import HigherStems.SuspendedDegree using (ordinary-degree-class)
open import SuspensionComposition using (iterate; raise)
open import StableStems.Range using (module Stem)
open import ElevenEtaShuffle using (module J)
import HigherStems.Toda as Toda
import StemSeven.EtaPre as P
import TodaPairRaise
import TodaSuspension
import TodaIndeterminacy
import NinthStemCandidate as N
import NineKernel as K
open IsGroupHom

up = iterate 15 6 5

private
  module A = GroupStr (snd K.A₉)
  module B = GroupStr (snd (Stem.G 9 1))
  upper = iterate 17 8 3

  abstract
    sign : (x : π' 16 (S₊∙ 7)) → B.inv (fst up x) ≡ fst up x
    sign x = let y = fst (iterate 15 6 2) x in
      sym (presinv (snd upper) y)
      ∙ cong (fst upper) (sym (GroupTheory.invUniqueL K.A₉ {y} {y}
        (cong (y A.·_) (sym (A.·IdR y)) ∙ K.two y)))

module At (a : S₊∙ 14 →∙ S₊∙ 7) where
  private
    a₁ = raise 13 6 1 a
    a₂ = raise 13 6 2 a
    a₃ = raise 13 6 3 a
    a₄ = raise 13 6 4 a
    module L = TodaPairRaise.Twice (degree 6 2) a (η 11)
      (degree 7 2) a₁ (η 12) (degree 8 2) a₂ (η 13)
    module M = TodaPairRaise.Twice (degree 8 2) a₂ (η 13)
      (degree 9 2) a₃ (η 14) (degree 10 2) a₄ (η 15)
    module R = TodaSuspension.Between (degree 10 2) a₄ (η 15)
    module I = TodaIndeterminacy.Spheres N.middle N.right (η 16)

  abstract
    send : fst (iterate 13 6 5) ∣ a ∣₂ ≡ ∣ N.right ∣₂ →
      (x : π' 16 (S₊∙ 7)) → Toda.Bracket.Member (degree 6 2) a (η 11) x →
      J.R.InBracket (fst up x)
    send p x t = transport (sym (I.agree _)) (subst I.K.Member (sign x)
      (R.member-at N.middle N.right (η 16) (ordinary-degree-class 10 2)
        (cong ∣_∣₂ (P.With.to-normal a₄) ∙ p)
        (cong ∣_∣₂ (P.With.to-normal (η 15))) _
        (M.send (ordinary-degree-class 8 2) (cong ∣_∣₂ (P.With.to-normal a₂))
          (cong ∣_∣₂ (P.With.to-normal (η 13)))
          (ordinary-degree-class 9 2) (cong ∣_∣₂ (P.With.to-normal a₃))
          (cong ∣_∣₂ (P.With.to-normal (η 14))) _
          (L.send (ordinary-degree-class 6 2) (cong ∣_∣₂ (P.With.to-normal a))
            (cong ∣_∣₂ (P.With.to-normal (η 11)))
            (ordinary-degree-class 7 2) (cong ∣_∣₂ (P.With.to-normal a₁))
            (cong ∣_∣₂ (P.With.to-normal (η 12))) x t))))
