{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module FourteenCubicPeriods where

-- The two generators covering I₃ both have period three, including
-- every possible choice in the marked bracket. Only the periods of
-- α₁ and the fourth-stem calculation enter the shuffle.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn using (S₊∙; sphereConnected)
open import Cubical.HITs.SetTruncation as ST using (∣_∣₂)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Connected using (isConnectedSubtr)
open import Cubical.Homotopy.Group.Base using (π'∘∙Hom; 1π')
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import StableStems.Range using (module Stem)
open import HigherStems.ScalarComposition using (degree; pinchMultiple-class)
open import StableStems.Vanishing using (fourth-stem)
open import StemSeven.Cyclic120 using (module Chart)
open import ThreeByThree using (Period)
open import FourteenCircleImage using (Stable)
open import FourteenCubicLetters using (α; d; G; Marked; product)
open import BetaOne using (three)
import CubicMarked
import NineSpectrumShuffle
import MooreIncidence as M
import StemSeven.EtaPre as Pre
import TodaIndeterminacy
open IsGroupHom

private
  module A = GroupStr (snd Stable)
  module Z = Chart 503 (Stem.G 11 6) (CubicMarked.Integral.stable 6)
  a = degree 15 3
  low = π'∘∙Hom 29 a

  abstract
    kill : ∣ a ∘∙ α ∣₂ ≡ 1π' 19
    kill = M.Action.scale 14 17 (11 , refl) {3} a
      (pos 3 , refl , sym (pinchMultiple-class 15 3 (idfun∙ _))) ∣ α ∣₂ ∙ three 11

    scale : (x : fst Stable) → fst low x ≡ pos 3 ℤ[ Stable ]· x
    scale = M.Action.scale 14 28 (0 , refl) {3} a
      (pos 3 , refl , sym (pinchMultiple-class 15 3 (idfun∙ _)))

    post : (x : fst (Stem.G 11 6)) → fst low (fst (π'∘∙Hom 29 α) x) ≡ A.1g
    post = ST.elim (λ _ → ST.isSetPathImplicit) λ u →
      cong ∣_∣₂ (sym (∘∙-assoc a α u)) ∙ cong (ST.map (_∘∙ u)) kill
      ∙ cong ∣_∣₂ (constantPointed≡ _ refl)

  module For (b : G) where
    module S = NineSpectrumShuffle.At a α d b
    module B = TodaIndeterminacy.Spheres α d b
    pre = Pre.With.At.by b (S₊∙ 16)
    abstract
      compute : (p : S.L.Left) (q : S.R.Left) (r : S.R.Right) →
        Period 3 Stable (S.R.value q r)
      compute p q r = sym (scale _) ∙ sym (GroupTheory.invInv Stable _)
        ∙ cong A.inv (sym (S.With.shuffle p q r (isConnectedSubtr 3 14 (sphereConnected 16)))
          ∙ cong (fst pre) (isContr→isProp (fourth-stem 10) (S.L.value p q) (1π' 20))
          ∙ pres1 (snd pre)) ∙ GroupTheory.inv1g Stable

      every : (x : fst Stable) → B.K.Member x → Period 3 Stable x
      every x m = T.rec2 (A.is-set _ _) (λ { p (q , r , e) →
        cong (pos 3 ℤ[ Stable ]·_) (sym e) ∙ compute p q r })
        (Iso.fun ST.PathIdTrunc₀Iso kill) (transport (sym (B.agree x)) m)

abstract
  first : Period 3 Stable product
  first = sym (scale product) ∙ post Z.generator

  second : (x : fst Stable) → Marked x → Period 3 Stable x
  second x = T.rec (A.is-set _ _) λ { (b , _ , m) → For.every b x m }
