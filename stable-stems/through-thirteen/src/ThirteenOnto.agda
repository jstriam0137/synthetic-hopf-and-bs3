{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module ThirteenOnto where

-- The lower James invariant has only one possible nonzero binary
-- value. Its marked lift dies upon stabilization. This removes
-- the last binary contribution to the bottom cell of Cν.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Group.Base using (π'Gr)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInKer; isSurjective)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open IsGroupHom

open import Cubical.Data.Sum.Base using (inl; inr)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import StemSeven.RimRunJames using (extension)
open import StemThree.TwoPrimaryReadout using (multiply)
open import ThreeByThree using (Period)
open import BinaryExponent using (coprime)
open import CircleStableImage using (G)
open import CircleFourth using (low; project; compare)
open import NuConeExact using (Cone; bottom)
open import ThirteenJames using (Stable)
open import ThirteenImage using (ν-action)
open import ThirteenCollapse using () renaming (module S to Exact)
import JamesTest
import ThirteenJamesKernel
import JamesSixteenDescent
import JamesMuLift as Wit
import MuClassification as M
import JamesSurjectivity
import CircleJointPeriod
import ElevenLowExponent

private
  module X = GroupStr (snd G)
  module Z = GroupStr (snd Cone)
  A = π'Gr 15 (S₊∙ 5)
  module Y = GroupStr (snd A)
  module At (h : JamesTest.James) (p : JamesTest.Agreement h) (c : M.Candidate) where
    module J = ThirteenJamesKernel.At h p
    module L = JamesSixteenDescent.At h p

    abstract
      killed : isInKer J.d (Wit.q c)
      killed = T.rec (S.squash₂ _ _) (λ { (v , t , _) →
        cong (fst J.d) (sym t) ∙ J.exact v }) (Wit.At.realize h p c)

      remove : (x : fst G) → fst J.H x ≡ Wit.q c → isInKer low x
      remove x t = T.rec (Z.is-set _ _) (λ { (v , r , k) →
        let z = cong (fst bottom) k ∙ pres1 (snd bottom)
        in sym (Z.·IdR _)
        ∙ cong (fst low x Z.·_) (sym (presinv (snd low) v ∙ cong Z.inv z ∙ GroupTheory.inv1g Cone))
        ∙ sym (pres· (snd low) x (X.inv v))
        ∙ L.vanishes (x X.· X.inv v) (pres· (snd J.H) x (X.inv v)
          ∙ cong₂ Y._·_ t (presinv (snd J.H) v ∙ cong Y.inv r) ∙ Y.·InvR _) })
        (Wit.At.realize h p c)

      binary : (x : fst G) → Period 8 A (fst J.H x) → isInKer low x
      binary x t = T.rec (Z.is-set _ _) (λ { (inl z) → L.vanishes x z ; (inr r) → remove x r })
        (J.cover (Wit.q c) killed (Wit.twice c) (Wit.live c) _ t (J.exact x))

      integral : (x : fst G) → isInKer low x
      integral x = coprime Cone 31 7 _ (sym (homPresℤ· low x (pos 63))
        ∙ binary (pos 63 ℤ[ G ]· x) (cong (pos 8 ℤ[ A ]·_) (homPresℤ· J.H x (pos 63))
          ∙ sym (multiply A (fst J.H x) 8 63) ∙ ElevenLowExponent.five _)) (CircleJointPeriod.low x)

abstract
  three : (x : fst G) → isInKer low x
  three x = T.rec2 (Z.is-set _ _) (λ { (h , p) c → At.integral h p c x }) extension M.exists

  vanishes : (x : fst Stable) → isInKer bottom x
  vanishes x = T.rec (Z.is-set _ _) (λ { (v , t) → cong (fst bottom) (sym t)
    ∙ compare v ∙ three (project v) }) (JamesSurjectivity.onto x)

  onto : isSurjective ν-action
  onto x = transport (Exact.exact x) (vanishes x)
