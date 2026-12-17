{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ThirdObstruction where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Fin.Base using (Fin)
import Cubical.Data.Empty as Empty
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'Gr)
open import Cubical.Algebra.Group.Morphisms
open import ThreeByThree using (Period)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemThree.TwoPrimaryReadout using (multiply)
open import PrimaryProjection using (Source)
open import ElevenStability using (Stable; stabilize)
open import ThirdAxes using (up)
import ElevenComplete as C
open IsGroupHom

open import Cubical.Data.Empty using (isProp⊥)
open import PrimaryImage using (E²)
open import EtaTop using (E₃)
open import BinaryJamesFour using (source; H)
open import FiveFibre using (James; Agreement)
import StableParity
import FourthJamesLive
import FiveJames

-- On π₁₆(S⁵) the James invariant factors through stabilization.
-- A generator of the stable 2-part cannot lift through S³, since
-- this would make the invariant vanish on every multiple of 63.
private
  module At (d : C.Candidate) (x : fst Source) (p : fst up x ≡ fst d)
            (h : James) (a : Agreement h) where
    module J = FourthJamesLive.On h a
    module B = StableParity.At d

    abstract
      scaled : (v : fst source) → Period 8 Stable (fst stabilize (pos 63 ℤ[ source ]· v))
      scaled v = cong (pos 8 ℤ[ Stable ]·_) (homPresℤ· stabilize v (pos 63))
        ∙ sym (multiply Stable (fst stabilize v) 8 63) ∙ C.period (fst stabilize v)

      zero : (y : fst source) → Period 8 Stable (fst stabilize y) → isInKer (H h) y
      zero y q = J.same y (pos (fst i) ℤ[ source ]· fst E² x)
          (sym (snd t) ∙ B.scale i
            ∙ cong (pos (fst i) ℤ[ Stable ]·_) (sym p)
            ∙ sym (homPresℤ· stabilize (fst E² x) (pos (fst i))))
        ∙ homPresℤ· (H h) (fst E² x) (pos (fst i))
        ∙ cong (pos (fst i) ℤ[ π'Gr 15 (S₊∙ 9) ]·_) (J.kills (fst E₃ x))
        ∙ rUnitℤ· (π'Gr 15 (S₊∙ 9)) (pos (fst i))
        where
        t : Σ[ j ∈ Fin 8 ] fst B.embed j ≡ fst stabilize y
        t = B.represents (fst stabilize y) q
        i : Fin 8
        i = fst t

      impossible : Empty.⊥
      impossible = T.rec isProp⊥ (λ { (v , nz) → nz (zero (pos 63 ℤ[ source ]· v) (scaled v)) }) J.live

abstract
  blocked : (d : C.Candidate) → ¬ isInIm up (fst d)
  blocked d = T.rec isProp⊥ λ { (x , p) → T.rec isProp⊥
    (λ { (h , a) → At.impossible d x p h a }) FiveJames.extension }
