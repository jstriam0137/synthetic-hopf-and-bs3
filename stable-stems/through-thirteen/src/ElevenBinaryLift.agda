{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ElevenBinaryLift where

-- Normalize the binary mark without enumerating π₁₆(S⁵). The inverse
-- of an odd residue modulo eight is the residue itself. In particular
-- a nullhomotopy of the quadratic composite gives a sphere map whose
-- stabilization is the unique binary Toda value.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Fin.Base using (Fin; fone)
open import Cubical.Data.Unit using (tt)
import Cubical.Data.Empty as Empty
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Foundations.Pointed using (_→∙_)
open import Cubical.HITs.SetTruncation using (∣_∣₂)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StemThree.TwoPrimaryReadout using (multiply)
open import ThreeByThree using (send; Period)
open import EleventhDescent using (A)
open import ElevenCanonicalTwo using (candidate; d)
open import ElevenStability using (Stable; stabilize)
open import ElevenLowChoices using (FiveChoice; module Higher)
open import ElevenLowExponent using (five)
open import ElevenResidue using (zero; exact-five)
open import OctonionicInvolution using (module Power)
import ElevenQuadratic as Q
import ElevenAttaching as T
import StableParity
import SixthChoice

private
  module P = StableParity.At candidate
  C = ℤGroup/ 8

  odd : (i : Fin 8) → ¬ Period 4 C i → pos (fst i) ℤ[ C ]· i ≡ fone
  odd (0 , _) p = Empty.rec (p refl)
  odd (1 , _) p = refl
  odd (2 , _) p = Empty.rec (p refl)
  odd (3 , _) p = refl
  odd (4 , _) p = Empty.rec (p refl)
  odd (5 , _) p = refl
  odd (6 , _) p = Empty.rec (p refl)
  odd (7 , _) p = refl
  odd (8 , ())

module From (x : fst A) (test : ¬ Period 252 A x) where
  z : fst A
  z = pos 63 ℤ[ A ]· x
  private
    t : fst Stable
    t = fst stabilize z

    opaque
      eight : Period 8 Stable t
      eight = send {n = 8} stabilize z (sym (multiply A x 8 63) ∙ five x)

      free : ¬ Period 4 Stable t
      free p = test (multiply A x 84 3 ∙ exact-five (pos 3 ℤ[ A ]· x)
        (zero (fst stabilize (pos 3 ℤ[ A ]· x))
          (cong (pos 84 ℤ[ Stable ]·_) (homPresℤ· stabilize x (pos 3))
            ∙ sym (multiply Stable (fst stabilize x) 84 3)
            ∙ multiply Stable (fst stabilize x) 4 63
            ∙ cong (pos 4 ℤ[ Stable ]·_) (sym (homPresℤ· stabilize x (pos 63))) ∙ p)))

  i : Fin 8
  i = fst (P.represents t eight)

  opaque
    self-inverse : pos (fst i) ℤ[ C ]· i ≡ fone
    self-inverse = odd i λ p → free (cong (pos 4 ℤ[ Stable ]·_)
      (sym (snd (P.represents t eight))) ∙ send {n = 4} P.embed i p)

    normalized : fst stabilize (pos (fst i) ℤ[ A ]· z) ≡ d
    normalized = homPresℤ· stabilize z (pos (fst i))
      ∙ cong (pos (fst i) ℤ[ Stable ]·_) (sym (snd (P.represents t eight)))
      ∙ sym (homPresℤ· P.embed i (pos (fst i))) ∙ cong (fst P.embed) self-inverse ∙ P.B.mark

  choice : FiveChoice
  choice = pos (fst i) ℤ[ A ]· z , normalized

module With (p : Q.Null) where
  module N = From (Q.With.x p) (Q.With.full-order-at-two p)
  private
    y = Q.With.representative p

  representative : S₊∙ 16 →∙ S₊∙ 5
  representative = Power.times (Power.times y 63) (fst N.i)

  opaque
    reads : ∣ representative ∣₂ ≡ fst N.choice
    reads = Power.reads (Power.times y 63) (fst N.i)
      ∙ cong (pos (fst N.i) ℤ[ A ]·_) (Power.reads y 63)

    stable : fst stabilize ∣ representative ∣₂ ≡ d
    stable = cong (fst stabilize) reads ∙ N.normalized

  module Together (r : T.Null) where
    module H = Higher (T.With.root r) N.choice
    five-chart = H.five
    six-chart = H.six SixthChoice.choice
