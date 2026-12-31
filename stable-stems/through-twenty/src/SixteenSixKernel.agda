{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SixteenSixKernel where

-- E₆ loses no additional classes from S⁵ and all binary elements
-- of its kernel arise by postcomposition with the Whitehead square.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import SixteenSixTrace using (module W; attach)
import SixJames

private module SixteenSixDetect where
  -- H₆ detects the entire Whitehead image. Since one multiple of
  -- the Whitehead square has Hopf invariant two, any invisible input
  -- is an involution. Such an input is a multiple of 252 and the
  -- preceding factorization through η₁₁ applies.
  open import Cubical.Foundations.HLevels using (isPropΠ)
  open import Cubical.Homotopy.Group.Base using (π')
  open import Cubical.Algebra.Group.Morphisms using (isInKer; GroupEquiv)
  open import Cubical.Algebra.Group.MorphismProperties using (invGroupEquiv)
  open import SixHopfParity using (I₁₁; id₁₁; module L)
  open import SixteenSixExact using (A₆; Y; H)
  open import ElevenHighKernel using (E₁₀)
  open import ZetaDescent using (onto-ten)
  open import ElevenStability using (eleven)
  open import ChosenCharts using (C)
  open import StemSeven.Cyclic120 using (module Chart)
  open import ThreeByThree using (Period)
  import ElevenComplete
  import StemSeven.EtaPre as Pre
  import SixteenSixDouble as D
  import SixteenSixHalf as K
  open S using (∣_∣₂)

  private
    module Involution (e : GroupEquiv (C 504) Y) where
      abstract
        dies : (y : fst Y) → Period 2 Y y → isInKer attach y
        dies y t = let z , r = Chart.divide 503 Y e 1 252 refl y t in
          cong (fst attach) (sym r) ∙ homPresℤ· attach z (pos 252) ∙ K.half W.w z

  module At (h : SixJames.James) (p : SixJames.Agreement h) where
    private
      module With (w : S₊∙ 11 →∙ S₊∙ 6) (q : fst (L.H h 9) ∣ w ∣₂ ≡ pos 2 ℤ[ I₁₁ ]· id₁₁) where
        module P = D.On.With h p w q
        Test : fst Y → Type₀
        Test y = isInKer (H h) (fst attach y) → Period 2 Y y
        abstract
          suspended : (v : π' 21 (S₊∙ 10)) → Test (fst E₁₀ v)
          suspended = S.elim (λ _ → isProp→isSet (isPropΠ λ _ → S.squash₂ _ _))
            λ v t → let f = Pre.With.At.by v (S₊∙ 6) in
            T.rec (S.squash₂ _ _) (λ { (n , r) → sym (P.full (fst E₁₀ ∣ v ∣₂))
              ∙ cong (fst (H h)) (cong (fst f) (sym r) ∙ homPresℤ· f W.square n)
              ∙ homPresℤ· (H h) (fst attach (fst E₁₀ ∣ v ∣₂)) n
              ∙ cong (n ℤ[ Y ]·_) t ∙ rUnitℤ· Y n })
              (W.kernel→multiple ∣ w ∣₂ (D.Section.zero w))

          torsion : (y : fst Y) → Test y
          torsion y = T.rec (isPropΠ λ _ → S.squash₂ _ _)
            (λ { (v , t) → subst Test t (suspended v) }) (onto-ten y)

    abstract
      detects : (y : fst Y) → isInKer (H h) (fst attach y) → isInKer attach y
      detects y r = T.rec2 (S.squash₂ _ _)
        (λ a e → Involution.dies e y (With.torsion (fst a) (snd a) y r))
        (D.On.exists h p) (ElevenComplete.Along.cyclic (invGroupEquiv eleven))

open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms
open import SixteenSixExact using (A₅; A₆; Y; H; E₅)
open import SixteenSixDouble using (E₆)
open import SixteenSixExponent using (Previous; c; exponent; Up)
open import SevenRestriction using (encode; u; letter; one)
open import ThreeByThree using (send; Period)
open import StemSeven.TorsionTransfer using (inverse)
import SixBinaryHalves
import DivisibleKernelImage
import SixteenSixTrace

import JamesCupLift
open IsGroupHom

private
  module A = GroupStr (snd A₆)
  module Cup = JamesCupLift.At 4

module At (exp : Previous) where
  private
    module On (h : Cup.James) (p : Cup.Agreement encode u h) where
      module J = SixteenSixTrace.At h p
      module X = DivisibleKernelImage.At c J.include (SixBinaryHalves.On.divide h p) 63 3 (exponent exp)
      abstract
        image : (x : fst A₆) → isInKer E₆ x → isInIm attach (pos 63 ℤ[ A₆ ]· x)
        image x t = X.image attach x (J.trace x t)

  abstract
    image : (x : fst A₆) → isInKer E₆ x → isInIm attach (pos 63 ℤ[ A₆ ]· x)
    image x t = T.rec T.squash₁ (λ a → On.image (fst a) (snd a) x t) (Cup.extension encode one u letter)

    bound : (h : SixJames.James) → SixJames.Agreement h →
      (x : fst A₆) → isInKer E₆ x → isInKer (H h) x → Period 63 A₆ x
    bound h p x e r = T.rec (S.squash₂ _ _) (λ { (v , t) → sym t
      ∙ SixteenSixDetect.At.detects h p v (cong (fst (H h)) t
         ∙ homPresℤ· (H h) x (pos 63) ∙ cong (pos 63 ℤ[ Y ]·_) r ∙ rUnitℤ· Y (pos 63)) })
      (image x e)

    descend : (x : fst A₅) → isInKer Up x → isInKer E₅ x
    descend x e = T.rec (S.squash₂ _ _) (λ { (h , p) →
      sym (snd (inverse 2 63 1 31 refl) A₆ (fst E₅ x) (send {n = 2} E₅ x (exp x)))
      ∙ A.·IdR _ ∙ bound h p (fst E₅ x) e (SixteenSixExact.On.annihilate h p x) }) SixJames.extension

    mono : isInjective E₅ → isInjective Up
    mono i x p = i x (descend x p)
