{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module EighteenLeftProduct where

-- The shuffle reduces α₁(5)α₄(8) to a multiple of 3E⁷ζ₅
-- precomposed into a class of π₁₂(S⁵). On this suspension both
-- variables are additive. Their periods of 9 and 30 finish the proof.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.HLevels using (isPropΠ)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn using (S₊∙; sphereConnected)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.HITs.SetTruncation as S using (∣_∣₂)
open import Cubical.Homotopy.Connected using (isConnectedSubtr)
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; 1π')
open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInKer)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StemSeven.TorsionTransfer using (inverse)
open import StemSeven.Cyclic120 using (module Chart)
open import StemThree.TwoPrimaryReadout using (multiply)
open import ThreeByThree using (send; Period)
open import UnstableClient using (twelve-five)
open import HigherStems.ScalarComposition using (degree)
open import SuspensionComposition using (iterate)
open import ThirdProjectedBracket using (W; Last)
open import AlphaFourRise using (G₈; module At)
open import BetaOne as B using (α₁)
import StemSeven.EtaPre as Pre
import NineSpectrumShuffle
import TodaIndeterminacy
import BetaFive
open IsGroupHom

X = π'Gr 22 (S₊∙ 5)
U = π'Gr 11 (S₊∙ 5)
V = π'Gr 21 (S₊∙ 11)
E = suspMapπ'Hom {A = S₊∙ 11} 21
E⁶ = iterate 15 4 6
post = π'∘∙Hom 22 (α₁ 0)

private
  module A = GroupStr (snd X)
  module H = GroupTheory X using (invInv)
  abstract
    short : (x : fst X) → Period 9 X x → Period 30 X x → Period 3 X x
    short x nine thirty = cong (pos 3 ℤ[ X ]·_)
      (sym (snd (inverse 9 10 1 1 refl) X x nine) ∙ A.·IdR _)
      ∙ sym (multiply X x 3 10) ∙ thirty

    bound : (f : S₊∙ 12 →∙ S₊∙ 5) (v : fst V) →
      Period 30 X (fst (π'∘∙Hom 22 f) (fst E v))
    bound f = S.elim (λ _ → S.isSetPathImplicit) λ u →
      send {n = 30} (Pre.With.At.by u (S₊∙ 5)) ∣ f ∣₂ (Chart.period 29 _ twelve-five _)

module From (z : fst W) (w : Last) (t : ∣ w ∣₂ ≡ pos 3 ℤ[ W ]· z) (p : Period 9 W z) where
  open At w using (k; module Eight)
  pre = Pre.With.At.by k (S₊∙ 5)
  private
    module M = NineSpectrumShuffle.At (α₁ 0) (α₁ 3) (degree 10 3) k using (module L; module With)
    module R = TodaIndeterminacy.Spheres (α₁ 3) (degree 10 3) k using (agree)
    v = fst E⁶ z
    abstract
      triple : ∣ k ∣₂ ≡ pos 3 ℤ[ V ]· v
      triple = cong (fst E⁶) t ∙ homPresℤ· E⁶ z (pos 3)

      vanish : (u : fst U) → isInKer pre u
      vanish = S.elim (λ _ → S.isSetPathImplicit) λ f → let h = π'∘∙Hom 22 f in
        cong (fst h) (cong (fst E) triple ∙ homPresℤ· E v (pos 3))
          ∙ homPresℤ· h (fst E v) (pos 3)
          ∙ short _ (send {n = 9} h _ (send {n = 9} E _ (send {n = 9} E⁶ z p))) (bound f v)

  abstract
    zero : (x : fst G₈) → Eight.Member (GroupStr.inv (snd G₈) x) → isInKer post x
    zero x m = T.rec2 (S.squash₂ _ _) (λ { a (b , c , e) →
      sym (M.With.shuffle a b c (isConnectedSubtr 3 3 (sphereConnected 5))
        ∙ cong A.inv (cong (fst post) e ∙ presinv (snd post) x) ∙ H.invInv _)
      ∙ vanish (M.L.value a b) }) (Iso.fun S.PathIdTrunc₀Iso BetaFive.left-zero)
      (transport (sym (R.agree _)) m)
