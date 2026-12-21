{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ElevenEtaShuffle where

-- Every value of ⟨2,120σ,η⟩ has nonzero left product with η.
-- Both brackets use exactly the same nullhomotopy in the middle.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.HITs.Sn using (S₊∙; sphereConnected)
open import Cubical.Homotopy.Connected using (isConnectedSubtr)
open import Cubical.Homotopy.Group.Base using (π'∘∙Hom; 1π')
open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInKer)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.Data.Empty as Empty
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.HITs.SetTruncation as ST using (∣_∣₂)
open import StableStems.Range using (module Stem)
open import LowProducts using (η)
open import HigherStems.ScalarComposition using (pinchMultiple-class)
open import HigherStems.HopfPrimary using (σ₂)
open import StemThree.TwoPrimaryReadout using (multiply)
open import HopfLiftDesuspension using (suspend-composite-at)
import NinthStemCandidate as N
import NineSpectrumShuffle
import TodaIndeterminacy
import MuProduct as M
import ElevenOrderEight
open IsGroupHom

module J = NineSpectrumShuffle.At N.left N.middle N.right (η 16)
module I = TodaIndeterminacy.Spheres N.left N.middle N.right
post = π'∘∙Hom 20 N.left

private
  E = suspMapπ'Hom {A = S₊∙ 11} 20
  G = Stem.G 8 2
  B = Stem.G 7 2
  h = compGroupHom (suspMapπ'Hom {A = S₊∙ 11} 17) (M.Right.by-η (S₊∙ 12) 16)
  a = ∣ σ₂ 2 ∣₂

  opaque
    last : ∣ N.right ∘∙ η 16 ∣₂ ≡ 1π' 20
    last = cong (fst h) (sym (pinchMultiple-class 17 8 (σ₂ 2)))
      ∙ homPresℤ· h a (pos 8)
      ∙ multiply G (fst h a) 4 2
      ∙ cong (pos 4 ℤ[ G ]·_) (M.Right.twice (S₊∙ 12) 16
        (fst (suspMapπ'Hom {A = S₊∙ 11} 17) a)) ∙ rUnitℤ· G (pos 4)

    commute : (v : fst M.Nine) → fst E (ST.map (_∘∙ η 17) v) ≡ fst M.right v
    commute = ST.elim (λ _ → ST.isSetPathImplicit) λ u →
      cong ∣_∣₂ (suspend-composite-at 19 20 u (η 17))

    detects : (p : J.L.Left) (q : J.R.Left) (r : J.R.Right) →
      ¬ isInKer post (J.R.value q r)
    detects p q r zero = M.detection ElevenOrderEight.nonzero (J.L.value p q)
      T.∣ (p , q) , sym (I.compare p q) ∣₁
      (sym (commute _) ∙ cong (fst E)
        (J.With.shuffle p q r (isConnectedSubtr 3 9 (sphereConnected 11))
          ∙ cong (GroupStr.inv (snd (Cubical.Homotopy.Group.Base.π'Gr 20 (S₊∙ 11)))) zero
          ∙ GroupTheory.inv1g (Cubical.Homotopy.Group.Base.π'Gr 20 (S₊∙ 11))) ∙ pres1 (snd E))

opaque
  inhabited : T.∥ Σ[ x ∈ J.R.Target ] J.R.InBracket x ∥₁
  inhabited = T.map2 (λ q r → J.R.value q r , T.∣ q , r , refl ∣₁)
    (Iso.fun ST.PathIdTrunc₀Iso N.right-zero) (Iso.fun ST.PathIdTrunc₀Iso last)

  nonzero : (x : J.R.Target) → J.R.InBracket x → ¬ isInKer post x
  nonzero x b z = T.rec2 Empty.isProp⊥ (λ { p (q , r , t) →
    detects p q r (cong (fst post) t ∙ z) }) (Iso.fun ST.PathIdTrunc₀Iso N.left-zero) b
