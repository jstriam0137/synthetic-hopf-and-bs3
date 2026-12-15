{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SevenLiftDeath where

-- The extra summand in the ninth diagonal is obtained by right
-- multiplication by η on its eighth-diagonal analogue. The same
-- double suspension kills both.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as T
open import Cubical.Homotopy.Group.Base using (π'; 1π')
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap; suspMapπ'Hom)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import HopfLiftDesuspension using (suspend-composite-at)
import StemSeven.EtaPre as Pre
import SevenDescent as Eight
open import SevenLiftClass using (η; a)

E₇ = suspMapπ'Hom {A = S₊∙ 7} 15
E₈ = suspMapπ'Hom {A = S₊∙ 8} 16
upper = compGroupHom E₇ E₈
right = Pre.With.At.by (η 13) (S₊∙ 9)

abstract
  from-extra : a ≡ T.map (_∘∙ η 12) Eight.extra
  from-extra = refl

  natural : (x : π' 15 (S₊∙ 7)) →
    fst upper (T.map (_∘∙ η 12) x) ≡ fst right (fst Eight.upper x)
  natural = T.elim (λ _ → T.isSetPathImplicit) λ f →
    cong T.∣_∣₂ (cong (suspMap 16) (suspend-composite-at 14 15 f (η 12))
      ∙ suspend-composite-at 15 16 (suspMap 14 f) (η 13))

  killed : fst E₈ (fst E₇ a) ≡ 1π' 18
  killed = cong (fst upper) from-extra ∙ natural Eight.extra
    ∙ cong (fst right) Eight.extra-killed ∙ IsGroupHom.pres1 (snd right)
