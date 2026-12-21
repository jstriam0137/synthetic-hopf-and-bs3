{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TwelfthThirdTransfer where

-- Pull back a nullhomotopy in J₃ to the characteristic cone. One
-- doubling kills this kernel and another handles passage to ΩS⁵.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels using (isPropΠ)
open import Cubical.Foundations.Pointed
open import Cubical.Data.Int.Base using (pos)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; 1π')
open import Cubical.Algebra.Group.Morphisms using (isInKer)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StemThree.TwoPrimaryReadout using (multiply)
open import CellObstruction using (pointed; free)
import StemSeven.JamesReading as J
import StemSeven.JamesFiniteNull as N
import StemSeven.JamesFinite as F
import TwelfthThirdCone as K
import TwelfthThirdKernel as Kernel
open import TwelfthFiniteJames using (read; third; retract)

G = π'Gr 15 J.stage
i = π'∘∙Hom 15 N.include

private
  abstract
    pullback : (x : fst G) → isInKer i x → isInKer K.i x
    pullback = ST.elim (λ _ → isProp→isSet (isPropΠ (λ _ → ST.squash₂ _ _))) λ u q →
      pointed (K.incl ∘∙ u) (T.rec T.squash₁ (λ { (r , a) →
        T.map (λ { (z , p) → r z , funExt λ s → sym (a (fst u s)) ∙ cong r (funExt⁻ p s) })
          (free (N.include ∘∙ u) q) }) retract)

    agrees : (x : fst G) → fst third (fst i x) ≡ fst read x
    agrees = ST.elim (λ _ → ST.isSetPathImplicit) λ u → cong ST.∣_∣₂
      (sym (∘∙-assoc F.read-three N.include u) ∙ cong (_∘∙ u) N.read-agrees)

abstract
  two : (x : fst G) → isInKer i x → pos 2 ℤ[ G ]· x ≡ 1π' 16
  two x q = K.kernel x (pullback x q)

  four : (x : fst G) → isInKer read x → pos 4 ℤ[ G ]· x ≡ 1π' 16
  four x q = multiply G x 2 2 ∙ two _ (homPresℤ· i x (pos 2)
    ∙ Kernel.two (fst i x) (agrees x ∙ q))
