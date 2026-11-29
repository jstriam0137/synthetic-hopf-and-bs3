{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}

module SyntheticGeometry.Octahedral.GlobalChambers where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Data.Bool using (Bool)
open import Cubical.Data.Sigma
import Cubical.HITs.PropositionalTruncation as PT
import SyntheticGeometry.Cellular.FlagPresentation as F
import SyntheticGeometry.Cellular.MarkedDual as MD
import SyntheticGeometry.Cellular.ChamberSlides as Slides
import SyntheticGeometry.Cellular.ClosedIncidence as Closed
import SyntheticGeometry.Octahedral.NumericPresentation as N
import SyntheticGeometry.Octahedral.ChamberDual as D
import SyntheticGeometry.Octahedral.ChamberIncidences as Numeric
import SyntheticGeometry.BS3.Octahedral.RotationCoordinates as C
import SyntheticGeometry.BS3.Octahedral.ChamberSigns as Sign
open import SyntheticGeometry.BS3.Octahedral.RotationDegreeCoordinates

module Family = MD.Family C.Base Presentation Sign.positive

numeric-side : D.side ≡ MD.side-at N.presentation
numeric-side = funExt λ f → funExt λ { Slides.first → refl ; Slides.last → refl ; Slides.long → refl }

numeric-closed : Closed.Closed (MD.side-at N.presentation) D.positive
numeric-closed = subst (λ side → Closed.Closed side D.positive) numeric-side Numeric.numeric

value-transport : {P Q : F.Presentation ℓ-zero} (p : P ≡ Q)
  (s : F.Presentation.Triangle P → Bool) (f : F.Presentation.Triangle P)
  → subst (λ P → F.Presentation.Triangle P → Bool) p s
      (subst F.Presentation.Triangle p f) ≡ s f
value-transport p s f = sym (λ i → subst-filler (λ P → F.Presentation.Triangle P → Bool) p s i
  (subst-filler F.Presentation.Triangle p f i))

sign-transport : subst (λ P → F.Presentation.Triangle P → Bool) number-path D.positive
  ≡ Sign.positive C.origin
sign-transport = funExt λ f → cong transported (sym (secEq frame-equiv f))
  ∙ value-transport number-path D.positive (invEq frame-equiv f)
  ∙ sym (Sign.numeric-beta (invEq frame-equiv f))
  ∙ cong (Sign.positive C.origin) (secEq frame-equiv f)
  where transported = subst (λ P → F.Presentation.Triangle P → Bool) number-path D.positive

abstract
  closed-origin : Closed.Closed (MD.side-at (Presentation C.origin)) (Sign.positive C.origin)
  closed-origin = subst (Closed.Closed (MD.side-at (Presentation C.origin))) sign-transport
    (Closed.transport-closed number-path D.positive numeric-closed)
  all-edges : (T : C.Base) → Closed.Closed (MD.side-at (Presentation T)) (Sign.positive T)
  all-edges T = PT.rec (isPropΠ λ _ → PT.squash₁)
    (λ p → subst (λ T → Closed.Closed (MD.side-at (Presentation T)) (Sign.positive T)) p closed-origin)
    (C.T.path-from-origin T)

Connected : (P : F.Presentation ℓ-zero) → (F.Presentation.Triangle P → Bool) → Type₀
Connected P s = (u v : F.Presentation.Triangle P) → PT.∥ S.Walk u v ∥₁
  where module S = Slides.Shape (MD.side-at P) s

numeric-connected : Connected N.presentation D.positive
numeric-connected = subst (λ side → (u v : N.Triangle)
  → PT.∥ Slides.Shape.Walk side D.positive u v ∥₁) numeric-side D.connected
transport-connected : {P Q : F.Presentation ℓ-zero} (p : P ≡ Q)
  (s : F.Presentation.Triangle P → Bool) → Connected P s
  → Connected Q (subst (λ P → F.Presentation.Triangle P → Bool) p s)
transport-connected {P = P} p = J (λ Q p → (s : F.Presentation.Triangle P → Bool) → Connected P s
  → Connected Q (subst (λ P → F.Presentation.Triangle P → Bool) p s))
  (λ s c → subst (Connected P)
    (sym (substRefl {B = λ P → F.Presentation.Triangle P → Bool} {x = P} s)) c) p

abstract
  connected-origin : Connected (Presentation C.origin) (Sign.positive C.origin)
  connected-origin = subst (Connected (Presentation C.origin)) sign-transport
    (transport-connected number-path D.positive numeric-connected)
  local-connected : (T : C.Base) → Connected (Presentation T) (Sign.positive T)
  local-connected T = PT.rec (isPropΠ2 λ _ _ → PT.squash₁)
    (λ p → subst (λ T → Connected (Presentation T) (Sign.positive T)) p connected-origin)
    (C.T.path-from-origin T)
