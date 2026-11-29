{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Selected.BasedGaugeWordUnits where

-- The literal three-phase pole calculations at a constant complete
-- based-edge reader. The projection includes every Sigma transport.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Sigma
open import Cubical.Data.Unit using (Unit; tt)
open import SyntheticGeometry.BS3.Selected.PointSaturation
import SyntheticGeometry.BS3.Selected.BasedPathGauge as Gauge

module Word {ℓ : Level} {A : Type ℓ} (base : A) where
  c : refl {x = base} ≡ refl ∙ refl
  c = congFunct (λ (_ : Unit) → base) (refl {x = tt}) refl

  out-reading : refl {x = base} ≡ refl
  out-reading = c ∙ cong (refl ∙_) (c ∙ sym (rUnit refl))
    ∙ sym (rUnit refl)
  inc-reading : refl {x = base} ≡ refl ∙ refl
  inc-reading = c ∙ cong (refl ∙_) (c ∙ sym (rUnit refl))

  outgoing : refl {x = base} ≡ refl
  outgoing = (c ∙ cong (refl ∙_) out-reading) ∙ sym (rUnit refl)
  incoming : refl {x = base} ≡ refl
  incoming = (c ∙ cong (refl ∙_) inc-reading)
    ∙ cong (refl ∙_) (sym (rUnit refl)) ∙ sym (rUnit refl)

module Projection {ℓ : Level} {A : Type ℓ} (base : A) where
  module G = Gauge.Construction base

  private
    out-left out-right inc-left inc-right : I → I → I → A
    out-left r i j = saturatePointValue base base base r
      (cong (cong fst) (Word.outgoing G.centre) i j)
    out-right r i j = saturatePointValue base base base r
      (Word.outgoing base i j)
    inc-left r i j = saturatePointValue base base base r
      (cong (cong fst) (Word.incoming G.centre) i j)
    inc-right r i j = saturatePointValue base base base r
      (Word.incoming base i j)

  outgoing : cong (cong fst) (Word.outgoing G.centre) ≡ Word.outgoing base
  outgoing h i j = hcomp (λ r → λ
    { (h = i0) → out-left r i j
    ; (h = i1) → out-right r i j
    ; (i = i0) → out-left r i0 j
    ; (i = i1) → out-left r i1 j
    ; (j = i0) → base
    ; (j = i1) → base
    }) base

  incoming : cong (cong fst) (Word.incoming G.centre) ≡ Word.incoming base
  incoming h i j = hcomp (λ r → λ
    { (h = i0) → inc-left r i j
    ; (h = i1) → inc-right r i j
    ; (i = i0) → inc-left r i0 j
    ; (i = i1) → inc-left r i1 j
    ; (j = i0) → base
    ; (j = i1) → base
    }) base
