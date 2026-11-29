{-# OPTIONS --safe --cubical --guardedness #-}

module SyntheticGeometry.Cellular.ClosedIncidence where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool using (Bool)
open import Cubical.Data.Sigma
import Cubical.HITs.PropositionalTruncation as PT
import SyntheticGeometry.Cellular.ChamberSlides as S
import SyntheticGeometry.Cellular.FlagPresentation as F
import SyntheticGeometry.Cellular.MarkedDual as MD

private
  variable ℓF ℓE ℓI ℓCell : Level

Closed : {Faces : Type ℓF} {Edges : Type ℓE} (side : Faces → S.Slot → Edges)
  (positive : Faces → Bool) → Type (ℓ-max ℓF ℓE)
Closed {Faces = Faces} side positive = (e : _) → PT.∥ Σ[ u ∈ Faces ] Σ[ v ∈ Faces ]
  Σ[ p ∈ Shape.Pair u v ] Shape.shared p ≡ e ∥₁
  where module Shape = S.Shape side positive

transport-closed : {P Q : F.Presentation ℓCell} (p : P ≡ Q)
  (s : F.Presentation.Triangle P → Bool)
  → Closed (MD.side-at P) s
  → Closed (MD.side-at Q) (subst (λ R → F.Presentation.Triangle R → Bool) p s)
transport-closed {P = P} p = J (λ Q p → (s : F.Presentation.Triangle P → Bool)
  → Closed (MD.side-at P) s
  → Closed (MD.side-at Q) (subst (λ R → F.Presentation.Triangle R → Bool) p s))
  (λ s c → subst (Closed (MD.side-at P)) (sym (substRefl {B = λ R → F.Presentation.Triangle R → Bool} {x = P} s)) c) p

module Family (I : Type ℓI) (presentation : I → F.Presentation ℓCell)
  (positive : (t : I) → F.Presentation.Triangle (presentation t) → Bool) where
  module Dual = MD.Family I presentation positive
  global : ((t : I) → Closed (MD.side-at (presentation t)) (positive t))
    → Closed Dual.side Dual.sign
  global local (t , e) = PT.map (λ { (u , v , p , q) →
    (t , u) , (t , v) , Dual.lift-pair t p , cong (t ,_) q }) (local t e)
