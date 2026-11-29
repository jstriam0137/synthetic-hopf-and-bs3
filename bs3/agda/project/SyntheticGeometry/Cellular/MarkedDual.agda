{-# OPTIONS --safe --cubical --guardedness #-}

module SyntheticGeometry.Cellular.MarkedDual where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool using (Bool)
open import Cubical.Data.Sigma
open import Cubical.Data.Sum using (_⊎_; inl; inr)
open import Cubical.Homotopy.Connected
import Cubical.HITs.Truncation as Tr
import Cubical.HITs.PropositionalTruncation as PT
import SyntheticGeometry.Cellular.FlagPresentation as F
import SyntheticGeometry.Cellular.ChamberSlides as S

private
  variable
    ℓI ℓCell : Level

side-at : (P : F.Presentation ℓCell) → F.Presentation.Triangle P → S.Slot → F.Presentation.Edge P
side-at P d S.first = F.Presentation.first P d
side-at P d S.last = F.Presentation.last P d
side-at P d S.long = F.Presentation.long P d

module Family (I : Type ℓI) (presentation : I → F.Presentation ℓCell)
  (positive : (t : I) → F.Presentation.Triangle (presentation t) → Bool) where
  Faces = Σ[ t ∈ I ] F.Presentation.Triangle (presentation t)
  Edges = Σ[ t ∈ I ] F.Presentation.Edge (presentation t)
  side : Faces → S.Slot → Edges
  side (t , d) k = t , side-at (presentation t) d k
  sign : Faces → Bool
  sign (t , d) = positive t d
  module Global = S.Shape side sign
  module Local (t : I) = S.Shape (side-at (presentation t)) (positive t)

  lift-pair : (t : I) {u v : F.Presentation.Triangle (presentation t)}
    → Local.Pair t u v → Global.Pair (t , u) (t , v)
  Global.shared (lift-pair t p) = t , Local.shared p
  Global.position (lift-pair t p) = Local.position p
  Global.opposite (lift-pair t p) = Local.opposite p
  Global.left-hit (lift-pair t p) = cong (t ,_) (Local.left-hit p)
  Global.right-hit (lift-pair t p) = cong (t ,_) (Local.right-hit p)
  Global.all-hits (lift-pair t {u} {v} p) (j , f) k h =
    general j (λ i → fst (h (~ i))) f (λ i → snd (h (~ i)))
    where
    Goal : (j : I) → F.Presentation.Triangle (presentation j) → Type _
    Goal j f = (((t , u) ≡ (j , f)) ⊎ ((t , v) ≡ (j , f))) × (k ≡ Local.position p)
    at-base : (f : F.Presentation.Triangle (presentation t))
      → Local.shared p ≡ side-at (presentation t) f k → Goal t f
    at-base f e with Local.all-hits p f k (sym e)
    ... | inl a , q = inl (cong (t ,_) a) , q
    ... | inr a , q = inr (cong (t ,_) a) , q
    general : (j : I) (r : t ≡ j) (f : F.Presentation.Triangle (presentation j))
      → PathP (λ i → F.Presentation.Edge (presentation (r i))) (Local.shared p) (side-at (presentation j) f k)
      → Goal j f
    general j r = J (λ j r → (f : F.Presentation.Triangle (presentation j))
      → PathP (λ i → F.Presentation.Edge (presentation (r i))) (Local.shared p) (side-at (presentation j) f k)
      → Goal j f) at-base r

  lift-walk : (t : I) {u v : F.Presentation.Triangle (presentation t)}
    → Local.Walk t u v → Global.Walk (t , u) (t , v)
  lift-walk t Local.stay = Global.stay
  lift-walk t (Local.next p a) = Global.next (lift-pair t p) (lift-walk t a)

  connected : isConnected 2 I
    → ((t : I) (u v : F.Presentation.Triangle (presentation t)) → PT.∥ Local.Walk t u v ∥₁)
    → (f g : Faces) → PT.∥ Global.Walk f g ∥₁
  connected ci local (t , u) (j , v) = PT.rec PT.squash₁ (λ p → move j p v)
    (Tr.rec PT.squash₁ PT.∣_∣₁ (fst (isConnectedPath 1 ci t j)))
    where
    move : (j : I) (p : t ≡ j) (v : F.Presentation.Triangle (presentation j))
      → PT.∥ Global.Walk (t , u) (j , v) ∥₁
    move j p = J (λ j p → (v : F.Presentation.Triangle (presentation j))
      → PT.∥ Global.Walk (t , u) (j , v) ∥₁)
      (λ v → PT.map (lift-walk t) (local t u v)) p
