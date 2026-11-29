{-# OPTIONS --safe --cubical --guardedness #-}

module SyntheticGeometry.Cellular.GraphNormalization where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Pointed
open import Cubical.Data.Sigma
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Loopspace using (Ω)
import Cubical.HITs.PropositionalTruncation as PT
import SyntheticGeometry.Cellular.FlagPresentation as F
import SyntheticGeometry.Cellular.HomotopyDimension as D
import SyntheticGeometry.Cellular.GraphCochains as GC
import SyntheticGeometry.Cellular.GraphIntegration as GI

private
  variable
    ℓI ℓCell ℓQ ℓZ : Level

module Forms {Z : Type ℓZ} (z : Z) where
  terms : {A B : Type ℓQ} (p : A ≡ B) → (B → z ≡ z)
    → PathP (λ i → p i → Z) (λ _ → z) (λ _ → z)
  terms p k i u = k (transp (λ j → p (i ∨ j)) i u) i

  term-equiv : {A B : Type ℓQ} (p : A ≡ B)
    → (B → z ≡ z) ≃ PathP (λ i → p i → Z) (λ _ → z) (λ _ → z)
  term-equiv {A = A} p = terms p , J (λ B p → isEquiv (terms p)) base p
    where
    exponential : Iso (A → z ≡ z) (Path (A → Z) (λ _ → z) (λ _ → z))
    Iso.fun exponential = funExt
    Iso.inv exponential = funExt⁻
    Iso.sec exponential _ = refl
    Iso.ret exponential _ = refl
    comparison : terms (refl {x = A}) ≡ funExt
    comparison j k i u = k (transp (λ _ → A) (i ∨ j) u) i
    base : isEquiv (terms (refl {x = A}))
    base = subst isEquiv (sym comparison) (snd (isoToEquiv exponential))

module Graph (I : Type ℓI) (presentation : I → F.Presentation ℓCell)
  (Q : (t : I) → F.Graph (presentation t) → Type ℓQ) (Z : Pointed ℓZ) where
  module Old = GC.Graph I presentation Q Z
  module Direct = GI.Graph I presentation Q Z
  module Form = Forms (pt Z)
  open Direct using (Edges; Total; realize) public

  convert : Old.Edges → Edges
  convert w t e = invEq (Form.term-equiv (cong (Q t) (F.edge e))) (Old.terms w t e)
  conversion : (w : Old.Edges) → realize (convert w) ≡ Old.realize w
  conversion w = funExt λ { (t , x , u) → homotopy t x u }
    where
    homotopy : (t : I) (x : F.Graph (presentation t)) (u : Q t x)
      → realize (convert w) (t , x , u) ≡ Old.realize w (t , x , u)
    homotopy t (F.point v) u = refl
    homotopy t (F.edge e i) u j = secEq (Form.term-equiv (cong (Q t) (F.edge e))) (Old.terms w t e) j i u

  complete : D.Dimension ℓZ 1 Old.Vertices → isConnected 3 (typ Z) → (h : Total → typ Z)
    → PT.∥ (Σ[ w ∈ Edges ] realize w ≡ h) ∥₁
  complete dimension connected h = PT.map (λ { (w , p) → convert w , conversion w ∙ p })
    (Old.complete dimension connected h)
