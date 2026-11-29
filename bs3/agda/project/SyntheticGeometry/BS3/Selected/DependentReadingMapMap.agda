{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Selected.DependentReadingMapMap where

-- Composition of dependent reading maps, retaining the literal slice
-- correction and keeping the complete base-path coordinate fixed.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Transport
open import Cubical.Data.Sigma
import SyntheticGeometry.BS3.Selected.DependentReadingData as Data
import SyntheticGeometry.BS3.Selected.SubstCommSliceComposition as Slice

module Construction {ℓA ℓB ℓD ℓC ℓE ℓF : Level}
  {A : Type ℓA} {D : Type ℓD} {E : Type ℓE}
  (B : A → Type ℓB) (C : D → Type ℓC) (F : E → Type ℓF)
  (e : A → D) (d : D → E)
  (f : (a : A) → B a → C (e a))
  (g : (b : D) → C b → F (d b)) where
  module First = Data.Mapping B C e f
  module Second = Data.Mapping C F d g
  module Direct = Data.Mapping B F (d ∘ e) (λ a → g (e a) ∘ f a)
  module Source = Data.Family B

  composition : {s t : Source.Total} (r : Source.Data s t)
    → Direct.map r ≡ Second.map (First.map r)
  composition {s = s} {t = t} (p , r) i .fst = cong (d ∘ e) p
  composition {s = s} {t = t} (p , r) i .snd = cell i
    where
    first = substCommSlice B (C ∘ e) f p (snd s)
    second = substCommSlice (C ∘ e) (F ∘ d ∘ e) (λ a → g (e a)) p (f (fst s) (snd s))
    last = cong (g (e (fst t)) ∘ f (fst t)) r
    cell : substCommSlice B (F ∘ d ∘ e) (λ a → g (e a) ∘ f a) p (snd s) ∙ last
      ≡ second ∙ cong (g (e (fst t))) (first ∙ cong (f (fst t)) r)
    cell = cong (_∙ last) (Slice.compose B (C ∘ e) (F ∘ d ∘ e) f (λ a → g (e a)) p (snd s))
      ∙ sym (assoc second (cong (g (e (fst t))) first) last)
      ∙ cong (second ∙_) (sym (congFunct (g (e (fst t))) first (cong (f (fst t)) r)))
