{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Selected.DependentReadingDataPath where

-- Read back a path of complete dependent-reader data, and compare two
-- based readings only when the whole frame-face coherence is supplied.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Path using (Square→compPath)
open import Cubical.Data.Sigma
import SyntheticGeometry.BS3.Selected.DependentReadingData as Data

module Family {ℓA ℓB : Level} {A : Type ℓA} (B : A → Type ℓB) where
  module D = Data.Family B

  readback : {s t : D.Total} {d e : D.Data s t} (h : d ≡ e)
    → snd d ≡ cong (λ p → subst B p (snd s)) (cong fst h) ∙ snd e
  readback {d = d} h = rUnit (snd d)
    ∙ sym (Square→compPath (λ i j → snd (h i) j))

  based : {s t : D.Total} {d e : D.Data s t} (h : d ≡ e)
    {p : fst s ≡ fst t} (a : p ≡ fst d) (b : p ≡ fst e)
    → a ∙ cong fst h ≡ b
    → cong (λ q → subst B q (snd s)) a ∙ snd d
      ≡ cong (λ q → subst B q (snd s)) b ∙ snd e
  based {s = s} {e = e} h a b face = cong (cong adjust a ∙_) (readback h)
    ∙ assoc (cong adjust a) (cong adjust (cong fst h)) (snd e)
    ∙ cong (_∙ snd e) (sym (congFunct adjust a (cong fst h))
      ∙ cong (cong adjust) face)
    where
    adjust : fst s ≡ _ → _
    adjust q = subst B q (snd s)
