{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.BS3.Selected.TwoPoleCapExtraction where

-- Exact square projections of complete endpoint extraction.  The
-- standard substCommSlice paths compose in the prescribed order;
-- neither a different transport proof nor target uniqueness is used.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Transport
open import Cubical.Data.Sigma
import Cubical.HITs.Susp as S
import SyntheticGeometry.BS3.Selected.ConeReader as Reader
import SyntheticGeometry.BS3.Selected.TwoPoleCaps as T
import SyntheticGeometry.BS3.Selected.TwoPoleCapSquares as Squares
import SyntheticGeometry.BS3.Selected.SubstCommSliceComposition as Slice

private variable ℓ : Level

north : {Y : Type ℓ} {z z′ : Reader.Observation Y}
  (p : z ≡ z′) (u : Reader.Panels z)
  → cong (λ c → c .fst .fst) (T.extract-subst p u)
      ∙ sym (substCommSlice T.Caps Squares.North (λ _ c → c .fst .fst)
        (cong T.boundary p) (T.extract {z = z} u))
    ≡ sym (substCommSlice Reader.Panels (Squares.North ∘ T.boundary)
      (λ _ u → u .fst S.north) p u)
north {z = z} {z′ = z′} p u = sym (symDistr a b)
  ∙ cong sym (sym (Slice.compose Reader.Panels (T.Caps ∘ T.boundary)
    (Squares.North ∘ T.boundary) (λ z → T.extract {z = z})
    (λ _ c → c .fst .fst) p u))
  where
  a = substCommSlice T.Caps Squares.North (λ _ c → c .fst .fst)
    (cong T.boundary p) (T.extract {z = z} u)
  b = cong (λ c → c .fst .fst)
    (substCommSlice Reader.Panels (T.Caps ∘ T.boundary)
      (λ z → T.extract {z = z}) p u)

south : {Y : Type ℓ} {z z′ : Reader.Observation Y}
  (p : z ≡ z′) (u : Reader.Panels z)
  → cong (λ c → c .snd .fst) (T.extract-subst p u)
      ∙ sym (substCommSlice T.Caps Squares.South (λ _ c → c .snd .fst)
        (cong T.boundary p) (T.extract {z = z} u))
    ≡ sym (substCommSlice Reader.Panels (Squares.South ∘ T.boundary)
      (λ _ u → u .fst S.south) p u)
south {z = z} {z′ = z′} p u = sym (symDistr a b)
  ∙ cong sym (sym (Slice.compose Reader.Panels (T.Caps ∘ T.boundary)
    (Squares.South ∘ T.boundary) (λ z → T.extract {z = z})
    (λ _ c → c .snd .fst) p u))
  where
  a = substCommSlice T.Caps Squares.South (λ _ c → c .snd .fst)
    (cong T.boundary p) (T.extract {z = z} u)
  b = cong (λ c → c .snd .fst)
    (substCommSlice Reader.Panels (T.Caps ∘ T.boundary)
      (λ z → T.extract {z = z}) p u)
