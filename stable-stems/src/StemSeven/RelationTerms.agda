{-# OPTIONS --safe --cubical --guardedness #-}
module StemSeven.RelationTerms where

-- In total degree ten there are thirteen first-layer monomials.
-- Each is expressed below as a sum of the seven relations and the
-- six lifts. The four reflexivity proofs in each 'change' check the
-- equality by Adem reduction independently on e1, e2, e4 and e8.
open import Cubical.Foundations.Prelude
open import StemSeven.HighObservationExpressions using (module E; e1; e2; e4; e8)
open import StemSeven.ExtraRelations
open import StemSeven.ExpressionParity using (Clear)
open E using (Term; sum; square)

module Span (P : Term 29 → Type₀)
  (plus : {s t : Term 29} → P s → P t → P (sum s t))
  (change : (s t : Term 29) → Clear (sum s t) → P t → P s)
  (hk62 : P k62)
  (hk8 : P k8)
  (hk42 : P k42)
  (hk6 : P k6)
  (hk5 : P k5)
  (hk2 : P k2)
  (hk0 : P k0)
  (hl631 : P l631)
  (hl721 : P l721)
  (hl73 : P l73)
  (hl82 : P l82)
  (hl91 : P l91)
  (hl10 : P l10) where

  at1-621 : P (square 6 (square 2 (square 1 e1)))
  at1-621 = change (square 6 (square 2 (square 1 e1)))
    k62 (refl , refl , refl , refl)
    hk62

  at1-63 : P (square 6 (square 3 e1))
  at1-63 = hl631

  at1-72 : P (square 7 (square 2 e1))
  at1-72 = hl721

  at1-81 : P (square 8 (square 1 e1))
  at1-81 = change (square 8 (square 1 e1))
    k8 (refl , refl , refl , refl)
    hk8

  at1-9 : P (square 9 e1)
  at1-9 = hl91

  at2-521 : P (square 5 (square 2 (square 1 e2)))
  at2-521 = change (square 5 (square 2 (square 1 e2)))
    (sum k62 (sum k8 (sum k42 (sum l721 l91)))) (refl , refl , refl , refl)
    (plus hk62 (plus hk8 (plus hk42 (plus hl721 hl91))))

  at2-62 : P (square 6 (square 2 e2))
  at2-62 = change (square 6 (square 2 e2))
    (sum k6 l631) (refl , refl , refl , refl)
    (plus hk6 hl631)

  at2-71 : P (square 7 (square 1 e2))
  at2-71 = hl73

  at2-8 : P (square 8 e2)
  at2-8 = hl82

  at4-42 : P (square 4 (square 2 e4))
  at4-42 = change (square 4 (square 2 e4))
    (sum k0 (sum l721 (sum l82 (sum l91 l10)))) (refl , refl , refl , refl)
    (plus hk0 (plus hl721 (plus hl82 (plus hl91 hl10))))

  at4-51 : P (square 5 (square 1 e4))
  at4-51 = change (square 5 (square 1 e4))
    (sum k62 (sum k8 (sum k42 (sum k5 l91)))) (refl , refl , refl , refl)
    (plus hk62 (plus hk8 (plus hk42 (plus hk5 hl91))))

  at4-6 : P (square 6 e4)
  at4-6 = change (square 6 e4)
    (sum k62 (sum k42 (sum k5 (sum k2 l73)))) (refl , refl , refl , refl)
    (plus hk62 (plus hk42 (plus hk5 (plus hk2 hl73))))

  at8-2 : P (square 2 e8)
  at8-2 = change (square 2 e8)
    (sum l91 l10) (refl , refl , refl , refl)
    (plus hl91 hl10)
