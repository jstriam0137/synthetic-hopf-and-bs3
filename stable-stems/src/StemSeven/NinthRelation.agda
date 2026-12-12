{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module StemSeven.NinthRelation where

-- A finite Adem relation detecting a doubled class with nonzero Sq⁸.
-- Sq¹ Sq⁸ = Sq⁹ and Sq⁴ Sq⁵ = Sq⁹ + Sq⁸ Sq¹ + Sq⁷ Sq².
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Fin.Base using (Fin; fzero; fsuc)
open import Cubical.Data.List using (List; []; _∷_)
open import HopfInvariantOne.Algebra.AdmissibleWords using (Word)
import HopfInvariantOne.Algebra.AdemWordCancellation as C
import HopfInvariantOne.Geometry.FiniteEMTower as EM
import HopfInvariantOne.Geometry.GradedSquareSpan as Gr

certificate : List Word
certificate = (1 ∷ 8 ∷ []) ∷ (4 ∷ 1 ∷ 4 ∷ []) ∷ (8 ∷ 1 ∷ []) ∷ (7 ∷ 2 ∷ []) ∷ []

cancels : C.normal-parity 5 certificate ≡ []
cancels = refl

-- Degrees 9, 10, 12, 16 occur on the homotopy fibre of the
-- mod-two fundamental class of S⁹.
offset : ℕ → ℕ
offset 0 = 0
offset 1 = 1
offset 2 = 3
offset _ = 7

first : EM.EMCoordinates
first .EM.EMCoordinates.count = 4
first .EM.EMCoordinates.degree j = 9 + offset (fst j)

module E = Gr.Expressions (Fin 4) (EM.EMCoordinates.degree first)
i₁ i₂ i₄ i₈ : Fin 4
i₁ = fzero
i₂ = fsuc fzero
i₄ = fsuc (fsuc fzero)
i₈ = fsuc (fsuc (fsuc fzero))

r9 : E.Term 17
r9 = E.sum (E.square 1 (E.generator i₈))
    (E.sum (E.square 4 (E.square 1 (E.generator i₄)))
    (E.sum (E.square 8 (E.generator i₁))
    (E.sum (E.square 7 (E.generator i₂)) E.zero-term)))
