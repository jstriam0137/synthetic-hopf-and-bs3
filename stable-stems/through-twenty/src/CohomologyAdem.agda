{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module CohomologyAdem where

-- Compare composites of squares on one reduced cohomology class.
-- A Term remembers its word and its output degree. This makes the
-- degree check part of type checking the two sides of a relation.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed using (Pointed₀)
open import Cubical.Data.List.Base using (List; []; _∷_)
open import Cubical.Data.Nat.Base using (ℕ)
open import Cubical.Algebra.AbGroup.Base using (AbGroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Cohomology.EilenbergMacLane.Base using (0ₕ∙)
open import AdamsTerms using (H; module At)
open import HopfInvariantOne.Geometry.ReducedSquaresIntoTotal using (output)
open import HopfInvariantOne.Algebra.AdmissibleWords using (Word)
import HopfInvariantOne.Algebra.AdemWordCancellation as Cancel
open IsGroupHom using (pres1; pres·)

data Term (d : ℕ) : ℕ → Type₀ where
  word : (p : Word) → Term d (output d p)

letters : {d n : ℕ} → Term d n → Word
letters (word p) = p

module On (X : Pointed₀) where
  private
    module A = At X using (module M; module R; V; two)
    module G = AbGroupStr (snd A.V)
    module E (d : ℕ) (u : fst (H X d)) =
      Cancel.At.With A.V A.M.action A.two (fst (A.R.embed d) u) using (cancels; value; read)

  apply : {d n : ℕ} → Term d n → fst (H X d) → fst (H X n)
  apply {d} (word p) = A.R.reduced-word d p

  private
    realizes : {d n : ℕ} (p : Term d n) (u : fst (H X d)) →
      fst (A.R.embed n) (apply p u) ≡ E.value d u (letters p)
    realizes {d} (word p) u = A.R.word-agrees d p u

  -- If the whole list cancels, the first summand equals the rest
  -- because every element of the coefficient group has order ≤ 2.
  abstract
    isolate : (d : ℕ) (u : fst (H X d)) (k : ℕ) (p : Word) (ws : List Word) →
      Cancel.normal-parity k (p ∷ ws) ≡ [] → E.value d u p ≡ E.read d u ws
    isolate d u k p ws h =
      sym (G.+IdR _) ∙ cong (E.value d u p G.+_) (sym (A.two (E.read d u ws)))
      ∙ G.+Assoc _ _ _ ∙ cong (G._+ E.read d u ws) (E.cancels d u k (p ∷ ws) h) ∙ G.+IdL _

  module AtClass (k d : ℕ) (u : fst (H X d)) where
    abstract
      zero : {n : ℕ} (p : Term d n) →
        Cancel.normal-parity k (letters p ∷ []) ≡ [] → apply p u ≡ 0ₕ∙ n
      zero {n} p h = A.R.faithful n _ _ (realizes p u
        ∙ isolate d u k (letters p) [] h ∙ sym (pres1 (snd (A.R.embed n))))

      same : {n : ℕ} (p q : Term d n) →
        Cancel.normal-parity k (letters p ∷ letters q ∷ []) ≡ [] → apply p u ≡ apply q u
      same {n} p q h = A.R.faithful n _ _ (realizes p u
        ∙ isolate d u k (letters p) (letters q ∷ []) h ∙ G.+IdR _ ∙ sym (realizes q u))

      split : {n : ℕ} (p q r : Term d n) →
        Cancel.normal-parity k (letters p ∷ letters q ∷ letters r ∷ []) ≡ [] →
        apply p u ≡ AbGroupStr._+_ (snd (H X n)) (apply q u) (apply r u)
      split {n} p q r h = A.R.faithful n _ _ (realizes p u
        ∙ isolate d u k (letters p) (letters q ∷ letters r ∷ []) h
        ∙ cong (E.value d u (letters q) G.+_) (G.+IdR _)
        ∙ sym (pres· (snd (A.R.embed n)) (apply q u) (apply r u)
          ∙ cong₂ G._+_ (realizes q u) (realizes r u)))
