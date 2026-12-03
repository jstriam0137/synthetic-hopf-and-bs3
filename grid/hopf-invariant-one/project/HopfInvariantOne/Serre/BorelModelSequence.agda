{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Serre.BorelModelSequence where

-- A complete first-quadrant integer-indexed model spectral sequence
-- for every finite list of primitive transgression degrees.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Data.Sigma
open import Cubical.Data.Nat as N using (ℕ; zero; suc; _·_)
open import Cubical.Data.Int as Z using (ℤ; pos; pos+)
open import Cubical.Data.Int.Order as ZO using (¬-pos<-zero)
open import Cubical.Data.Bool using (true; false)
open import Cubical.Data.List using (List; []; _∷_)
open import Cubical.Data.Unit using (tt)
import Cubical.Data.Empty as Empty
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.MorphismProperties
import HopfInvariantOne.Comparison.AbstractHomology as AH
import HopfInvariantOne.Comparison.SpectralSequence as SS
open import HopfInvariantOne.Serre.BorelGrading using (Grading; _⊞_; origin)
open import HopfInvariantOne.Serre.BorelFactorDegrees using (at)
import HopfInvariantOne.Serre.BorelFiniteTensor
import HopfInvariantOne.Serre.BorelTensorDegrees as Gr
import HopfInvariantOne.Serre.BorelBidegreePages as B

NN = ℕ × ℕ
embed : NN → SS.Bidegree
embed (p , q) = pos p , pos q
add : NN → NN → NN
add (p , q) (r , s) = p N.+ r , q N.+ s
embed-add : ∀ p q → embed p ⊞ embed q ≡ embed (add p q)
embed-add (p , q) (r , s) = ΣPathP (sym (pos+ p r) , sym (pos+ q s))

atom : ∀ t a b → Grading.Ix (at t a b) → NN
atom zero a b (m , false) = m · suc b , 0
atom zero a b (m , true) = m · suc b , b
atom (suc t) zero b tt = 0 , 0
atom (suc t) (suc a) b i = atom t a b i
atom-nonnegative : ∀ t a b i → Grading.degree (at t a b) i ≡ embed (atom t a b i)
atom-nonnegative zero a b (m , false) = refl
atom-nonnegative zero a b (m , true) = refl
atom-nonnegative (suc t) zero b tt = refl
atom-nonnegative (suc t) (suc a) b i = atom-nonnegative t a b i

coord : ∀ t as → Grading.Ix (Gr.grade t as) → NN
coord t [] tt = 0 , 0
coord t (a ∷ as) (i , j) = add (atom t a (suc a) i) (coord t as j)
nonnegative : ∀ t as i → Grading.degree (Gr.grade t as) i ≡ embed (coord t as i)
nonnegative t [] tt = refl
nonnegative t (a ∷ as) (i , j) = cong₂ _⊞_ (atom-nonnegative t a (suc a) i) (nonnegative t as j)
  ∙ embed-add (atom t a (suc a) i) (coord t as j)

module Construction (as : List ℕ) where
  module P = B.Construction as
  module G (t : ℕ) = Grading (Gr.grade t as)
  empty-span : (t : ℕ) (c : SS.Bidegree) → (∀ i → G.degree t i ≡ c → Empty.⊥)
    → isContr (P.Entry t c .fst)
  empty-span t c ne = AbGroupStr.0g (P.Entry t c .snd) ,
    λ { (x , hx) → P.elem≡ {t} {c} (PT.rec (M.is-set _ _) generates hx) }
    where
    module M = AbGroupStr (HopfInvariantOne.Serre.BorelFiniteTensor.Stage t as .snd)
    module E = G.In t c
    generates : ∀ {x} → E.Generated x → M.0g ≡ x
    generates E.zero-term = refl
    generates (E.atom i p) = Empty.rec (ne i p)
    generates (E.add {x} {y} u v) = sym (M.+IdR M.0g) ∙ cong₂ M._+_ (generates u) (generates v)
  sequence : SS.Sequence ℓ-zero
  sequence .SS.Sequence.Entry = P.Entry
  sequence .SS.Sequence.differential = P.differential
  sequence .SS.Sequence.differential-squared-zero = P.square-zero
  sequence .SS.Sequence.next-page t c = compGroupEquiv (invGroupEquiv (AH.actual-homology (P.stage t c)))
    (P.Next.equivalence t c)
  sequence .SS.Sequence.negative-column t c negative = empty-span t c
    (λ i p → ¬-pos<-zero (subst (ZO._< pos 0) (cong fst (sym p ∙ nonnegative t as i)) negative))
  sequence .SS.Sequence.negative-row t c negative = empty-span t c
    (λ i p → ¬-pos<-zero (subst (ZO._< pos 0) (cong snd (sym p ∙ nonnegative t as i)) negative))
