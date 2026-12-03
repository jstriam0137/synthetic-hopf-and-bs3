{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Serre.BorelModelConvergence where

-- Degreewise stable model vanishing with the *actual* Borel comparison
-- bounds p<r, q<r-1. The number or weights of larger factors do not
-- appear in these bounds. Only the unit word can lie in the rectangle.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Data.Sigma
open import Cubical.Data.Nat as N using (ℕ; zero; suc; _+_; _·_; +-comm; znots; snotz)
open import Cubical.Data.Nat.Order as NO
open import Cubical.Data.Int as Z using (pos; pos+; injPos)
import Cubical.Data.Int.Order as ZO
open import Cubical.Data.Bool using (true; false)
open import Cubical.Data.List using (List; []; _∷_)
open import Cubical.Data.Unit using (tt)
import Cubical.Data.Empty as Empty
open import Cubical.Relation.Nullary using (¬_)
import HopfInvariantOne.Comparison.SpectralSequence as SS
open import HopfInvariantOne.Serre.BorelGrading using (Grading; origin)
open import HopfInvariantOne.Serre.BorelFactorDegrees using (at)
import HopfInvariantOne.Serre.BorelTensorDegrees as Gr
import HopfInvariantOne.Serre.BorelModelSequence as M

unit-position : ∀ t a b → Grading.Ix (at t a b)
unit-position zero a b = 0 , false
unit-position (suc t) zero b = tt
unit-position (suc t) (suc a) b = unit-position t a b
unit-word : ∀ t as → Grading.Ix (Gr.grade t as)
unit-word t [] = tt
unit-word t (a ∷ as) = unit-position t a (suc a) , unit-word t as

atom-unit : ∀ t a b → M.atom t a b (unit-position t a b) ≡ (0 , 0)
atom-unit zero a b = refl
atom-unit (suc t) zero b = refl
atom-unit (suc t) (suc a) b = atom-unit t a b
word-unit : ∀ t as → M.coord t as (unit-word t as) ≡ (0 , 0)
word-unit t [] = refl
word-unit t (a ∷ as) = cong₂ M.add (atom-unit t a (suc a)) (word-unit t as)

atom-unique : ∀ t a b (pos-b : 0 < b) i → M.atom t a b i ≡ (0 , 0) → i ≡ unit-position t a b
atom-unique zero a b pos-b (zero , false) p = refl
atom-unique zero a b pos-b (suc m , false) p = Empty.rec (snotz (cong fst p))
atom-unique zero a b pos-b (m , true) p = Empty.rec (¬-<-zero (subst (0 <_) (cong snd p) pos-b))
atom-unique (suc t) zero b pos-b tt p = refl
atom-unique (suc t) (suc a) b pos-b i p = atom-unique t a b pos-b i p

private
  tiny-left : ∀ {a b} → a + b ≡ 0 → a ≡ 0
  tiny-left {a} e = ≤0→≡0 (subst (a ≤_) e ≤SumLeft)
  tiny-right : ∀ {a b} → a + b ≡ 0 → b ≡ 0
  tiny-right {b = b} e = ≤0→≡0 (subst (b ≤_) e ≤SumRight)

word-unique : ∀ t as i → M.coord t as i ≡ (0 , 0) → i ≡ unit-word t as
word-unique t [] tt p = refl
word-unique t (a ∷ as) (i , j) p = ΣPathP
  (atom-unique t a (suc a) (suc-≤-suc zero-≤) i
    (ΣPathP (tiny-left {a = M.atom t a (suc a) i .fst} (cong fst p) ,
      tiny-left {a = M.atom t a (suc a) i .snd} (cong snd p))) ,
   word-unique t as j (ΣPathP
     (tiny-right {a = M.atom t a (suc a) i .fst} (cong fst p) ,
      tiny-right {a = M.atom t a (suc a) i .snd} (cong snd p))))

Low : ℕ → M.NN → Type₀
Low H (p , q) = p < suc H → q < H → (p , q) ≡ (0 , 0)

atom-small : ∀ t a b H → (t ≤ a → H ≤ b) → ∀ i → Low H (M.atom t a b i)
atom-small zero a b H bound (zero , false) p q = refl
atom-small zero a b H bound (suc m , false) p q = Empty.rec (<-irrefl (≤<-trans
  (≤-trans (suc-≤-suc (bound zero-≤)) (≤SumLeft {n = suc b} {k = m · suc b})) p))
atom-small zero a b H bound (m , true) p q = Empty.rec (<-irrefl (≤<-trans (bound zero-≤) q))
atom-small (suc t) zero b H bound tt p q = refl
atom-small (suc t) (suc a) b H bound i = atom-small t a b H (λ le → bound (suc-≤-suc le)) i

word-small : ∀ t as i → Low (suc t) (M.coord t as i)
word-small t [] tt p q = refl
word-small t (a ∷ as) (i , j) p q = cong₂ M.add
  (atom-small t a (suc a) (suc t) suc-≤-suc i (≤<-trans ≤SumLeft p) (≤<-trans ≤SumLeft q))
  (word-small t as j (≤<-trans ≤SumRight p) (≤<-trans ≤SumRight q))

int-less : (a b : ℕ) → pos a ZO.< pos b → a < b
int-less a b (k , p) = k , +-comm k (suc a) ∙ injPos (pos+ (suc a) k ∙ p)

module At (as : List ℕ) where
  module E = M.Construction as
  unit-degree : ∀ t → Grading.degree (Gr.grade t as) (unit-word t as) ≡ origin
  unit-degree t = M.nonnegative t as (unit-word t as) ∙ cong M.embed (word-unit t as)
  only-unit : ∀ t i → Grading.degree (Gr.grade t as) i ≡ origin → i ≡ unit-word t as
  only-unit t i p = word-unique t as i (ΣPathP (injPos (cong fst both) , injPos (cong snd both)))
    where both = sym (M.nonnegative t as i) ∙ p
  stable-vanishing : (t : ℕ) (c : SS.Bidegree) → ¬ (c ≡ origin)
    → SS.column c ZO.< SS.width t → SS.row c ZO.< SS.height t → isContr (E.P.Entry t c .fst)
  stable-vanishing t c away below-right below-top = E.empty-span t c λ i p →
    let eq = sym p ∙ M.nonnegative t as i
        v = M.coord t as i
        small = word-small t as i
          (int-less (v .fst) (2 + t) (subst (ZO._< SS.width t) (cong fst eq) below-right))
          (int-less (v .snd) (suc t) (subst (ZO._< SS.height t) (cong snd eq) below-top))
    in away (eq ∙ cong M.embed small)
