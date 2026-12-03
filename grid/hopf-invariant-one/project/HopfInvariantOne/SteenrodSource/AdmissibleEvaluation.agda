{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.SteenrodSource.AdmissibleEvaluation where

-- C.4 is an equality of actual homogeneous cohomology classes, not
-- only of combinatorial labels: adjoining the top exponent cups the
-- previous class with itself; iteration gives literal repeated squaring.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat
open import Cubical.Data.Nat.Order
open import Cubical.Data.List using ([]; _∷_)
open import Cubical.Data.Sigma
open import Cubical.Data.Unit using (Unit; tt)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.CommRing.Instances.IntMod using (ℤ/2Ring)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHom)
open import Cubical.Cohomology.EilenbergMacLane.CupProduct using (_⌣_)
open import Cubical.HITs.SetTruncation using (∣_∣₂)
open import HopfInvariantOne.Algebra.AdmissibleWords
open import HopfInvariantOne.SteenrodSource.BasicLaws using (SqH; SqH-top)
import HopfInvariantOne.SteenrodSource.TotalSquares as Total
import HopfInvariantOne.SteenrodSource.AdmissibleSpanning as Span

open PlusBis

-- The weak excess bound ensures *every* square in the right-to-left
-- evaluation is in its own instability range.
Within : ℕ → Word → Type
Within n [] = Unit
Within n (a ∷ w) = (a ≤ n + degree w) × Within n w

head-range : ∀ n a w → Admissible (a ∷ w) → excess (a ∷ w) ≤ n → a ≤ n + degree w
head-range n a w h e = subst (_≤ n + degree w) (head-recovered a w h) (≤-+ʳ e)

tail-range : ∀ n a w → Admissible (a ∷ w) → a ≤ n + degree w → excess w ≤ n
tail-range n a [] h bound = zero-≤
tail-range n a (b ∷ w) h bound = subst ((b ∸ degree w) ≤_) (+∸ n (degree w))
  (≤-∸-≤ b (n + degree w) (degree w) (≤-+-cancelʳ {k = b}
    (subst (b + b ≤_) (swap-sum n b (degree w)) (≤-trans (h .snd .fst) bound))))

limited-within : ∀ n w → Admissible w → excess w ≤ n → Within n w
limited-within n [] h e = tt
limited-within n (a ∷ w) h e =
  let bound = head-range n a w h e
  in bound , limited-within n w (h .snd .snd) (tail-range n a w h bound)

module Construction {ℓ} (A : Type ℓ) where
  module T = Total.Construction A
  module S = Span.Construction A

  Class = Σ[ m ∈ ℕ ] coHom m ℤ/2 A

  inclusion : Class → T.total .fst
  inclusion (m , u) = T.ι m u

  apply-square : ℕ → Class → Class
  apply-square a (m , u) = a +' m , T.unstable m a .fst u

  homogeneous-word : Word → Class → Class
  homogeneous-word [] v = v
  homogeneous-word (a ∷ w) v = apply-square a (homogeneous-word w v)

  word-inclusion : ∀ w v → S.evaluate w (inclusion v) ≡ inclusion (homogeneous-word w v)
  word-inclusion [] v = refl
  word-inclusion (a ∷ w) v = cong (T.Sq a .fst) (word-inclusion w v)
    ∙ T.Sq-inclusion (homogeneous-word w v .fst) a (homogeneous-word w v .snd)

  word-degree : ∀ w v → homogeneous-word w v .fst ≡ v .fst + degree w
  word-degree [] v = sym (+-zero (v .fst))
  word-degree (a ∷ w) v = +'≡+ a _ ∙ cong (a +_) (word-degree w v)
    ∙ +-assoc a (v .fst) (degree w)
    ∙ cong (_+ degree w) (+-comm a (v .fst))
    ∙ sym (+-assoc (v .fst) a (degree w))

  admissible-head-computes : ∀ n a w (h : Admissible (a ∷ w)) (e : excess (a ∷ w) ≤ n)
    (u : coHom n ℤ/2 A)
    → let v = homogeneous-word w (n , u)
          bound = subst (a ≤_) (sym (word-degree w (n , u))) (head-range n a w h e)
      in homogeneous-word (a ∷ w) (n , u) .snd ≡ SqH (v .fst) a bound (v .snd)
  admissible-head-computes n a w h e u = T.unstable-below (homogeneous-word w (n , u) .fst) a
    (subst (a ≤_) (sym (word-degree w (n , u))) (head-range n a w h e)) (homogeneous-word w (n , u) .snd)

  cup-square : Class → Class
  cup-square (m , u) = m +' m , _⌣_ {G'' = ℤ/2Ring} {A = A} {n = m} {m = m} u u

  top-operation : ∀ v → apply-square (v .fst) v ≡ cup-square v
  top-operation (m , u) = cong (λ z → (m +' m) , z)
    (T.unstable-below m m ≤-refl u ∙ SqH-top {A = A} m ≤-refl u)

  top-word-cups : ∀ w v → homogeneous-word (top (v .fst) w) v ≡ cup-square (homogeneous-word w v)
  top-word-cups w v = cong (λ a → apply-square a (homogeneous-word w v)) (sym (word-degree w v))
    ∙ top-operation (homogeneous-word w v)

  iterated-cup-square : ℕ → Class → Class
  iterated-cup-square zero v = v
  iterated-cup-square (suc r) v = cup-square (iterated-cup-square r v)

  top-powers : ∀ r w v → homogeneous-word (iterate-top (v .fst) r w) v
    ≡ iterated-cup-square r (homogeneous-word w v)
  top-powers zero w v = refl
  top-powers (suc r) w v = top-word-cups (iterate-top (v .fst) r w) v
    ∙ cong cup-square (top-powers r w v)

  indexed-powers : ∀ n (p : 0 < n) (w : Strict n) (r : ℕ) (u : coHom n ℤ/2 A)
    → homogeneous-word (At.encode n p (w , r) .fst) (n , u)
      ≡ iterated-cup-square r (homogeneous-word (w .fst) (n , u))
  indexed-powers n p w r u = cong (λ t → homogeneous-word t (n , u)) (At.iter-computes n p w r)
    ∙ top-powers r (w .fst) (n , u)

module Universal (n : ℕ) where
  Space = EM ℤ/2 n
  module C = Construction Space

  fundamental : coHom n ℤ/2 Space
  fundamental = ∣ (λ x → x) ∣₂

  generator : Word → C.Class
  generator w = C.homogeneous-word w (n , fundamental)

  simple-system-values : (p : 0 < n) (w : Strict n) (r : ℕ)
    → generator (At.encode n p (w , r) .fst) ≡ C.iterated-cup-square r (generator (w .fst))
  simple-system-values p w r = C.indexed-powers n p w r fundamental
