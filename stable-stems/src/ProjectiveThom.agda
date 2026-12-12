{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ProjectiveThom where

-- A map on the fibrewise suspension of a sum of tautological lines
-- determines a map on a larger projective space, constant on the lower
-- cells. We keep its value on the first remaining cell.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws using (lUnit)
open import Cubical.Data.Nat using (ℕ; suc; zero; _+_)
open import Cubical.HITs.Susp using (Susp; north; south; merid)
import Cubical.HITs.Join as Jn
open import StemSeven.ProjectiveExtension public using (module CP)
open import DiagonalTorus using (T; o; Line)

-- In the right block we put the five coordinates of CP⁴.
module Block (k : ℕ) where
  D = CP.coordinates k
  private
    split : (n : ℕ) (x : T) → CP.coordinates (suc (n + k)) x → Jn.join (D x) (CP.coordinates n x)
    split zero x z = z
    split (suc n) x z = fst Jn.joinAssocDirect (Jn.join→ (split n x) (λ a → a) z)

    on-left : (n : ℕ) (x : T) (z : CP.coordinates (suc (n + k)) x)
      → split (suc n) x (Jn.inl z) ≡ Jn.join→ (λ a → a) Jn.inl (split n x z)
    on-left n x z = law (split n x z)
      where
      law : (v : Jn.join (D x) (CP.coordinates n x)) →
        fst Jn.joinAssocDirect (Jn.inl v) ≡ Jn.join→ (λ a → a) (Jn.inl {B = Line x}) v
      law (Jn.inl a) = refl
      law (Jn.inr b) = refl
      law (Jn.push a b i) = refl

  up : (n : ℕ) {x : T} → CP.coordinates (suc k) x → CP.coordinates (suc (n + k)) x
  up zero z = z
  up (suc n) z = Jn.inl (up n z)

  above : (n : ℕ) → CP.HP (suc k) → CP.HP (suc (n + k))
  above n (x , z) = x , up n z

  line : (n : ℕ) (x : T) → Line x → CP.coordinates n x
  line zero x p = p
  line (suc n) x p = Jn.inl (line n x p)

  private
    restrict : (n : ℕ) (x : T) (z : CP.coordinates (suc k) x) →
      split n x (snd (above n (x , z))) ≡ Jn.join→ (λ a → a) (line n x) z
    restrict zero x (Jn.inl a) = refl
    restrict zero x (Jn.inr b) = refl
    restrict zero x (Jn.push a b i) = refl
    restrict (suc n) x z = on-left n x (snd (above n (x , z)))
      ∙ cong (Jn.join→ (λ a → a) Jn.inl) (restrict n x z) ∙ step z
      where
      step : (v : Jn.join (D x) (Line x)) →
        Jn.join→ (λ a → a) Jn.inl (Jn.join→ (λ a → a) (line n x) v)
        ≡ Jn.join→ (λ a → a) (line (suc n) x) v
      step (Jn.inl a) = refl
      step (Jn.inr b) = refl
      step (Jn.push a b i) = refl

  collapse : CP.HP (suc k) → Susp (D o)
  collapse (x , Jn.inl a) = north
  collapse (x , Jn.inr p) = south
  collapse (x , Jn.push a p i) = merid (CP.total-coordinates k .fst ((x , a) , p)) i

  Family : Pointed₀ → Type₀
  Family Y = (z : CP.HP 4) → (Susp (D (fst z)) , north) →∙ Y

  module Evaluate {Y : Pointed₀} (f : Family Y) where
    first : (Susp (D o) , north) →∙ Y
    first = f (pt (CP.HP∙ 4))

    private
      seam : (x : T) (a : D x) (v : CP.coordinates 4 x) → pt Y ≡ fst (f (x , v)) south
      seam x a v = sym (snd (f (x , v))) ∙ cong (fst (f (x , v))) (merid a)

      out : (x : T) → Jn.join (D x) (CP.coordinates 4 x) → typ Y
      out x (Jn.inl a) = pt Y
      out x (Jn.inr v) = fst (f (x , v)) south
      out x (Jn.push a v i) = seam x a v i

    extend : CP.HP (suc (4 + k)) → typ Y
    extend (x , z) = out x (split 4 x z)

    private
      tip : (x : T) (p : Line x) → f (x , line 4 x p) .fst south ≡ first .fst south
      tip x p i = f (p (~ i) , line 4 (p (~ i)) (λ j → p (~ i ∧ j))) .fst south

      square : (x : T) (p : Line x) (a : D x) →
        Square (seam x a (line 4 x p)) (cong (fst first) (merid (CP.total-coordinates k .fst ((x , a) , p))))
          (sym (snd first)) (tip x p)
      square x p = J (λ x p → (a : D x) →
        Square (seam x a (line 4 x p)) (cong (fst first) (merid (CP.total-coordinates k .fst ((x , a) , p))))
          (sym (snd first)) (tip x p))
        (λ a → (λ i j → compPath-filler' (sym (snd first)) (cong (fst first) (merid a)) (~ i) j)
          ▷ cong (λ z → cong (fst first) (merid z)) (sym (transportRefl a))) p

      low : (x : T) (z : Jn.join (D x) (Line x)) →
        out x (Jn.join→ (λ a → a) (line 4 x) z) ≡ fst first (collapse (x , z))
      low x (Jn.inl a) = sym (snd first)
      low x (Jn.inr p) = tip x p
      low x (Jn.push a p i) j = square x p a j i

    abstract
      bottom : (z : CP.HP (suc k)) → extend (above 4 z) ≡ fst first (collapse z)
      bottom (x , z) = cong (out x) (restrict 4 x z) ∙ low x z
