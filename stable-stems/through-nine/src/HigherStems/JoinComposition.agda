{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module HigherStems.JoinComposition where

-- Compare the self-join of any map S¹⁶ → S⁹ with its suspended
-- self-composition. The three sphere charts can change orientation;
-- this module retains that sign explicitly.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_; idfun)
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism using (isoToEquiv; invIso)
open import Cubical.Foundations.Pointed using (_→∙_)
open import Cubical.Data.Bool.Base using (Bool; true; false)
open import Cubical.Data.Nat.Base using (ℕ)
open import Cubical.HITs.Sn using (S₊; S₊∙; invSphere; invSphere²)
open import Cubical.HITs.Sn.Multiplication using (IsoSphereJoin; sphere→Join; join→Sphere)
open import Cubical.HITs.Susp using (Susp; suspFun; invSusp; north; south; merid)
import Cubical.HITs.Join as J
import Cubical.HITs.PropositionalTruncation as T
open import StemSeven.JamesJoin using (chart; left; natural; natural-left; up)
open import HigherStems.JoinSquare using (module Square)
open import SphereChartSign using (act; module On)

private
  sum : Bool → Bool → Bool
  sum false c = c
  sum true false = true
  sum true true = false
  add : (n : ℕ) (b c : Bool) (x : S₊ n) →
    act n b (act n c x) ≡ act n (sum b c) x
  add n false c x = refl
  add n true false x = refl
  add n true true x = invSphere² n x
  natural-reflect : {A B : Type₀} (f : A → B) (x : Susp A) →
    invSusp (suspFun f x) ≡ suspFun f (invSusp x)
  natural-reflect f north = refl
  natural-reflect f south = refl
  natural-reflect f (merid a i) = refl

  A = chart 16 (S₊ 16)
  B = chart 16 (S₊ 9)
  C = left 9 (S₊ 16)
  D = left 9 (S₊ 9)
  start : S₊ 33 ≃ S₊ 33
  start = compEquiv (isoToEquiv (invIso (IsoSphereJoin 16 16))) A
  middle : S₊ 26 ≃ S₊ 26
  middle = compEquiv (invEquiv B) C
  finish : S₊ 19 ≃ S₊ 19
  finish = compEquiv (invEquiv D) (isoToEquiv (IsoSphereJoin 9 9))

module For (f : S₊ 16 → S₊ 9) where
  module S = Square 14 7 128 40 refl refl f
  private
    g = up 10 f
    h = up 17 f

  composite : S₊∙ 33 →∙ S₊∙ 19
  composite = g ∘ h , refl

  private
    first = J.join→ f (idfun (S₊ 16))
    second = J.join→ (idfun (S₊ 9)) f
    factors : (v : J.join (S₊ 16) (S₊ 16)) →
      S.join-map v ≡ second (first v)
    factors (J.inl x) = refl
    factors (J.inr y) = refl
    factors (J.push x y i) = refl

    abstract
      frame : (x : S₊ 33) → fst S.pointed x ≡
        fst finish (g (fst middle (h (fst start x))))
      frame x = cong (join→Sphere 9 9)
        (factors z ∙ sym (retEq D (second (first z)))
          ∙ cong (invEq D) (natural-left 9 f (first z)
            ∙ cong (g ∘ fst C) (sym (retEq B (first z))
              ∙ cong (invEq B) (natural 16 f z))))
        where
        z : J.join (S₊ 16) (S₊ 16)
        z = sphere→Join 16 16 x

    over-g : (a : Bool) (x : S₊ 26) → act 19 a (g x) ≡ g (act 26 a x)
    over-g false x = refl
    over-g true x = natural-reflect (up 9 f) x
    over-h : (a : Bool) (x : S₊ 33) → act 26 a (h x) ≡ h (act 33 a x)
    over-h false x = refl
    over-h true x = natural-reflect (up 16 f) x
    collect : (a b c : Bool) (x : S₊ 33) →
      act 19 a (g (act 26 b (h (act 33 c x)))) ≡
        fst composite (act 33 (sum (sum a b) c) x)
    collect a b c x = over-g a _ ∙ cong g
      (add 26 a b _ ∙ over-h (sum a b) _ ∙ cong h (add 33 (sum a b) c x))

  abstract
    signed : T.∥ Σ[ b ∈ Bool ] (fst S.pointed ≡ fst composite ∘ act 33 b) ∥₁
    signed = T.rec3 T.squash₁
      (λ { (a , p) (b , q) (c , r) →
        T.∣ sum (sum a b) c , funExt (λ x →
          frame x ∙ funExt⁻ p _ ∙ cong (act 19 a ∘ g) (funExt⁻ q _)
            ∙ cong (act 19 a ∘ g ∘ act 26 b ∘ h) (funExt⁻ r x)
            ∙ collect a b c x) ∣₁ })
      (On.sign 17 finish) (On.sign 24 middle) (On.sign 31 start)
