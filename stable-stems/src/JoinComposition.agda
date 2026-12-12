{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module JoinComposition where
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
open import StableStems.JoinSquareGeometry using (module Square)
open import SphereChartSign using (act; module On)

private
  sum : Bool → Bool → Bool
  sum false c = c
  sum true false = true
  sum true true = false
  add : (n : ℕ) (b c : Bool) (x : S₊ n) → act n b (act n c x) ≡ act n (sum b c) x
  add n false c x = refl
  add n true false x = refl
  add n true true x = invSphere² n x
  natural-reflect : {A B : Type₀} (f : A → B) (x : Susp A) →
    invSusp (suspFun f x) ≡ suspFun f (invSusp x)
  natural-reflect f north = refl
  natural-reflect f south = refl
  natural-reflect f (merid a i) = refl

  A = chart 8 (S₊ 8)
  B = chart 8 (S₊ 5)
  C = left 5 (S₊ 8)
  D = left 5 (S₊ 5)
  start : S₊ 17 ≃ S₊ 17
  start = compEquiv (isoToEquiv (invIso (IsoSphereJoin 8 8))) A
  middle : S₊ 14 ≃ S₊ 14
  middle = compEquiv (invEquiv B) C
  finish : S₊ 11 ≃ S₊ 11
  finish = compEquiv (invEquiv D) (isoToEquiv (IsoSphereJoin 5 5))

module For (f : S₊ 8 → S₊ 5) where
  private
    module S = Square f
    g = up 6 f
    h = up 9 f
  composite : S₊∙ 17 →∙ S₊∙ 11
  composite = g ∘ h , refl

  private
    first = J.join→ f (idfun (S₊ 8))
    second = J.join→ (idfun (S₊ 5)) f
    factors : (v : J.join (S₊ 8) (S₊ 8)) → S.join-map v ≡ second (first v)
    factors (J.inl x) = refl
    factors (J.inr y) = refl
    factors (J.push x y i) = refl
    abstract
      frame : (x : S₊ 17) → fst S.pointed x ≡ fst finish (g (fst middle (h (fst start x))))
      frame x = cong (join→Sphere 5 5) (factors z ∙ sym (retEq D (second (first z)))
        ∙ cong (invEq D) (natural-left 5 f (first z)
          ∙ cong (g ∘ fst C) (sym (retEq B (first z)) ∙ cong (invEq B) (natural 8 f z))))
        where
        z : J.join (S₊ 8) (S₊ 8)
        z = sphere→Join 8 8 x

    over-g : (a : Bool) (x : S₊ 14) → act 11 a (g x) ≡ g (act 14 a x)
    over-g false x = refl
    over-g true x = natural-reflect (up 5 f) x
    over-h : (a : Bool) (x : S₊ 17) → act 14 a (h x) ≡ h (act 17 a x)
    over-h false x = refl
    over-h true x = natural-reflect (up 8 f) x
    collect : (a b c : Bool) (x : S₊ 17) →
      act 11 a (g (act 14 b (h (act 17 c x)))) ≡ fst composite (act 17 (sum (sum a b) c) x)
    collect a b c x = over-g a _ ∙ cong g
      (add 14 a b _ ∙ over-h (sum a b) _ ∙ cong h (add 17 (sum a b) c x))

  abstract
    signed : T.∥ Σ[ b ∈ Bool ] (fst S.pointed ≡ fst composite ∘ act 17 b) ∥₁
    signed = T.rec3 T.squash₁
      (λ { (a , p) (b , q) (c , r) → T.∣ sum (sum a b) c , funExt (λ x →
        frame x ∙ funExt⁻ p _ ∙ cong (act 11 a ∘ g) (funExt⁻ q _)
        ∙ cong (act 11 a ∘ g ∘ act 14 b ∘ h) (funExt⁻ r x) ∙ collect a b c x) ∣₁ })
      (On.sign 9 finish) (On.sign 12 middle) (On.sign 15 start)
