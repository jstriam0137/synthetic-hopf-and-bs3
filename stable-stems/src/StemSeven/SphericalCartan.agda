{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.SphericalCartan where

-- A natural operation on a class multiplied by a sphere generator
-- is determined by its iterated cohomology suspension.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Path using (compPathR→PathP∙∙)
open import Cubical.Data.Nat.Base using (ℕ; suc; _+_)
open import Cubical.HITs.Sn using (S₊)
open import Cubical.HITs.S1 using (base; loop)
open import Cubical.HITs.Susp using (north; south; merid)
import Cubical.HITs.Truncation as Tr
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.ZCohomology.Base
open import Cubical.ZCohomology.Properties using (Kn→ΩKn+1)
open import Cubical.ZCohomology.RingStructure.CupProduct using (_⌣ₖ_)
open import StemSeven.ReducedPowerLoops using (step)

private
  abstract
    face : {A : Type₀} {x y b : A} (p : x ≡ b) (q : y ≡ b) (m : x ≡ x) (n : y ≡ y) →
      (sym p ∙∙ m ∙∙ p) ≡ (sym q ∙∙ n ∙∙ q) → Square (p ∙ sym q) (p ∙ sym q) m n
    face p q m n e i = (λ j → compPathR→PathP∙∙ {p = sym p} {q = sym p}
      {r = sym q ∙∙ n ∙∙ q} {s = m} (sym e) (~ j) i) ∙
      (λ j → doubleCompPath-filler (sym q) n q (~ j) i)

target : ℕ → Pointed₀ → Pointed₀
target 0 T = Ω T
target (suc k) T = target k (Ω T)

source : ℕ → ℕ → Pointed₀
source k n = coHomK-ptd (suc (suc (k + n)))

iterate : (k n : ℕ) (T : Pointed₀) → (source k n →∙ T) →
  coHomK-ptd (suc n) →∙ target k T
iterate 0 n T f = step (suc n) f
iterate (suc k) n T f = iterate k n (Ω T) (step (suc (suc (k + n))) f)

cup : (k n : ℕ) → S₊ (suc k) → coHomK (suc n) → typ (source k n)
cup k n a v = _⌣ₖ_ {n = suc k} {m = suc n} Tr.∣ a ∣ₕ v

abstract
  compare : (k n m : ℕ) (T : Pointed₀) (f : source k n →∙ T) (g : source k m →∙ T)
    (v : coHomK (suc n)) (w : coHomK (suc m)) →
    fst (iterate k n T f) v ≡ fst (iterate k m T g) w →
    (a : S₊ (suc k)) → fst f (cup k n a v) ≡ fst g (cup k m a w)
  compare 0 n m T f g v w e base = snd f ∙ sym (snd g)
  compare 0 n m T f g v w e (loop i) = face (snd f) (snd g)
    (cong (fst f) (Kn→ΩKn+1 _ v)) (cong (fst g) (Kn→ΩKn+1 _ w)) e i
  compare (suc k) n m T f g v w e north = snd f ∙ sym (snd g)
  compare (suc k) n m T f g v w e south = snd f ∙ sym (snd g)
  compare (suc k) n m T f g v w e (merid a i) = face (snd f) (snd g)
    (cong (fst f) (Kn→ΩKn+1 _ (cup k n a v)))
    (cong (fst g) (Kn→ΩKn+1 _ (cup k m a w)))
    (compare k n m (Ω T) (step _ f) (step _ g) v w e a) i
