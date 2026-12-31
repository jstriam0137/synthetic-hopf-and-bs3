{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module SphericalReduction where

-- Each cohomology suspension in a coefficient tower agrees with
-- the specified lower reduction. This comparison also fixes signs.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc; zero; _+_)
open import Cubical.Homotopy.Loopspace using (Ω; Ω→)
open import Cubical.ZCohomology.Base
open import StemSeven.LineCartan using (pointed; natural; inject; twocube)
open import StemSeven.ReducedPowerLoops using (step)
import StemSeven.CubeReduction as Cube
import StemSeven.LineCartan as Line
open import TernaryCoefficientTower using (Coeff; module Coeff; module Lower; iterate)
open import RaiseFirstPower using (Loops)

opaque
  reduce : (k n : ℕ) {Y : Pointed₀} → (coHomK-ptd (suc (k + n)) →∙ Y) →
    coHomK-ptd (suc n) →∙ Loops k Y
  reduce zero n f = f
  reduce (suc k) n f = reduce k n (step (suc (k + n)) f)

opaque
  unfolding iterate reduce
  coefficient : (k n : ℕ) {Y : Pointed₀} (a : Coeff (suc k + n) Y) →
    reduce (suc k) n (Coeff.op a) ≡ Coeff.op (iterate n (suc k) a)
  coefficient zero n a = sym (pointed _ _ (Lower.D.loop a))
  coefficient (suc k) n a = cong (reduce (suc k) n)
    (sym (pointed _ _ (Lower.D.loop a))) ∙ coefficient k n (Lower.next a)

three : (n : ℕ) {T : Pointed₀} → (coHomK-ptd (3 + n) →∙ T) →
  coHomK-ptd n →∙ Ω (Ω (Ω T))
three n f = step n (step (suc n) (step (2 + n) f))

abstract
  descend : (n : ℕ) {B T : Pointed₀} (u : B →∙ T) (f : coHomK-ptd (3 + n) →∙ B) →
    three n (u ∘∙ f) ≡ Ω→ (Ω→ (Ω→ u)) ∘∙ three n f
  descend n u f = cong (step n) (cong (step (suc n)) (natural (2 + n) u f)
    ∙ natural (suc n) (Ω→ u) (step (2 + n) f))
    ∙ natural n (Ω→ (Ω→ u)) (step (suc n) (step (2 + n) f))

module Calibration (T : Pointed₀) (a : Coeff 8 T) (r : Cube.Y →∙ T)
  (eq : r ∘∙ inject ≡ Coeff.op a) where
  module Six = Coeff (iterate 5 3 a)
  r₆ : Ω (Ω (Ω Cube.Y)) →∙ Ω (Ω (Ω T))
  r₆ = Ω→ (Ω→ (Ω→ r))
  opaque
    unfolding reduce
    base : r₆ ∘∙ Cube.op ≡ Six.op
    base = cong (r₆ ∘∙_) (sym Line.down) ∙ sym (descend 6 r inject)
      ∙ cong (three 6) eq ∙ coefficient 2 5 a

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

open import StemSeven.SphericalCartan using (source; cup)
opaque
  unfolding reduce
  compare : (k n m : ℕ) (T : Pointed₀) (f : source k n →∙ T) (g : source k m →∙ T)
    (v : coHomK (suc n)) (w : coHomK (suc m)) →
    fst (reduce (suc k) n f) v ≡ fst (reduce (suc k) m g) w →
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
