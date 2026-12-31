{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module MooreSuspendedComparison where

-- A comparison with M(d,p) suspends to one with M(d+r,p).
-- The quotient need only agree up to equivalence of unpointed spaces.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Equiv using (_≃_; compEquiv; invEquiv; idEquiv)
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_)
open import Cubical.HITs.Susp using (Susp; Susp^'; suspFun; north)
import Cubical.HITs.PropositionalTruncation as T
open import StemSeven.NineRunExcision using (up; quotient)
open import PrimeCofibreTransfer using (Comparison)
open import MooreUnitLayers using (module By)
open import MooreCyclic using (module Model)
open import EnhancedDegrees using (suspend-degree; suspend-map)
import MooreOrientation
import SuspendedComparison as C

private
  point : (j : ℕ) {Y : Type₀} → Y → Susp^' j Y
  point zero t = t
  point (suc j) t = north

abstract
  raise : (r p : ℕ) {X Y : Type₀} (x : X) (f : X → Y) → Comparison p f → Comparison p (up r f)
  raise zero p x f c = c
  raise (suc r) p x f c = C.At.once (point r x) (up r f) p (raise r p x f c)
private
  module MooreShift (m k : ℕ) where
    module A = Model m (suc k) using (Y; g; mark)
    module B = Model (suc m) (suc k) using (Y; g; mark)
    module O = MooreOrientation.At (2 + m) k using (orient)
    abstract
      step : T.∥ Susp (typ A.Y) ≃ typ B.Y ∥₁
      step = T.map2 (λ e h → compEquiv (invEquiv (quotient 1 (fst A.g) (idEquiv _)))
                        (compEquiv e (invEquiv h)))
        (O.orient (suspend-map 1 (suc m) A.g) (suspend-degree 1 (suc m) (suc k) A.g A.mark))
        (O.orient B.g B.mark)

Maps : (m k p : ℕ) → Type₀ → Type₁
Maps m k p X = T.∥ Σ[ q ∈ (X → typ (Model.Y m (suc k))) ] Comparison p q ∥₁

abstract
  shift : (r m k p : ℕ) {X : Type₀} (x : X) → Maps m k p X → Maps (r + m) k p (Susp^' r X)
  shift zero m k p x c = c
  shift (suc r) m k p x c = T.map2 (λ { (q , a) e → fst e ∘ suspFun q ,
      By.combine p (suspFun q) (fst e)
        (C.At.once (point r x) q p a) (By.change p e) })
      (shift r m k p x c) (MooreShift.step (r + m) k)
