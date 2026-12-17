{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TripleSphereFibre where

-- The fibre of the degree-three map in dimension eleven.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed using (Pointed₀; id∙; _→∙_)
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Homotopy.Loopspace using (Ω; Ω^_)
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; 1π'; ∙Π)
open import Cubical.Homotopy.Group.LES using (module π'LES)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)

three : S₊∙ 11 →∙ S₊∙ 11
three = ∙Π (id∙ (S₊∙ 11)) (∙Π (id∙ (S₊∙ 11)) (id∙ (S₊∙ 11)))

module F = π'LES three

X Y : Pointed₀
X = (Ω^ 4) F.fib
Y = Ω X

Period : ℕ → ℕ → Pointed₀ → Type₀
Period d n Z = (x : π' (suc n) Z) → pos d ℤ[ π'Gr n Z ]· x ≡ 1π' (suc n)
