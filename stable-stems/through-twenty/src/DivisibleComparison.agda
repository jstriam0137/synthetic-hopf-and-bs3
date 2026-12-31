{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module DivisibleComparison where

-- Compare πₙ through a common source. Divisibility in degree n
-- descends through a comparison when the preceding group has no
-- higher p-power extensions.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc; _+_; _·_)
open import Cubical.Data.Unit using (tt)
open import Cubical.Functions.Embedding using (isEquiv→isEmbedding)
import Cubical.HITs.Truncation as Tr
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Group.Base using (π'Gr; π'-comm)
open import Cubical.Homotopy.Group.LES using (module π'LES)
open import RelativeMultiple using (Divisible; Killed)
open import StemSeven.TorsionTransfer using (Inverse)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import FibreCohomology using (fibre)
open import PrimeCofibreTransfer using (Comparison; module On)
import DivisibleExtension
import MultipleDetection
open import PrimeTransfer using (Reduced; module Along)

module Through (n p : ℕ) {A X B : Pointed₀}
  (a : isConnected 5 (typ A)) (x : isConnected 4 (typ X))
  (b : isConnected 3 (typ B))
  (q : typ X → typ A) (eq : Comparison p q)
  (f : X →∙ B) (conn : isConnectedFun 4 (fst f)) (ef : Comparison p (fst f))
  (m : ℕ) (u : Inverse p m)
  (low : Reduced p (π'Gr (3 + n) A))
  (bound : Killed (p · m) (π'Gr (4 + n) A)) (high : Divisible p (π'Gr (4 + n) A)) where

  private
    module Q = π'LES f
    module V = MultipleDetection.By.On p Q.fib (conn (pt B))
    module D = DivisibleExtension.At p (Q.A→B (4 + n)) (Q.B→fib (3 + n))
      (Q.fib→A (3 + n)) (Q.A→B (3 + n)) (π'-comm (3 + n) {A = B})
      (Q.Ker-B→fib⊂Im-A→B (3 + n)) (Q.Im-B→fib⊂Ker-fib→A (3 + n))
      (Q.Ker-fib→A⊂Im-B→fib (3 + n)) (Q.Im-fib→A⊂Ker-A→B (3 + n))

    abstract
      connected : isConnectedFun 4 q
      connected = isConnectedFunCancel' q (λ _ → tt) 4 (isConnected→isConnectedFun 5 a)
        (isConnected→isConnectedFun 4 x)

      relative : Divisible p (π'Gr (3 + n) Q.fib)
      relative = V.L.At.divide (suc n) (V.vanishing (suc n) (λ E k → fibre (fst f)
        b E (4 + n) (isEquiv→isEmbedding (ef E k (5 + n))) (pt B)))

    module At (e : q (pt X) ≡ pt A) where
      module L = On p n {A = X} {B = A} (q , e) (isConnectedSubtr 3 2 a) (connected (pt A)) eq
      module H = On p (suc n) {A = X} {B = A} (q , e) (isConnectedSubtr 3 2 a) (connected (pt A)) eq
      module R = On p n f b (conn (pt B)) ef
      module F = Along p (π'-comm (2 + n) {A = X}) (π'-comm (2 + n) {A = B}) R.h R.divide
        (L.Back.reverse m u bound low)
      abstract
        source : Divisible p (π'Gr (4 + n) X)
        source y = T.rec T.squash₁ (λ { (v , t) →
          T.map (λ { (z , s , _) → z , s }) (H.divide y v t) }) (high (fst H.h y))

        target : Divisible p (π'Gr (4 + n) B)
        target = D.divide source relative F.reflect

  abstract
    target : Divisible p (π'Gr (4 + n) B)
    target y = Tr.rec T.squash₁ (λ e → At.target e y)
      (fst (isConnectedPath 1 (isConnectedSubtr 2 3 a) (q (pt X)) (pt A)))

module From (n p : ℕ) {A X B : Pointed₀}
  (a : isConnected 5 (typ A)) (x : isConnected 4 (typ X))
  (b : isConnected 3 (typ B))
  (q : typ X → typ A) (eq : Comparison p q)
  (f : X →∙ B) (conn : isConnectedFun 4 (fst f)) (ef : Comparison p (fst f))
  (low : isContr (fst (π'Gr (3 + n) A))) (high : isContr (fst (π'Gr (4 + n) A))) where

  abstract
    target : Divisible p (π'Gr (4 + n) B)
    target = Through.target n p {A = A} {X = X} {B = B} a x b q eq f conn ef 1
      (1 , λ G y _ → GroupStr.·IdR (snd G) _ ∙ GroupStr.·IdR (snd G) y)
      (λ _ _ → isContr→isProp low _ _) (λ _ → isContr→isProp high _ _)
      (λ y → T.∣ fst high , isContr→isProp high _ y ∣₁)
