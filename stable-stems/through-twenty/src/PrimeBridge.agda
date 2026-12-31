{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module PrimeBridge where

-- Compare A ← X → B and transport the result across a group
-- equivalence. The arrows are required to induce isomorphisms on
-- cohomology only with coefficients killed by p.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; _+_; _·_)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.Unit using (tt)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.Truncation as Tr
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Group.Base using (π'Gr; π'-comm)
open import Cubical.Algebra.Group.Base using (Group₀)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.Subgroup using (kerGroup≡)
open import LoopDetection using (Killed)
open import StemSeven.TorsionTransfer using (Comm; module Torsion; Inverse)
open import PrimeCofibreTransfer using (Comparison; module On)
open import PrimeTransfer using (Reduced; module Along)
import MultipleLift

Part : ℕ → (G : Group₀) → Comm G → Group₀ → Type₀
Part p G c D = Reduced p G × GroupEquiv D (Torsion.group G c p)

module Over (n p : ℕ) {A X B : Pointed₀}
  (a : isConnected 5 (typ A)) (x : isConnected 4 (typ X))
  (b : isConnected 3 (typ B))
  (q : typ X → typ A) (eq : Comparison p q)
  (f : X →∙ B) (conn : isConnectedFun 4 (fst f)) (ef : Comparison p (fst f))
  (m : ℕ) (i : Inverse p m) (bound : Killed (p · m) (π'Gr (4 + n) A))
  (low : Killed p (π'Gr (3 + n) A))
  {G : Group₀} (c : Comm G) (r : GroupEquiv (π'Gr (3 + n) B) G) where

  private
    D = π'Gr (3 + n) A
    ca = π'-comm (2 + n) {A = A}
    cb = π'-comm (2 + n) {A = B}
    cx = π'-comm (2 + n) {A = X}
    module U = Torsion D ca p
    module V = On p n f b (conn (pt B)) ef

    abstract
      all : GroupEquiv U.group D
      all = BijectionIsoToGroupEquiv (bijIso proj (λ z e → kerGroup≡ U.scale e)
        (λ z → T.∣ (z , low z) , refl ∣₁))
        where
        proj : GroupHom U.group D
        proj = fst , makeIsGroupHom (λ _ _ → refl)

      connected : isConnectedFun 4 q
      connected = isConnectedFunCancel' q (λ _ → tt) 4 (isConnected→isConnectedFun 5 a)
        (isConnected→isConnectedFun 4 x)

    module Point (e : q (pt X) ≡ pt A) where
      module L = On p n {A = X} {B = A} (q , e) (isConnectedSubtr 3 2 a) (connected (pt A)) eq
      module H = Along p cx ca L.h L.divide (L.Back.reverse m i bound (λ z _ → low z))
      module K = Along p cx cb V.h V.divide (L.Back.reverse m i bound (λ z _ → low z))
      module J = Along p cb c (GroupEquiv→GroupHom r) (MultipleLift.By.equivalence p r) K.target
      answer : Part p G c D
      answer = J.target , compGroupEquiv (invGroupEquiv (compGroupEquiv H.equivalence all))
        (compGroupEquiv K.equivalence J.equivalence)

  abstract
    result : T.∥ Part p G c D ∥₁
    result = Tr.rec T.squash₁ (λ e → T.∣ Point.answer e ∣₁)
      (fst (isConnectedPath 1 (isConnectedSubtr 2 3 a) (q (pt X)) (pt A)))
