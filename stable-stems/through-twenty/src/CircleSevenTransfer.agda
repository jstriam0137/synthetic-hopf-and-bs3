{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module CircleSevenTransfer where

-- For coefficients prime to 2, 3 and 5, the only surviving pair
-- through incidence ten is the pair of incidence seven. The map
-- to the whole filtration need only induce the same cohomology.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Function using (_∘_; idfun)
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Data.Nat using (ℕ; _+_)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Connected
open import Cubical.HITs.Sn using (S₊∙)
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom)
open import Cubical.Algebra.Group.MorphismProperties using (GroupEquiv→GroupHom)
open import StemSeven.TorsionTransfer using (Inverse; compose)
open import StemSeven.MooreJamesCell using (R)
open import HopfKernel.AttachmentKernel using (post-surjective)
open import PrimeCofibreTransfer using (Comparison)
open import MooreUnitLayers using (Trivial; module By)
open import RelativeMultiple using (Divisible)
open import DivisibleExtension using (quotient)
open import FourteenThirdCircle using (module On)
import CircleReadback
import MooreCyclic
import NineIncidence as Nine
import DivisibleComparison

module Seven = MooreCyclic.Model 11 7

module At (p : ℕ) (u : Inverse p 2) (v : Inverse p 3) (w : Inverse p 5) (s : Nine.Model) where
  module J = On s
  open J.Seven using (X; U; f; conn; support)
  private
    Supported = Σ[ q ∈ (typ X → typ Seven.Y) ] Comparison p q
    abstract
      small : Trivial p J.A₆.B
      small = J.B₆.erase p (compose {m = 2} {n = 3} u v) (J.B₅.erase p w
        (J.At.first p u v (compose {m = 2} {n = 2} u u)))

      change : Comparison p f
      change = J.At.last p (compose {m = 2} {n = 4} u (compose {m = 2} {n = 2} u u))
        (compose {m = 3} {n = 3} v v)

  module In (n : ℕ) (low : isContr (fst (π'Gr (3 + n) Seven.Y))) (high : isContr (fst (π'Gr (4 + n) Seven.Y))) where
    abstract
      next : {B : Pointed₀} (h : U →∙ B) → isConnected 3 (typ B) →
        isConnectedFun 4 (fst h) → Comparison p (fst h) → Divisible p (π'Gr (4 + n) B)
      next {B} h c k l x = T.rec {A = Supported} T.squash₁ (λ { (q , a) →
        DivisibleComparison.From.target n p {A = Seven.Y} {X = X} {B = B}
          support J.A₇.next c q a (fst h ∘ f , snd h)
          (isConnectedComp (fst h) f 4 k conn) (By.combine p f (fst h) change l) low high x })
        (J.B₇.retain p small)

      middle : Divisible p (π'Gr (4 + n) U)
      middle x = T.rec {A = Supported} T.squash₁ (λ { (q , a) →
        DivisibleComparison.From.target n p {A = Seven.Y} {X = X} {B = U}
          support J.A₇.next (isConnectedSubtr 3 1 J.A₉.next) q a
          (f , refl) conn change low high x }) (J.B₇.retain p small)

module Read (n p : ℕ) (U : Pointed₀) (i : typ U → R) (c : isConnectedFun (5 + n + 1) i) where
  private
    Last : Pointed₀
    Last = R , i (pt U)
    into : U →∙ Last
    into = i , refl
    e = CircleReadback.On.equivalence (1 + n) Last (idfun _) isConnectedId
  abstract
    surject : Divisible p (π'Gr (4 + n) U) → Divisible p (π'Gr (5 + n) (S₊∙ 3))
    surject a = quotient p (GroupEquiv→GroupHom e) (λ x → T.∣ invEq (fst e) x , secEq (fst e) x ∣₁)
      (quotient p (π'∘∙Hom (4 + n) into) (post-surjective (4 + n) into c) a)
