{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.DetectedThird where

-- Insert an order-three coextension into the six-skeleton and
-- test its image in the ten-skeleton against the extended collapse.
open import Cubical.Foundations.Prelude hiding (J)
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Pointed
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn; sphereConnected)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.Truncation as Tr
import Cubical.HITs.Pushout as P
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Group.Base
open import StemSeven.EnhancedChain using (Enhanced)
open import StemSeven.CellCollapse
open import StemSeven.ThirdSurvival using (Exact; J; survive)
open import StemSeven.SeventhLoops using (L; module Sphere; module Read)
import StemSeven.MiddleDegree as D
import StemSeven.ThirdCoextension as C
import StemSeven.LiftSix as Lift
import StemSeven.SixDetector as U

Seed = Σ[ a ∈ fst C.G ] Exact C.G a

private
  conn : {A B : Type₀} (u : A → B) → isConnected 1 A → isConnected 2 B →
    isConnected 2 (P.cofib u)
  conn u ca cb = isConnectedCofib 0 (isConnectedFunCancel' u (λ _ → tt) 1
    (isConnected→isConnectedFun 2 cb) (isConnected→isConnectedFun 1 ca))

module For (c : Enhanced) where
  open Enhanced c
  module X = U.For c
  module M = D.On t r₆ e₆ r₈ e₈
  Y = P.cofib∙ a₉
  G = π'Gr 8 Y
  Detected = Σ[ f ∈ (typ Y → L) ] Σ[ z ∈ fst G ] Exact J (fst (Read.Along.read 8 Y f) z)
  private
    abstract
      connected₁₀ : isConnected 2 (typ Y)
      connected₁₀ = conn a₉ (isConnectedSubtr 1 9 (sphereConnected 9))
        (conn a₈ (isConnectedSubtr 1 8 (sphereConnected 8))
        (conn a₇ (isConnectedSubtr 1 7 (sphereConnected 7))
        (conn a₆ (isConnectedSubtr 1 6 (sphereConnected 6))
        (conn a₅ (isConnectedSubtr 1 5 (sphereConnected 5))
        (conn a₄ (isConnectedSubtr 1 4 (sphereConnected 4))
        (conn a₃ (isConnectedSubtr 1 3 (sphereConnected 3))
        (isConnectedSubtr 2 2 (sphereConnected 3))))))))

      point : (f : typ Y → L) (z : S₊ 9 → typ Y) →
        Exact J (Sphere.value 8 (f ∘ z)) → T.∥ Detected ∥₁
      point f z e = Tr.rec T.squash₁ (λ p →
        T.∣ f , ST.∣ (z , p) ∣₂ , subst (Exact J) (Read.Along.natural 8 Y f (z , p)) e ∣₁)
        (fst (isConnectedPath 1 connected₁₀ (z (ptSn 9)) (pt Y)))

      obtain : (p : M.u (ptSn 5) ≡ ptSn 5) → C.Witness (M.u , p) → T.∥ Detected ∥₁
      obtain p w = T.rec T.squash₁ (λ { (y , e) →
        T.rec T.squash₁ (λ { (s , q) →
        T.rec T.squash₁ (λ { (f , r') →
        point f (X.incl ∘ s ∘ fst y) (subst (Exact J) (sym (cong (Sphere.value 8)
          (funExt λ z → r' (s (fst y z)) ∙ cong (U.times ∘ U.δ) (q (fst y z)))))
          (survive Lift.d8 Lift.degree (C.projection (M.u , p) ∘∙ y) e)) })
        X.exists }) (Lift.For.splitting c) }) w

  abstract
    detect : Seed → T.∥ Detected ∥₁
    detect (a , h , nz) = T.rec T.squash₁ (λ { (p , d) →
      obtain p (C.exists (M.u , p) d a h nz) }) M.degree₃
