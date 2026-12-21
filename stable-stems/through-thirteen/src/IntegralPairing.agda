{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module IntegralPairing where

-- Realize a mod-two class on two letters by an integral class on
-- the loop space. The dimension bounds provide the lift and the
-- two nullhomotopies required by the ordered-pair construction.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (fiber)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Nat
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.HITs.Sn using (S₊; S₊∙; sphereConnected)
open import Cubical.HITs.Susp using (toSusp)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Connected
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.Int using (ℤAbGroup)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤ/2-elim; ℤ→Fin; isHomℤ→Fin)
open import Cubical.Homotopy.EilenbergMacLane.Base
open import Cubical.Homotopy.EilenbergMacLane.Properties
import SyntheticGeometry.Cellular.HomotopyDimension as Dim
open import SyntheticGeometry.Cellular.DimensionFibrations using (sigma-dimension)
import LoopPairing
import CoefficientLifting

parity : AbGroupHom ℤAbGroup ℤ/2
parity = ℤ→Fin 1 , isHomℤ→Fin 1
onto : (y : fst ℤ/2) → T.∥ fiber (fst parity) y ∥₁
onto = ℤ/2-elim T.∣ pos 0 , refl ∣₁ T.∣ pos 1 , refl ∣₁
module Reduction = CoefficientLifting.Along parity onto

module At (r : ℕ) where
  n = suc r
  m = n + n
  X = S₊∙ n
  Y = Ω (S₊∙ (suc n))
  Z = EM∙ ℤAbGroup (suc m)
  A = EM ℤAbGroup m
  D = S₊ n × S₊ n
  σ = toSusp X
  pair : D → typ Y
  pair (x , y) = σ x ∙ σ y
  ρ = Reduction.ρ m
  e : Iso A (typ (Ω Z))
  e = Iso-EM-ΩEM+1 m
  module L = LoopPairing.On X (isConnectedSubtr 2 r
    (subst (λ j → isConnected j (S₊ n)) (+-comm 2 r) (sphereConnected n)))

  Realizes : (D → EM ℤ/2 m) → Type₀
  Realizes f = Σ[ u ∈ (typ Y → A) ] ((z : D) → ρ (u (pair z)) ≡ f z)

  abstract
    side : (v : S₊ n → A) → T.∥ ((x : S₊ n) → Iso.fun e (v x) ≡ refl) ∥₁
    side v = T.map (λ h x → cong (Iso.fun e) (h x) ∙ EM→ΩEM+1-0ₖ m)
      (Dim.sphere n (λ x → v x ≡ 0ₖ m) λ x →
        isConnectedPath (suc n) (isConnectedSubtr (2 + n) r
          (subst (λ j → isConnected j A) (sym (+-suc r (suc n) ∙ cong suc (+-suc r n)))
            (isConnectedEM m))) _ _)

    realize : (f : D → EM ℤ/2 m) → T.∥ Realizes f ∥₁
    realize f = T.rec T.squash₁ (λ { (v , p) →
      T.map2 (λ l h →
        let module J = L.With Z A e (λ x y → v (x , y)) l h
        in J.read , λ z → cong ρ (J.on-two (fst z) (snd z)) ∙ funExt⁻ p z)
          (side (λ y → v (pt X , y))) (side (λ x → v (x , pt X))) })
      (Reduction.lifts m (sigma-dimension n n (Dim.sphere n) (λ _ → Dim.sphere n)) f)
