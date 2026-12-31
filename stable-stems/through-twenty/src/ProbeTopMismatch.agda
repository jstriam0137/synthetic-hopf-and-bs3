{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module ProbeTopMismatch where

-- A discrepancy above the sixth column factors through a 61-connected
-- space. Its leading coordinate is the first of the residual loops.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous using (isHomogeneousPath; →∙Homogeneous≡)
open import Cubical.Foundations.GroupoidLaws using (lCancel; lUnit; rUnit; assoc)
open import Cubical.Data.Nat using (suc; _+_)
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.Data.Unit using (tt)
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Connected using (isConnected; isConnectedPath; isConnectedSubtr)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isConnectedEM)
open import HopfInvariantOne.Geometry.FiniteEMConnectivity using (finite-product-connected)
open import MarkedSecondLayer using (K; H; d)

T : Pointed₀
T = ((i : Fin 4) → typ (K (d (7 + fst i)))) , (λ i → pt (K (d (7 + fst i))))
A = Ω T

abstract
  connected : isConnected 61 (typ A)
  connected = isConnectedPath 61 (finite-product-connected 62 (λ i → typ (K (d (7 + fst i)))) conn) _ _
    where
    conn : (i : Fin 4) → isConnected 62 (typ (K (d (7 + fst i))))
    conn (0 , tt) = isConnectedEM 61
    conn (1 , tt) = isConnectedSubtr 62 1 (isConnectedEM 62)
    conn (2 , tt) = isConnectedSubtr 62 3 (isConnectedEM 64)
    conn (3 , tt) = isConnectedSubtr 62 15 (isConnectedEM 76)

up : A →∙ Ω H
fst up u j (0 , tt) = pt H (0 , tt)
fst up u j (1 , tt) = pt H (1 , tt)
fst up u j (2 , tt) = pt H (2 , tt)
fst up u j (3 , tt) = pt H (3 , tt)
fst up u j (suc (suc (suc (suc i))) , t) = u j (i , t)
snd up _ j (0 , tt) = pt H (0 , tt)
snd up _ j (1 , tt) = pt H (1 , tt)
snd up _ j (2 , tt) = pt H (2 , tt)
snd up _ j (3 , tt) = pt H (3 , tt)
snd up _ j (suc (suc (suc (suc i))) , t) = pt T (i , t)

down : Ω H →∙ A
fst down u j (i , t) = u j (4 + i , t)
snd down = refl

join : {Y : Pointed₀} → (Y →∙ Ω H) → (Y →∙ Ω H) → Y →∙ Ω H
join f g = (λ y → fst f y ∙ fst g y) , cong₂ _∙_ (snd f) (snd g) ∙ sym (rUnit refl)

private
  cancel : {Y : Type} {y : Y} (p q : y ≡ y) → p ≡ (p ∙ sym q) ∙ q
  cancel p q = rUnit p ∙ cong (p ∙_) (sym (lCancel q)) ∙ assoc _ _ _

module On {Y : Pointed₀} (f g : Y →∙ Ω H) where
  private
    h : Y →∙ Ω H
    h = join f ((λ y → sym (fst g y)) , cong sym (snd g))

  residual = down ∘∙ h

  first : Fin 4 → Fin 8
  first (0 , tt) = 0 , tt
  first (1 , tt) = 1 , tt
  first (2 , tt) = 2 , tt
  first (3 , tt) = 3 , tt

  track : (y : typ Y) (i : Fin 8) → Type
  track y i = Path (pt H i ≡ pt H i) (λ j → fst f y j i) (λ j → fst g y j i)

  abstract
    split : ((y : typ Y) (i : Fin 4) → track y (first i)) →
      f ≡ join (up ∘∙ residual) g
    split t = →∙Homogeneous≡ (isHomogeneousPath _ _) (funExt λ y r j i → each y i r j)
      where
      each : (y : typ Y) (i : Fin 8) →
        Path (pt H i ≡ pt H i) (λ j → fst f y j i) (λ j → fst (join (up ∘∙ residual) g) y j i)
      each y (0 , tt) = t y (0 , tt) ∙ lUnit _
      each y (1 , tt) = t y (1 , tt) ∙ lUnit _
      each y (2 , tt) = t y (2 , tt) ∙ lUnit _
      each y (3 , tt) = t y (3 , tt) ∙ lUnit _
      each y (suc (suc (suc (suc i))) , r) = cancel _ _
