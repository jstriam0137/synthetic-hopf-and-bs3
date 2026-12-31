{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module ProbeHighResidual where

-- The seventh comparison path raises the connectivity of the
-- residual to 62. Pulling back a null of degree 60 from this
-- factor therefore creates no choice of track.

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

open import ProbeTopMismatch using (A; up; join)

T : Pointed₀
T = ((i : Fin 3) → typ (K (d (8 + fst i)))) , (λ i → pt (K (d (8 + fst i))))
Tail = Ω T

abstract
  connected : isConnected 62 (typ Tail)
  connected = isConnectedPath 62 (finite-product-connected 63 (λ i → typ (K (d (8 + fst i)))) conn) _ _
    where
    conn : (i : Fin 3) → isConnected 63 (typ (K (d (8 + fst i))))
    conn (0 , tt) = isConnectedEM 62
    conn (1 , tt) = isConnectedSubtr 63 2 (isConnectedEM 64)
    conn (2 , tt) = isConnectedSubtr 63 14 (isConnectedEM 76)

include : Tail →∙ A
fst include r i (0 , tt) = pt (K (d 7))
fst include r i (suc j , t) = r i (j , t)
snd include u i (0 , tt) = pt (K (d 7))
snd include u i (suc j , t) = pt T (j , t)

down : Ω H →∙ Tail
fst down u j (i , t) = u j (5 + i , t)
snd down = refl

private
  cancel : {Y : Type} {y : Y} (p q : y ≡ y) → p ≡ (p ∙ sym q) ∙ q
  cancel p q = rUnit p ∙ cong (p ∙_) (sym (lCancel q)) ∙ assoc _ _ _

module On {Y : Pointed₀} (f g : Y →∙ Ω H) where
  private
    h : Y →∙ Ω H
    h = join f ((λ y → sym (fst g y)) , cong sym (snd g))

  tail = down ∘∙ h
  residual = include ∘∙ tail

  first : Fin 5 → Fin 8
  first (0 , tt) = 0 , tt
  first (1 , tt) = 1 , tt
  first (2 , tt) = 2 , tt
  first (3 , tt) = 3 , tt
  first (4 , tt) = 4 , tt

  track : (y : typ Y) (i : Fin 8) → Type
  track y i = Path (pt H i ≡ pt H i) (λ j → fst f y j i) (λ j → fst g y j i)

  abstract
    split : ((y : typ Y) (i : Fin 5) → track y (first i)) →
      f ≡ join (up ∘∙ residual) g
    split t = →∙Homogeneous≡ (isHomogeneousPath _ _) (funExt λ y r j i → each y i r j)
      where
      each : (y : typ Y) (i : Fin 8) →
        Path (pt H i ≡ pt H i) (λ j → fst f y j i) (λ j → fst (join (up ∘∙ residual) g) y j i)
      each y (0 , tt) = t y (0 , tt) ∙ lUnit _
      each y (1 , tt) = t y (1 , tt) ∙ lUnit _
      each y (2 , tt) = t y (2 , tt) ∙ lUnit _
      each y (3 , tt) = t y (3 , tt) ∙ lUnit _
      each y (4 , tt) = t y (4 , tt) ∙ lUnit _
      each y (suc (suc (suc (suc (suc i)))) , r) = cancel _ _
