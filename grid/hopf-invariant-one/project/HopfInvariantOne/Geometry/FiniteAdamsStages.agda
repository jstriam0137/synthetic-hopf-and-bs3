{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.FiniteAdamsStages where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc; zero; _+_; +-comm; +-suc)
open import Cubical.Data.Nat.Order using (_≤_; _<_; ≤-trans; ≤-sucℕ; ≤-+ˡ; suc-≤-suc; ≤SumLeft; ≤SumRight; pred-≤-pred)
open import Cubical.Data.Nat.Order.Inductive using (<ᵗ→<)
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.Data.Unit using (Unit; tt)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.HITs.Sn.Properties using (sphereConnected)
open import Cubical.Homotopy.Connected using (isConnected)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomFun∙; 0ₕ∙)
import Cubical.HITs.PropositionalTruncation as PT
open import HopfInvariantOne.Geometry.FiniteEMTower using (EMCoordinates; Observations; module Stage)
open import HopfInvariantOne.Geometry.FiniteEMConnectivity using (connected-type-≤)
import HopfInvariantOne.Geometry.BoundedFiniteAdamsTower as Build

module Window (base w : ℕ) (room : w ≤ base) where
  module T = Build.Window base w room using (a; Connected; Finite; Tower; module Next; sphere; sphere-finite)
  record Layer (h : ℕ) (X : Pointed₀) : Type₀ where
    field
      L : EMCoordinates
      obs : Observations X L
      offset : Fin (EMCoordinates.count L) → ℕ
      within : (j : Fin (EMCoordinates.count L)) → offset j ≤ w
      degree : (j : Fin (EMCoordinates.count L)) → T.a (suc h) + offset j ≡ EMCoordinates.degree L j
      connected : T.Connected (suc h) X
    module S = Stage obs using (next; projection)
    Killed : ℕ → Type₀
    Killed d = (x : coHomRed d ℤ/2 X) → coHomFun∙ d S.projection x ≡ 0ₕ∙ d
    field
      kills : (r : ℕ) → r ≤ w → Killed (T.a (suc h) + r)
      kills-preceding : (r : ℕ) → r ≤ w → Killed (T.a h + r)
    k = h + base
    a = 2 + k
    weak : isConnected a (typ X)
    weak = connected-type-≤ a (suc a) ≤-sucℕ connected
    minimum : ∀ j → a ≤ EMCoordinates.degree L j
    minimum j = subst (a ≤_) (degree j) ≤SumLeft
    simple : ∀ j → 2 ≤ EMCoordinates.degree L j
    simple j = ≤-trans (k , +-comm k 2) (minimum j)
    upper : (r : ℕ) → r ≤ w → a + r ≤ suc k + suc k
    upper r ok = subst (a + r ≤_) (sym (+-suc (suc k) k)) (≤-+ˡ {k = a} (≤-trans ok (≤-trans room (≤SumRight {n = base} {k = h}))))
    stable : (r : ℕ) → r ≤ w → a + r < a + a
    stable r ok = ≤-trans (suc-≤-suc (upper r ok)) (≤-+ˡ {k = a} ≤-sucℕ)
  Tower : ℕ → Pointed₀ → Type₀
  Tower zero X = Unit
  Tower (suc h) X = Σ[ layer ∈ Layer h X ] Tower h (Layer.S.next layer)
  forget : (h : ℕ) (X : Pointed₀) (c : T.Connected h X) (f : T.Finite h X) → T.Tower h X c f → Tower h X
  forget zero X c f tree = tt
  forget (suc h) X c f (x , xs) = chosen , forget h A.S.next A.next-connected A.next-finite xs
    where
    module A = T.Next.Chosen h X c f x using (module S; module Obs; kills; kills-preceding; next-connected; next-finite)
    chosen : Layer h X
    Layer.L chosen = A.Obs.L
    Layer.obs chosen = A.Obs.observations
    Layer.offset chosen j = A.Obs.slot j .fst
    Layer.within chosen j = pred-≤-pred (<ᵗ→< (A.Obs.slot j .snd))
    Layer.degree chosen j = refl
    Layer.connected chosen = c
    Layer.kills chosen = A.kills
    Layer.kills-preceding chosen = A.kills-preceding
  abstract
    sphere : (h : ℕ) → PT.∥ Tower h (S₊∙ (T.a h)) ∥₁
    sphere h = PT.map (forget h (S₊∙ (T.a h)) (sphereConnected (T.a h)) (T.sphere-finite h)) (T.sphere h)
