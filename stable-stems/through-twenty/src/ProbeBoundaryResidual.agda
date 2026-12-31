{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module ProbeBoundaryResidual where

-- The high comparison survives addition of a residual loop.
-- Comparison on the product with the marked cone, before pulling back,
-- also fixes the first two tracks of the next stage.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Homotopy.Loopspace using (Ω; Ω→)
open import MarkedAdjointBoundary using (boundary)

private module ProbeBoundaryShift where
  -- Adding the loop of a map on the right leaves its boundary unchanged.
  -- The sign of this boundary is the one used for loop incidences.

  open import Cubical.Foundations.GroupoidLaws using (rUnit; symDistr)

  abstract
    shift : {X L : Pointed₀} (p : X →∙ L) (h : typ (Ω L)) (y : typ (Ω X)) →
      fst (boundary p) (h ∙ fst (Ω→ p) y) ≡ fst (boundary p) h
    shift {X} {L} = →∙J {A = X} {B = typ L}
      (λ l p → (h : l ≡ l) (y : typ (Ω X)) →
        fst (boundary p) (h ∙ fst (Ω→ p) y) ≡ fst (boundary p) h) proof
      where
      proof : (f : typ X → typ L) →
        let q : X →∙ (typ L , f (pt X))
            q = f , refl
        in (h : f (pt X) ≡ f (pt X)) (y : typ (Ω X)) →
          fst (boundary q) (h ∙ fst (Ω→ q) y) ≡ fst (boundary q) h
      proof f h y = cong pack
        (cong sym (sym (rUnit _) ∙ cong (h ∙_) (sym (doubleCompPath-filler refl (cong f y) refl)))
          ∙ symDistr h (cong f y))
        ∙ (λ i → y (~ i) , compPath-filler' (sym (cong f y)) (sym h) (~ i))
        ∙ cong pack (cong sym (rUnit h))
        where
        pack : f (pt X) ≡ f (pt X) → typ (fiber∙ {A = X} {B = typ L , f (pt X)} (f , refl))
        pack u = pt X , u

open import Cubical.Foundations.Pointed.Homogeneous using (isHomogeneousPath; →∙Homogeneous≡)
open import Cubical.Foundations.GroupoidLaws using (rUnit)
open import Cubical.Data.Nat using (suc)
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.Data.Unit using (tt)
open import Cubical.Homotopy.Connected using (isConnected; isConnectedPath; isConnectedPathP; isConnectedSubtr)
import Cubical.HITs.PropositionalTruncation as T
open import HopfInvariantOne.Geometry.DeloopConnectivity using (connected-sigma)
open import HopfInvariantOne.Geometry.ProductCohomologyRange using (Product∙)
open import SyntheticGeometry.Cellular.HomotopyDimension using (inhabited)
open import MarkedSecondLayer using (O; L; H; pad; low; module Projection; module Cut)
open import ProbeTopMismatch using (A; up; connected; join)
open import LoopFiberBoundary using (proj)
import PointedProjectionMono as Mono

private
  abstract
    combine : (u v : typ (Ω H)) → fst pad (u ∙ v) ≡ fst pad u ∙ fst pad v
    combine u v t j i = each i t j
      where
      each : (i : Fin 11) → Path (pt L i ≡ pt L i)
        (λ j → fst pad (u ∙ v) j i) (λ j → (fst pad u ∙ fst pad v) j i)
      each (0 , tt) = rUnit refl
      each (1 , tt) = rUnit refl
      each (2 , tt) = rUnit refl
      each (suc (suc (suc i)) , t) = refl

module Given {X : Pointed₀} (p : X →∙ L) (o : fiber∙ p →∙ O) (c : isConnected 3 (typ (fiber∙ p))) where
  module J = Projection p o

  module At (C : Pointed₀) (c₀ : isConnected 50 (typ C)) (u : C →∙ Ω X) where
    module N = Cut C c₀
    private module G = J.From C c₀ u using (upper)
    D = Product∙ A C
    one : D →∙ Ω H
    one = up ∘∙ (fst , refl)
    two : D →∙ Ω H
    two = G.upper ∘∙ (snd , refl)
    private
      abstract
        con : isConnected 50 (typ D)
        con = connected-sigma 50 (isConnectedSubtr 50 11 connected) (λ _ → c₀)

        cancel : (d : typ D) →
          fst (proj o ∘∙ (J.letter ∘∙ join one two)) d ≡ fst (proj o ∘∙ (J.letter ∘∙ one)) d
        cancel d = cong (λ z → fst z (fst (join one two) d)) J.reads
          ∙ cong (fst (boundary p)) (combine (fst one d) (fst two d)
            ∙ cong (fst pad (fst one d) ∙_) (cong (λ h → fst h (snd d)) (N.split (Ω→ p ∘∙ u))))
          ∙ ProbeBoundaryShift.shift p (fst pad (fst one d)) (fst u (snd d))
          ∙ cong (λ z → fst z (fst one d)) (sym J.reads)

    -- A pointed path lifting the prescribed geometric homotopy is
    -- determined up to a higher path when the target is 4-connected.
    private
      a = proj o ∘∙ (J.letter ∘∙ join one two)
      b = proj o ∘∙ (J.letter ∘∙ one)
      at : I → Type
      at i = cancel (pt D) i ≡ pt (fiber∙ p)

    Coherence : Type
    Coherence = PathP at (snd a) (snd b)

    abstract
      possible : T.∥ Coherence ∥₁
      possible = inhabited (isConnectedPathP 1 {A = at}
        (isConnectedPath 2 c _ _) (snd a) (snd b))

      unique : isConnected 4 (typ (fiber∙ p)) → (u v : Coherence) → T.∥ u ≡ v ∥₁
      unique e = λ u v → inhabited (isConnectedPath 1
        (isConnectedPathP 2 {A = at} (isConnectedPath 3 e _ _) (snd a) (snd b)) u v)

      using-track : Coherence → J.letter ∘∙ join one two ≡ J.letter ∘∙ one
      using-track u = Mono.mono {T = D} 50 con low o _ _
        (λ i → (λ z → cancel z i) , u i)

      remove : T.∥ J.letter ∘∙ join one two ≡ J.letter ∘∙ one ∥₁
      remove = T.map using-track possible

      translate : {Y : Pointed₀} (r : Y →∙ A) (t : Y →∙ C) → Coherence →
        J.letter ∘∙ join (up ∘∙ r) (G.upper ∘∙ t) ≡ (J.letter ∘∙ up) ∘∙ r
      translate {Y} r t u =
        cong (J.letter ∘∙_) (→∙Homogeneous≡ (isHomogeneousPath _ _) refl)
        ∙ sym (∘∙-assoc J.letter (join one two) pair)
        ∙ cong (_∘∙ pair) (using-track u) ∙ ∘∙-assoc J.letter one pair
        ∙ cong (J.letter ∘∙_) (→∙Homogeneous≡ (isHomogeneousPath _ _) refl)
        ∙ sym (∘∙-assoc J.letter up r)
        where
        pair : Y →∙ D
        pair = (λ y → fst r y , fst t y) , λ j → snd r j , snd t j

      along : {Y : Pointed₀} (h : Y →∙ Ω H) (r : Y →∙ A) (t : Y →∙ C) →
        h ≡ join (up ∘∙ r) (G.upper ∘∙ t) →
        T.∥ J.letter ∘∙ h ≡ (J.letter ∘∙ up) ∘∙ r ∥₁
      along h r t e = T.map (λ u → cong (J.letter ∘∙_) e ∙ translate r t u) possible
