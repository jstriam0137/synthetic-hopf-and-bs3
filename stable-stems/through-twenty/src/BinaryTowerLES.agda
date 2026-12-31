{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module BinaryTowerLES where

-- Passing information down a finite tower of elementary abelian
-- fibres. Only a single simultaneous halving is required at each step.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
import Cubical.Data.Empty
open import Cubical.Data.Nat using (ℕ; suc; zero; _+_)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.Base
open import Cubical.Homotopy.Group.LES using (module π'LES)
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms using (GroupHom; IsGroupHom; isInKer; isSurjective)
import HopfInvariantOne.Geometry.FiniteEMLifting as Lift
import HopfInvariantOne.Geometry.SphericalInitialLifts as Sphere
import HopfInvariantOne.Geometry.SphereInitialEMStage as Initial
open import FreeSteenrodLayer using (module Layer)
open import SteenrodChains using (Profile)
open import AdamsStage using (Spots; module State)
import SuspensionDoubling as Double
open IsGroupHom

open import DyadicPowers public using (module Op)

V : ℕ → Pointed₀ → Group₀
V k X = π'Gr k X

module Map {A B : Group₀} (p : GroupHom A B) where
  private module U = Op A
  private module W = Op B

  abstract
    div : isSurjective p → U.Halves → W.Halves
    div sur h y = T.rec T.squash₁ (λ u → T.map
      (λ v → fst p (fst v) , sym (pres· (snd p) (fst v) (fst v))
        ∙ cong (fst p) (snd v) ∙ snd u) (h (fst u))) (sur y)

    odd : ((x : fst A) → isInKer p x → U.twice x ≡ U.1g) → W.Odd → U.Halves → U.Odd
    odd ker old h x z = T.rec (U.is-set _ _) descend (h x)
      where
      px : isInKer p x
      px = old _ (sym (pres· (snd p) x x) ∙ cong (fst p) z ∙ pres1 (snd p))
      descend : (Σ[ y ∈ fst A ] U.twice y ≡ x) → x ≡ U.1g
      descend (y , e) = sym e ∙ ker y (old _ (sym (pres· (snd p) y y) ∙ cong (fst p) e ∙ px))

module SphereDouble (k : ℕ) {X : Pointed₀} (u : S₊∙ (2 + k) →∙ X) where
  abstract
    double : u ∘∙ Sphere.Initial.twice k ≡ ∙Π u u
    double = ∙Π∘∙ (suc k) (idfun∙ _) (idfun∙ _) u ∙ cong₂ ∙Π (∘∙-idˡ u) (∘∙-idˡ u)

module Elementary (P : Profile) (b : ℕ) where
  module E = Layer P b using (L; coordinates; Idx; at; m)
  open E using (L)
  abstract
    exponent : (k : ℕ) (x : fst (V (suc k) L)) →
      Op.twice (V (suc k) L) x ≡ Op.1g (V (suc k) L)
    exponent k = ST.elim (λ _ → ST.isSetPathImplicit) λ u →
      cong ST.∣_∣₂ (sym (SphereDouble.double k u))
        ∙ cong ST.∣_∣₂ (sym (∘∙-idʳ (u ∘∙ Sphere.Initial.twice k)))
        ∙ T.rec (ST.squash₂ _ _) (cong ST.∣_∣₂)
          (Lift.Coordinates.merely-null {L = E.coordinates} E.at (u ∘∙ Sphere.Initial.twice k)
            (λ i → cong ST.∣_∣₂ (sym (∘∙-assoc (E.at i) u (Sphere.Initial.twice k)))
              ∙ Double.At.Binary.zero-mod-two (S₊∙ (suc k)) (E.m i) ST.∣ E.at i ∘∙ u ∣₂))

module Observation (P : Profile) (b : ℕ) (X : Pointed₀) (o : Spots P b X) where
  module B = State P b X o using (module E; module S)
  module E = B.E using (L; m; Idx; coordinates)
  module S = B.S using (next; q; projection)
  module F = π'LES S.q using (A→B; fib→A; B→fib; Ker-A→B⊂Im-fib→A; Ker-B→fib⊂Im-A→B; Ker-fib→A⊂Im-B→fib)
  Y = S.next
  proj = F.fib→A
  Miss : ℕ → Type
  Miss k = (i : E.Idx) → suc (E.m i) ≡ suc k → Cubical.Data.Empty.⊥

  abstract
    onto : (k : ℕ) → Miss k → isSurjective (proj k)
    onto k miss = ST.elim (λ _ → isProp→isSet T.squash₁) λ u →
      T.map (λ z → ST.∣ fst z ∣₂ , cong ST.∣_∣₂ (snd z))
        (Lift.Coordinates.merely-lift {L = E.coordinates} o u
          (λ i → Initial.Initial.other-degree k (E.m i) (miss i) ST.∣ o i ∘∙ u ∣₂))

    kernel : (k : ℕ) (x : fst (V k Y)) → isInKer (proj k) x →
      Op.twice (V k Y) x ≡ Op.1g (V k Y)
    kernel k x h = T.rec (ST.squash₂ _ _) (λ t → cong (Op.twice (V k Y)) (sym (snd t))
      ∙ sym (pres· (snd (F.B→fib k)) (fst t) (fst t))
      ∙ cong (fst (F.B→fib k)) (Elementary.exponent P b k (fst t))
      ∙ pres1 (snd (F.B→fib k))) (F.Ker-fib→A⊂Im-B→fib k x h)

    realizes : (k : ℕ) → Op.Odd (V k Y) → isSurjective (F.A→B (suc k))
    realizes k odd z = F.Ker-B→fib⊂Im-A→B k z (odd _
      (sym (pres· (snd (F.B→fib k)) z z)
        ∙ cong (fst (F.B→fib k)) (Elementary.exponent P b k z)
        ∙ pres1 (snd (F.B→fib k))))

    div : (k : ℕ) → Miss k → Op.Halves (V k Y) → Op.Halves (V k X)
    div k miss = Map.div (proj k) (onto k miss)

    odd : (k : ℕ) → Op.Odd (V k X) → Op.Halves (V k Y) → Op.Odd (V k Y)
    odd k = Map.odd (proj k) (kernel k)
