{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module FirstPrimeGap where

-- Immediately after the first odd-primary stem on S³ the same
-- comparison suffices. We only need a surjection from the last
-- skeleton and division on the corresponding Moore group.

open import Cubical.Foundations.Prelude

private module OddPrimeUnit where
  -- An arbitrary odd prime acts invertibly on 2-torsion.
  open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; _·_; ·-identityˡ; ·-comm)
  open import Cubical.Data.Nat.Order using (_<_; ≤-refl; ≤SumLeft; pred-≤-pred; ¬-<-zero)
  open import Cubical.Data.Nat.Mod using (_mod_; quotient_/_; mod<; ≡remainder+quotient)
  import Cubical.Data.Empty as Empty
  open import StemSeven.TorsionTransfer using (Inverse; inverse)
  open import PrimeUnits using (Prime)

  abstract
    odd : (q : ℕ) → Prime (3 + q) → Inverse 2 (3 + q)
    odd q h = inverse 2 p 1 k (·-identityˡ p ∙ sym (split (p mod 2) (mod< 1 p) (≡remainder+quotient 2 p))
      ∙ cong suc (·-comm 2 k))
      where
      p k : ℕ
      p = 3 + q
      k = quotient p / 2
      split : (r : ℕ) → r < 2 → r + 2 · k ≡ p → suc (2 · k) ≡ p
      split zero b e = Empty.rec (snd h 2 k ≤-refl ≤SumLeft e)
      split 1 b e = e
      split (suc (suc r)) b e = Empty.rec (¬-<-zero (pred-≤-pred (pred-≤-pred b)))

private module PullDivision where
  -- A mod-p comparison lifts divisibility from its target. This
  -- direction needs neither an exponent nor the preceding group.
  open import Cubical.Foundations.Pointed
  open import Cubical.Data.Nat using (ℕ; _+_)
  open import Cubical.Data.Unit using (tt)
  import Cubical.HITs.PropositionalTruncation as T
  import Cubical.HITs.Truncation as Tr
  open import Cubical.Homotopy.Connected
  open import Cubical.Homotopy.Group.Base using (π'Gr)
  open import PrimeCofibreTransfer using (Comparison; module On)
  open import RelativeMultiple using (Divisible)

  module At (p n : ℕ) {X Y : Pointed₀}
    (c : isConnected 4 (typ X)) (d : isConnected 5 (typ Y))
    (f : typ X → typ Y) (e : Comparison p f) where
    private
      abstract
        connected : isConnectedFun 4 f
        connected = isConnectedFunCancel' f (λ _ → tt) 4 (isConnected→isConnectedFun 5 d)
          (isConnected→isConnectedFun 4 c)

      module Given (path : f (pt X) ≡ pt Y) where
        module R = On p n {A = X} {B = Y} (f , path) (isConnectedSubtr 3 2 d) (connected (pt Y)) e
          using (X; Y; divide; h)

        abstract
          back : Divisible p R.Y → Divisible p R.X
          back v x = T.rec T.squash₁ (λ { (w , t) →
            T.map (λ { (z , s , _) → z , s }) (R.divide x w t) }) (v (fst R.h x))

    abstract
      divide : Divisible p (π'Gr (3 + n) Y) → Divisible p (π'Gr (3 + n) X)
      divide v x = Tr.rec T.squash₁ (λ s → Given.back s v x)
        (fst (isConnectedPath 1 (isConnectedSubtr 2 3 d) (f (pt X)) (pt Y)))

open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc; _+_; _·_; _^_; +-suc; +-zero)
open import Cubical.Data.Nat.Order using (suc-≤-suc)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Connected using (isConnectedFun)
open import Cubical.Homotopy.Group.Base using (π'Gr)
open import StableStems.Range using (module Stem)
open import RelativeMultiple using (Divisible)
open import PrimaryHeight using (powers)
open import PrimaryVanishing using (Free)
open import PrimeUnits using (Prime; units)
open OddPrimeUnit using (odd)
import PrimaryVanishing
import CircleUnitFiltration
import CircleSevenTransfer
import MooreBottomRange

import ThirdSphereExponent
import BoundedDivision
open import Cubical.Tactics.NatSolver using (solveℕ!)
open import FirstOccurrence using (OddGroup)
open import EvenFirstOccurrence using (EvenGroup)
import FirstSuspension
import EvenFirstRange
open import FirstOccurrenceTwo using (module Hopf)

module Third (q : ℕ) (h : Prime (3 + q)) where
  p = 3 + q
  n = q · 2
  G = π'Gr (6 + n) (S₊∙ 3)
  private
    module M = MooreBottomRange.At n (suc q) using (module A; next; support)
    Y = M.A.Y
    H = π'Gr (5 + n) Y
    module C = CircleUnitFiltration.At p using (Model; model)

    abstract
      moore : Divisible p H
      moore x = T.∣ _ , powers H x p (fst (odd q h)) ∙ snd (odd q h) H x (M.next x) ∣₁

      read : C.Model q → Divisible p G
      read (X , i , c , a , f , e) = CircleSevenTransfer.Read.surject (suc n) p X i
        (subst (λ j → isConnectedFun j i) (sym (+-suc (6 + n) 0 ∙ cong suc (+-zero (6 + n)))) c)
        (PullDivision.At.divide p (2 + n) {X} {Y} a M.support f e moore)

  abstract
    divide : Divisible p G
    divide x = T.rec T.squash₁ (λ s → read s x)
      (C.model q (λ k b → units q h k (suc-≤-suc b)))

    free : Free p G
    free x t = T.rec (S.squash₂ _ _) (λ { (d , a) →
      BoundedDivision.On.cancel p G divide d a x t }) (ThirdSphereExponent.At.exponent (3 + n))

-- Hence stem 2p−2 is free of p-torsion from S³ onwards.
-- The Hopf projection shifts the corresponding gap on S² by one.
module At (q : ℕ) (h : Prime (3 + q)) where
  open Third q h public using (p; n; free)
  t = 3 + n
  private
    u = units q h
    module A = FirstSuspension.Wide q u t (n , solveℕ!)
    module B (r : ℕ) = EvenFirstRange.With q u r
    module V = PrimaryVanishing.At p using (along; powers; via)

  abstract
    odd-sphere : (r : ℕ) → Free p (OddGroup t r)
    odd-sphere r = A.Odd.free r free

    even-sphere : (r : ℕ) → Free p (EvenGroup t r)
    even-sphere r = V.along (B.E r t) (B.extend r t (suc (r · 2) , solveℕ!)) (odd-sphere r)

    stable : (k : ℕ) → Free p (Stem.G (suc t) k)
    stable k = A.Stable.free k free

    two : Free p (π'Gr (6 + n) (S₊∙ 2))
    two = V.via (Hopf.chart (4 + n)) free

    two-power : (j : ℕ) → Free (p ^ j) (π'Gr (6 + n) (S₊∙ 2))
    two-power = V.powers {G = π'Gr (6 + n) (S₊∙ 2)} two

    odd-power : (r j : ℕ) → Free (p ^ j) (OddGroup t r)
    odd-power r = V.powers {G = OddGroup t r} (odd-sphere r)

    even-power : (r j : ℕ) → Free (p ^ j) (EvenGroup t r)
    even-power r = V.powers {G = EvenGroup t r} (even-sphere r)

    stable-power : (k j : ℕ) → Free (p ^ j) (Stem.G (suc t) k)
    stable-power k = V.powers {G = Stem.G (suc t) k} (stable k)
