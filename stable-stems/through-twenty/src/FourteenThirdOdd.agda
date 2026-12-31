{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module FourteenThirdOdd where

-- The C₅ subgroup and absence of 7-torsion are unconditional. Any
-- 5-power torsion in π₁₇(S³) already belongs to that subgroup.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'Gr; 1π')
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import LoopDetection using (Killed)

private module FourteenThirdPrimes where
  -- The only possible odd primes in π₁₇(S³) are 3 and 5.
  -- At 5 the surviving Moore pair contributes exactly C₅.
  open import Cubical.Foundations.Pointed
  open import Cubical.Foundations.HLevels using (isPropΠ)
  open import Cubical.Foundations.Equiv using (invEq; secEq; isEquiv; isPropIsEquiv; compEquiv; invEquiv)
  open import Cubical.Data.Nat using (ℕ; suc)
  import Cubical.Data.Unit
  import Cubical.HITs.Pushout
  import Cubical.HITs.SetTruncation as S
  open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupEquiv; GroupHom; bijIso)
  open import Cubical.Algebra.Group.MorphismProperties using (compGroupEquiv; BijectionIsoToGroupEquiv; GroupEquiv→GroupHom)
  open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
  open import StemSeven.TorsionTransfer using (module Torsion; Inverse; inverse; compose)
  import MultipleDetection
  open import StemSeven.Cyclic120 using (module Chart)
  open import PrimeTransfer using (Reduced)
  open import PrimeBridge using (Part)
  open import FourteenThirdCircle using (G; comm; module On)
  import NineIncidence as Nine
  import MooreCyclic
  import CyclicQuotient
  open IsGroupHom

  module Five (six : GroupEquiv (ℤGroup/ 2) (π'Gr 14 (S₊∙ 9)))
    (seven : GroupEquiv (ℤGroup/ 240) (π'Gr 15 (S₊∙ 9)))
    (eight : Killed 2 (π'Gr 16 (S₊∙ 9))) where
    module A = MooreCyclic.Model 7 5
    module B = A.At 13 (1 , refl) (0 , refl) (1 , refl) (0 , refl)
    module C = CyclicQuotient.By 3 47 239 refl seven B.b
      (B.cover 2 (inverse 5 2 3 1 refl) (Chart.period 1 _ six)) B.kill B.kernel
    Answer = Part 5 G comm B.G

    abstract
      order : Killed 5 B.G
      order = Chart.period 4 _ C.chart

      small : Killed 10 B.D.G
      small = B.next 2 eight

      compare : T.∥ Answer ∥₁
      compare = T.rec {A = Nine.Model} {P = T.∥ Answer ∥₁} T.squash₁
        (λ s → On.Five.compare-five s order small) Nine.stages

      reduced : Reduced 5 G
      reduced = T.rec (isPropΠ (λ _ → isPropΠ λ _ → S.squash₂ _ _)) fst compare

      chart : T.∥ GroupEquiv (ℤGroup/ 5) (Torsion.group G comm 5) ∥₁
      chart = T.map (λ z → compGroupEquiv C.chart (snd z)) compare

  module Seven (two : GroupEquiv (ℤGroup/ 2) (π'Gr 14 (S₊∙ 13)))
    (three : GroupEquiv (ℤGroup/ 24) (π'Gr 15 (S₊∙ 13)))
    (four : isContr (fst (π'Gr 16 (S₊∙ 13)))) where
    module A = MooreCyclic.Model 11 7
    module B = A.At 13 (9 , refl) (8 , refl) (9 , refl) (8 , refl)
    Answer = Part 7 G comm B.G
    module U = Torsion G comm 7

    abstract
      none : (x : fst B.G) → x ≡ 1π' 16
      none x = T.rec (S.squash₂ _ _) (λ { (v , t) → sym t
         ∙ sym (snd i B.G (fst B.b v) (sym (homPresℤ· B.b v (pos 7)) ∙ B.kill v))
         ∙ cong (pos 5 ℤ[ B.G ]·_) (sym (homPresℤ· B.b v (pos 24))
            ∙ cong (fst B.b) (Chart.period 23 _ three v) ∙ pres1 (snd B.b))
         ∙ rUnitℤ· B.G (pos 5) })
         (B.cover 2 (inverse 7 2 4 1 refl) (Chart.period 1 _ two) x)
         where
         i : Inverse 7 24
         i = inverse 7 24 5 17 refl

      order : Killed 7 B.G
      order x = none _

      small : Killed 7 B.D.G
      small = B.next 1 (λ z → isContr→isProp four _ _)

      compare : T.∥ Answer ∥₁
      compare = T.rec {A = Nine.Model} {P = T.∥ Answer ∥₁} T.squash₁
        (λ s → On.Seven.compare-seven s order small) Nine.stages

      cancel : (x : fst G) → pos 7 ℤ[ G ]· x ≡ 1π' 17 → x ≡ 1π' 17
      cancel x t = T.rec {A = Answer} (S.squash₂ _ _) (λ { (_ , e) →
        cong fst (sym (secEq (fst e) (x , t))
          ∙ cong (fst (fst e)) (none _) ∙ pres1 (snd e)) }) compare

  module Away (p : ℕ) (u : Inverse p 2) (v : Inverse p 3) (w : Inverse p 5) (z : Inverse p 7) where
    private
      module Model (s : Nine.Model) where
        module J = On s
        X : Pointed₀
        X = J.A₉.B , Cubical.HITs.Pushout.inl Cubical.Data.Unit.tt
        Y = π'Gr 15 X
        module V = MultipleDetection.By.On p X J.A₉.next
        module I = V.L.At 13
        module M = Torsion Y (Cubical.Homotopy.Group.Base.π'-comm 14 {A = X}) p

        abstract
          vanishing : (k : ℕ) → isContr (fst (π'Gr k V.L.W))
          vanishing k = V.vanishing k (λ A a → J.At.all p u v (compose {m = 2} {n = 2} u u)
            w (compose {m = 2} {n = 3} u v) z (compose {m = 2} {n = 4} u
              (compose {m = 2} {n = 2} u u)) (compose {m = 3} {n = 3} v v)
            A a (suc (suc (suc k))))

          unique : isEquiv (pos p ℤ[ G ]·_)
          unique = subst isEquiv (funExt λ y → homPresℤ· f (invEq (fst e) y) (pos p)
            ∙ cong (pos p ℤ[ G ]·_) (secEq (fst e) y))
            (snd (compEquiv (invEquiv (fst e)) (compEquiv (fst d) (fst e))))
            where
            e : GroupEquiv Y G
            e = J.identify (pt X)
            f : GroupHom Y G
            f = GroupEquiv→GroupHom e
            d : GroupEquiv Y Y
            d = BijectionIsoToGroupEquiv
              (bijIso M.scale (I.cancel (vanishing 14)) (I.divide (vanishing 13)))

    abstract
      unique : isEquiv (pos p ℤ[ G ]·_)
      unique = T.rec {A = Nine.Model} (isPropIsEquiv _) Model.unique Nine.stages

open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupEquiv)
open import Cubical.Algebra.Group.MorphismProperties using (GroupEquiv→GroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StemSeven.TorsionTransfer using (module Torsion)
open import PrimeTransfer using (Reduced; module Powers)
open import FourteenThirdCircle using (G; comm)
open FourteenThirdPrimes public using (module Away)
open import MarkedSixth using (sixth-stem)
open import MarkedSeventh using (seventh-stem)
open import StableSecond using (second-stem)
open import StableStems.Third using (third-stem)
open import StableStems.Vanishing using (fourth-stem)
import SevenAlgebra
import StemEightBound
open IsGroupHom

private
  B = π'Gr 16 (S₊∙ 9)
  e = StemEightBound.seven-nine
  i = GroupEquiv→GroupHom e
  abstract
    base : Killed 2 B
    base x = let y = invEq (fst e) x in
       cong (pos 2 ℤ[ B ]·_) (sym (secEq (fst e) x))
       ∙ sym (homPresℤ· i y (pos 2)) ∙ cong (fst i) (SevenAlgebra.source y)
       ∙ pres1 (snd i)

module Five = FourteenThirdPrimes.Five (sixth-stem 1) (seventh-stem 0) base
module Seven = FourteenThirdPrimes.Seven (second-stem 9) (third-stem 8) (fourth-stem 7)

abstract
  five : T.∥ GroupEquiv (ℤGroup/ 5) (Torsion.group G comm 5) ∥₁
  five = Five.chart

  reduced : Reduced 5 G
  reduced = Five.reduced

  seven : (x : fst G) → pos 7 ℤ[ G ]· x ≡ 1π' 17 → x ≡ 1π' 17
  seven = Seven.cancel

open Powers 5 G reduced public using (reduce)
