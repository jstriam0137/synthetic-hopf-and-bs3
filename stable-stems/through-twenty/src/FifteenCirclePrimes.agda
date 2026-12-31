{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module FifteenCirclePrimes where

-- Above five, every prime is excluded by the incidence pairs.
-- At seven only the Moore pair on S¹³ can survive, where the
-- adjacent sphere groups have no seven-torsion.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (invEq; secEq; isEquiv; isPropIsEquiv; compEquiv; invEquiv)
open import Cubical.Data.Nat using (ℕ; suc)
import Cubical.Data.Unit
import Cubical.HITs.Pushout
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Group.Base using (π'Gr; 1π')
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupEquiv; GroupHom; bijIso)
open import Cubical.Algebra.Group.MorphismProperties using (BijectionIsoToGroupEquiv; GroupEquiv→GroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StemSeven.TorsionTransfer using (module Torsion; Inverse; inverse; compose)
import MultipleDetection
open import StemSeven.Cyclic120 using (module Chart)
open import PrimeBridge using (Part)
open import LoopDetection using (Killed)
open import FourteenThirdCircle using (module On)
import NineIncidence as Nine
import MooreCyclic
import CyclicQuotient
open import StableStems.Third using (third-stem)
open import StableStems.Vanishing using (fourth-stem; fifth-stem)
import CircleReadback
import PrimeBridge
open import Cubical.Homotopy.Connected using (isConnectedSubtr)
open IsGroupHom
G = π'Gr 17 (S₊∙ 3)
comm = Cubical.Homotopy.Group.Base.π'-comm 16 {A = S₊∙ 3}

module ModelAt (s : Nine.Model) where
  open On s public
  identify-next : (x : A₉.B) → GroupEquiv (π'Gr 16 (A₉.B , x)) G
  identify-next x = CircleReadback.On.equivalence 13 (A₉.B , x) read connected

module Seven where
  module A = MooreCyclic.Model 11 7
  module B = A.At 14 (8 , refl) (7 , refl) (8 , refl) (7 , refl)
  Answer = Part 7 G comm B.G

  abstract
    none : (x : fst B.G) → x ≡ 1π' 17
    none x = T.rec (S.squash₂ _ _) (λ { (v , t) → sym t
       ∙ cong (fst B.b) (isContr→isProp (fourth-stem 7) v _) ∙ pres1 (snd B.b) })
       (B.cover 24 (inverse 7 24 5 17 refl) (Chart.period 23 _ (third-stem 8)) x)

    order : Killed 7 B.G
    order x = none _

    small : Killed 7 B.D.G
    small = B.next 1 (λ z → isContr→isProp (fifth-stem 6) _ _)

  private
    module At (s : Nine.Model) where
      module J = ModelAt s using (module A₇; module A₉; module B₇; module Seven; identify-next)
      open J.Seven using (Supported; X; U; f; conn; comparison; support)
      abstract
        calculate : Supported → T.∥ Answer ∥₁
        calculate (q , eq) =
          PrimeBridge.Over.result 13 7 {A = A.Y} {X = X} {B = U}
            support J.A₇.next (isConnectedSubtr 3 1 J.A₉.next) q eq (f , refl) conn comparison 1
            (inverse 7 1 1 0 refl) small order {G = G} comm (J.identify-next (pt U))

        comparison-next : T.∥ Answer ∥₁
        comparison-next = T.rec {A = Supported} {P = T.∥ Answer ∥₁}
          T.squash₁ calculate (J.B₇.retain 7 J.Seven.small)

  abstract
    compare : T.∥ Answer ∥₁
    compare = T.rec {A = Nine.Model} {P = T.∥ Answer ∥₁} T.squash₁ At.comparison-next Nine.stages

    cancel : (x : fst G) → pos 7 ℤ[ G ]· x ≡ 1π' 18 → x ≡ 1π' 18
    cancel x t = T.rec {A = Answer} (S.squash₂ _ _) (λ { (_ , e) →
      cong fst (sym (secEq (fst e) (x , t))
        ∙ cong (fst (fst e)) (none _) ∙ pres1 (snd e)) }) compare

module Away (p : ℕ) (u : Inverse p 2) (v : Inverse p 3) (w : Inverse p 5) (z : Inverse p 7) where
  private
    module Model (s : Nine.Model) where
      module J = ModelAt s using (module At; module A₉; identify-next)
      X : Pointed₀
      X = J.A₉.B , Cubical.HITs.Pushout.inl Cubical.Data.Unit.tt
      Y = π'Gr 16 X
      module V = MultipleDetection.By.On p X J.A₉.next using (module L; vanishing)
      module I = V.L.At 14 using (cancel; divide)
      module M = Torsion Y (Cubical.Homotopy.Group.Base.π'-comm 15 {A = X}) p using (scale)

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
          e = J.identify-next (pt X)
          f : GroupHom Y G
          f = GroupEquiv→GroupHom e
          d : GroupEquiv Y Y
          d = BijectionIsoToGroupEquiv
            (bijIso M.scale (I.cancel (vanishing 15)) (I.divide (vanishing 14)))

  abstract
    unique : isEquiv (pos p ℤ[ G ]·_)
    unique = T.rec {A = Nine.Model} (isPropIsEquiv _) Model.unique Nine.stages
