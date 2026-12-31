{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module FourteenThirdFiveMark where

-- The order-five generator of π₁₇(S³) is the adjoint of the composite
-- of the order-five class on S⁹ → ΩS³ with the suspended Hopf map σ₉.
-- The bottom of the Moore pair detects this composition. Its detection
-- is independent of every presentation of the circle bundle.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (invEq; retEq)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn using (S₊∙)
import Cubical.HITs.SetTruncation as S
import StemSeven.EtaPre as Pre

private module MooreSeventhProduct where
  -- The suspension of a generator in stem seven remains nonzero
  -- on the bottom sphere of the mod-five Moore space.
  open import Cubical.Data.Int.Base using (pos)
  open import Cubical.Data.Fin.Base using (fone; fzero; fzero≠fone)
  open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
  open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInKer; GroupEquiv)
  open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
  open import Cubical.Algebra.Group.ZAction using (homPresℤ·)
  open import ThreeByThree using (Period)
  import MooreCyclic
  open IsGroupHom

  module M = MooreCyclic.Model 7 5
  module Bottom = M.At 6 (8 , refl) (7 , refl) (8 , refl) (7 , refl)
  module Top = M.At 13 (1 , refl) (0 , refl) (1 , refl) (0 , refl)
  id₉ = S.∣ idfun∙ (S₊∙ 9) ∣₂
  bottom = fst Bottom.b id₉

  abstract
    five : Period 5 Bottom.G bottom
    five = sym (homPresℤ· Bottom.b id₉ (pos 5)) ∙ Bottom.kill id₉

  module On (β : S₊∙ 15 →∙ S₊∙ 8) where
    module P = Pre.With β
    σ = suspMap 14 β
    abstract
      natural : fst Top.b S.∣ σ ∣₂ ≡ fst (P.At.by M.Y) bottom
      natural = sym (cong (fst Top.b) (cong S.∣_∣₂ (∘∙-idˡ σ))) ∙ P.commute M.C.bottom id₉

      live : (d : GroupEquiv (ℤGroup/ 5) Top.G) → fst (fst d) fone ≡ fst Top.b S.∣ σ ∣₂ →
        ¬ isInKer (P.At.by M.Y) bottom
      live d marked h = let e = fst d in fzero≠fone {k = 3} (sym (retEq e fzero) ∙ cong (invEq e)
        (pres1 (snd d) ∙ sym (marked ∙ natural ∙ h)) ∙ retEq e fone)

open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Data.Unit using (tt)
import Cubical.Data.Empty as Empty
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.Truncation as Tr
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; π'-comm; 1π')
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInKer)
open import Cubical.Algebra.Group.MorphismProperties using
  (GroupIso→GroupEquiv; invGroupIso; compGroupEquiv; compGroupHom)
open import StemSeven.SphereAction using (module Read)
open import SevenFibreHopf using (module Adj)
open import MarkedSeventh using (projection; seventh-stem-at-one)
open import ThreeByThree using (send; Period)
open import UnstableClient using (ten-three)
open import FourteenThirdCircle using (G; comm)
import FourteenThirdCircle as Circle
import FourteenThirdOdd as Odd
import NineIncidence as Nine
import CircleReadback
import PrimeCompositeTransfer
open MooreSeventhProduct using (bottom; five)

import FifthOfFifteen
import OrderFiveMark
open IsGroupHom

private module P = Pre.With projection
Loops = Ω (S₊∙ 3)
L = π'Gr 8 Loops
private
  module Low = Adj (S₊∙ 2) 8
  module High = Adj (S₊∙ 2) 15
input = compGroupEquiv ten-three (GroupIso→GroupEquiv (invGroupIso Low.adj))
compose = compGroupHom (P.At.by Loops) High.up
module Test = FifthOfFifteen.At (π'-comm 7 {A = Loops}) input compose
open Test public using (α; value; order)

private
  module M = Odd.Five
  module B = MooreSeventhProduct.On projection

  abstract
    live : ¬ isInKer (P.At.by M.A.Y) bottom
    live = B.live M.C.chart (M.C.marked ∙ cong (fst M.B.b) (seventh-stem-at-one 0))

  module At (s : Nine.Model) where
    module J = Circle.On s
    module F = J.Five
    module R = CircleReadback.On 12 F.U J.read (isConnectedFunSubtr 18 1 J.read J.connected)
    module V = Read.Along 15 F.U (fst ∘ J.read)
    a = π'∘∙Hom 8 V.normalize
    module D = GroupStr (snd (π'Gr 15 F.U))

    abstract
      read : (u : fst (π'Gr 15 F.U)) → fst (fst R.equivalence) u ≡ fst V.read u
      read = S.elim (λ _ → S.isSetPathImplicit) λ f → sym (R.natural f) ∙ V.natural f

      detect : value ≡ 1π' 17 → (v : fst (π'Gr 8 F.U)) → Period 5 (π'Gr 8 F.U) v →
        isInKer (P.At.by F.U) v
      detect z v t = let e = fst R.equivalence
                         w = fst (P.At.by F.U) v
        in sym (retEq e w) ∙ cong (invEq e) (read w
        ∙ cong (fst High.up) (P.commute V.normalize v) ∙ Test.killed z (fst a v) (send {n = 5} a v t)
        ∙ sym (pres1 (snd R.equivalence))) ∙ retEq e D.1g

    module Over (w : F.Supported) (e : fst w (pt F.X) ≡ pt M.A.Y) where
      private
        q = fst w
        eq = snd w
        conn : isConnectedFun 4 q
        conn = isConnectedFunCancel' q (λ _ → tt) 4 (isConnected→isConnectedFun 5 F.support)
          (isConnected→isConnectedFun 4 J.A₅.next)
        module Z = PrimeCompositeTransfer.Along 5 12 5 projection
          {A = M.A.Y} {X = F.X} {B = F.U} (q , e) (F.f , refl)
          (isConnectedSubtr 3 2 F.support) (isConnectedSubtr 3 1 J.A₉.next) conn F.conn eq F.comparison

      abstract
        contradiction : value ≡ 1π' 17 → Empty.⊥
        contradiction z = T.rec Empty.isProp⊥ (λ { (v , t , nz) → nz (detect z v t) })
          (Z.transfer M.order bottom five live)

    abstract
      nonzero : ¬ (value ≡ 1π' 17)
      nonzero z = T.rec {A = F.Supported} Empty.isProp⊥ (λ { (q , eq) →
        Tr.rec Empty.isProp⊥ (λ e → Over.contradiction (q , eq) e z)
          (fst (isConnectedPath 1 (isConnectedSubtr 2 3 F.support) (q (pt F.X)) (pt M.A.Y))) })
        (J.B₅.retain 5 F.small)

abstract
  nonzero : ¬ (value ≡ 1π' 17)
  nonzero z = T.rec {A = Nine.Model} Empty.isProp⊥ (λ s → At.nonzero s z) Nine.stages

module Mark = OrderFiveMark.At comm value order nonzero
module Marked = Mark.From Odd.five
open Marked public using (chart; at-one)
