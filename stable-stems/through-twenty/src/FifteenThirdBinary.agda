{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module FifteenThirdBinary where

-- The two-torsion part of π₁₈(S³) is the line in π₁₈(S⁵)[2]
-- cut out by the boundary into π₁₆(S²)[2]. The preceding suspension
-- out of S² and the following one both vanish.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'-comm)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInKer; isInIm; GroupEquiv)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; compGroupEquiv)
open import StemSeven.TorsionTransfer using (inverse; module Torsion)
open import ThirdJamesMark using (module L)
open import ReflectingJamesReadout using (james; comparison)
open import FifteenCirclePrimes using (G)
open import FifteenJamesKernel using (H; cancel)
open import FifteenThirdExponent using (A; exponent; six)
open import BinaryKernelLine using (B; unique)
open import BinaryTorsionSequence using (module One; module Two; module Short)
open import ThirteenLow using (sixteen-two)
open import ThirteenBottomComplete using (eighteen-five)
open import FibreCohomology using (down)
import MultipleLift
import PrimeTransfer
import JamesTest
import JamesConnectivity
import JamesNinthColumn
import NineJamesDetection as Detection
import LoopCancellation
import FourteenFirstSuspension as First
open IsGroupHom

comm = π'-comm 16 {A = S₊∙ 3}
module Primary = Torsion G comm 2

module At (p : JamesTest.Agreement james) where
  private module J = JamesNinthColumn.On james p using (module D; module F; module G; acyclic)
  module F = J.F
  module D = J.G
  module U = L.With james J.D.X.j (λ _ → refl) 15
  module V = L.Target 16 using (adj; down; up)
  W = π'Gr 15 F.fib
  d = compGroupHom V.down (F.B→fib 15)
  i = D.A→B 15

  private
    c = JamesConnectivity.On.connected-four james p
    module N = Detection.For D.fib c using (halves)
    module C = LoopCancellation.For D.fib c 13 (λ a t → down a 16 (J.acyclic a t)) using (cancel)
    c₂ = π'-comm 14 {A = S₊∙ 2}
    c₅ = π'-comm 16 {A = S₊∙ 5}
    cw = π'-comm 14 {A = F.fib}

    module Square = MultipleLift.By.Exact 2 (D.fib→A 15) i (D.B→fib 14)
      (D.Ker-A→B⊂Im-fib→A 15) (D.Im-fib→A⊂Ker-A→B 15)
      (D.Ker-B→fib⊂Im-A→B 14) (D.Im-A→B⊂Ker-B→fib 14)
      c₂ (N.halves 13 (λ a t → down a 16 (J.acyclic a t))) C.cancel using (square)
    module O = One c₂ sixteen-two using (chart; reduced)
    module P = PrimeTransfer.Along 2 c₂ cw i Square.square O.reduced using (equivalence; onto)
    module Q = Two c₅ eighteen-five using (chart)
    module X = Short comm c₅ cw H d 15 3 (inverse 2 15 1 7 refl) (inverse 2 3 1 1 refl)
      exponent six

    abstract
      zero : (x : fst G) → isInKer d (fst H x)
      zero x = F.Im-A→B⊂Ker-B→fib 15 _ T.∣ fst (L.Source.down 16) x ,
        sym (Iso.ret (fst V.adj) _) ∣₁

      recover : (y : fst A) → isInKer d y → isInIm H y
      recover y q = T.map (λ { (v , t) → fst (L.Source.up 16) v ,
        cong (fst V.up) (cong (fst (F.A→B 16)) (Iso.ret (fst (L.Source.adj 16)) v) ∙ t)
        ∙ Iso.sec (fst V.adj) y }) (F.Ker-B→fib⊂Im-A→B 15 (fst V.down y) q)

      incoming : (a : π' 16 (S₊∙ 2)) → isInIm d (fst i a)
      incoming a = T.map (λ { (v , t) → fst V.up v ,
        cong (fst (F.B→fib 15)) (Iso.ret (fst V.adj) v) ∙ t })
        (F.Ker-fib→A⊂Im-B→fib 15 (fst i a) (U.lower a
          ∙ cong (fst (L.Source.down 15)) (First.zero a) ∙ pres1 (snd (L.Source.down 15))))

      onto : (z : fst X.Z.group) → isInIm d (fst z)
      onto z = T.rec T.squash₁ (λ { (a , t) → T.map
        (λ { (v , r) → v , r ∙ cong fst t }) (incoming (fst a)) }) (P.onto z)

    module Y = X.With cancel zero recover onto Q.chart (compGroupEquiv O.chart P.equivalence)
      using (chart)
  chart : GroupEquiv B Primary.group
  chart = Y.chart

abstract
  chart : GroupEquiv B Primary.group
  chart = T.rec (unique Primary.group) At.chart comparison
