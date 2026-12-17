{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module BinaryJamesFour where

-- For every element of 2-power order in π₁₆(S⁵), vanishing of the
-- James invariant suffices for desuspension. The comparison fibre
-- has no 2-torsion in degree fourteen, and the obstruction to lifting
-- a specified order in the James fibre lies in π₁₇(S⁹), of exponent two.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous using (isHomogeneousPath; →∙Homogeneous≡)
open import Cubical.Foundations.Isomorphism using (Iso; isoFunInjective)
open import Cubical.Functions.Embedding using (isEquiv→isEmbedding)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Nat using (ℕ; suc; _^_)
open import Cubical.HITs.Sn using (S₊∙)
import Cubical.HITs.SetTruncation as S
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Connected using (isConnectedSubtr)
import Cubical.Homotopy.Loopspace
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom; bot□)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInIm; isInKer; GroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; GroupEquiv→GroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StemThree.TwoPrimaryReadout using (multiply)
open import SevenFibreHopf using (module Adj)
open import LoopDetection using (Mod)
open import FibreCohomology using (fibre)
open import FiveFibre using (James; Agreement)
open import ThreeByThree using (send; Period)
import EtaFourFibre as J
import EtaAdjointBoundary
import FiveFibreCore
import FiveRestriction as R
import FiveColumns
import JamesSixteen
import LoopCancellation
import BinaryExponent
import StemEightBound
import SevenAlgebra
open IsGroupHom

source = π'Gr 15 (S₊∙ 5)
E = suspMapπ'Hom {A = S₊∙ 4} 14
private
  module A = Adj (S₊∙ 4) 14
  module B = Adj (S₊∙ 8) 14
  U = π'Gr 16 (S₊∙ 9)
  e = StemEightBound.seven-nine
  i = GroupEquiv→GroupHom e

  abstract
    base : (x : fst U) → Period 2 U x
    base x = let y = invEq (fst e) x in
      cong (pos 2 ℤ[ U ]·_) (sym (secEq (fst e) x))
      ∙ sym (homPresℤ· i y (pos 2)) ∙ cong (fst i) (SevenAlgebra.source y)
      ∙ pres1 (snd i)

H : (h : James) → GroupHom source (π'Gr 15 (S₊∙ 9))
H h = compGroupHom A.down (compGroupHom (π'∘∙Hom 14 h) B.up)

module On (h : James) (p : Agreement h) where
  module M = J.On h p
  module F = M.F
  module G = M.G
  module D = EtaAdjointBoundary.On {X = S₊∙ 9} h
  private
    open FiveFibre.On h p using (j; connected)
    V = π'Gr 14 F.fib
    W = π'Gr 13 G.fib
    d = G.B→fib 13

    abstract
      acyclic : Mod 2 G.fib 15
      acyclic Z two = fibre (fst j) (isConnectedSubtr 3 2 (FiveFibreCore.Outer.connected h)) Z 15
        (isEquiv→isEmbedding (R.restriction (fst h) refl (fst j) (λ _ → refl) Z 16
          (J.Range.embedding (fst h) Z (FiveColumns.On.eight h p Z two)
            (FiveColumns.On.twelve h p Z two) (JamesSixteen.On.sixteen h p Z two)))) (pt F.fib)

      triangle : (a : fst (π'Gr 14 (S₊∙ 4))) → fst E a ≡ fst A.up (fst M.project (fst M.include a))
      triangle = S.elim (λ _ → S.isSetPathImplicit) λ u →
          cong S.∣_∣₂ (bot□ {A = S₊∙ 4} 14 u)
          ∙ cong (fst A.up) (cong S.∣_∣₂ (→∙Homogeneous≡ (isHomogeneousPath _ _) refl))

      kernel : (v : fst V) → isInKer M.project v → Period 2 V v
      kernel v q = T.rec (S.squash₂ _ _) (λ { (z , r) →
        cong (pos 2 ℤ[ V ]·_) (sym r) ∙ send {n = 2} (D.δ 14) z (base z) }) (D.exact 14 v q)

    module C = LoopCancellation.For G.fib (isConnectedSubtr 4 3 connected) 12 acyclic
    abstract
      factor : (k : ℕ) (v : fst V) → Period (2 ^ k) (π'Gr 14 (Cubical.Homotopy.Loopspace.Ω (S₊∙ 5))) (fst M.project v) →
        isInIm M.include v
      factor k v q = G.Ker-B→fib⊂Im-A→B 13 v (BinaryExponent.cancel {G = W} C.cancel (suc k) _
        (send {n = 2 ^ suc k} d v (multiply V v 2 (2 ^ k) ∙ kernel _
          (homPresℤ· M.project v (pos (2 ^ k)) ∙ q))))

  abstract
    desuspend : (k : ℕ) (x : fst source) → Period (2 ^ k) source x → isInKer (H h) x → isInIm E x
    desuspend k x r q = T.rec T.squash₁ (λ { (v , t) → T.map
      (λ { (a , s) → a , triangle a ∙ cong (fst A.up) (cong (fst M.project) s ∙ t)
        ∙ Iso.sec (fst A.adj) x })
      (factor k v (cong (pos (2 ^ k) ℤ[ π'Gr 14 (Cubical.Homotopy.Loopspace.Ω (S₊∙ 5)) ]·_) t ∙ send {n = 2 ^ k} A.down x r)) })
      (F.Ker-A→B⊂Im-fib→A 14 (fst A.down x)
        (isoFunInjective (fst B.adj) _ _ (q ∙ sym (pres1 (snd B.up)))))
