{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module JamesEighteen where

-- The fourth James column suffices through cohomological degree 19.
-- On π₁₈(S⁵) this yields integral exactness at the James invariant.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Equiv using (isEquiv)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous using (isHomogeneousPath; →∙Homogeneous≡)
open import Cubical.Foundations.Isomorphism using (Iso; isoFunInjective)
open import Cubical.Functions.Embedding using (isEmbedding; isEquiv→isEmbedding)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Nat using (ℕ; suc; _^_; _+_)
open import Cubical.HITs.Sn using (S₊∙; sphereConnected)
import Cubical.HITs.SetTruncation as S
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Connected using (isConnectedSubtr; isConnectedPath)
import Cubical.Homotopy.Loopspace
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; π'-comm)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom; bot□)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInKer; isInIm; GroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StemThree.TwoPrimaryReadout using (multiply)
open import SevenFibreHopf using (module Adj)
open import LoopDetection using (Mod)
open import FibreCohomology using (fibre)
open import FiveFibre using (James; Agreement)
open import ThreeByThree using (send; Period)
import NineKernel
open import Cubical.Data.Sigma using (_×_)
import EtaAdjointBoundary
import FiveFibreCore
open import Cubical.Homotopy.Group.LES using (module π'LES)
import FiveRestriction as R
import FiveColumns
import JamesSixteen
import LoopCancellation
import BinaryObstruction
open import StemSeven.TorsionTransfer using (inverse)
open import TenthStem using (module Proved)
open import StemSeven.JamesReading using (module M)
open import ThirteenCyclicDescent using (module Transfer)
import JamesBinaryDescent as J
open IsGroupHom
open import Cubical.Algebra.AbGroup.Base using (AbGroup)
open import Cubical.Homotopy.Freudenthal using (isConnectedσ)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM)
open import FiveRestriction using (U; V; module Extend)
import FiveVanishNine as Nine
import FiveVanish as Five
import OddJames as O
import SuspensionColumns as Columns

module Through (h : U → V) (A : AbGroup ℓ-zero) where
  private
    module C = Columns.For.On (S₊∙ 4) V
      (isConnectedSubtr 3 6 (isConnectedPath 9 (sphereConnected 9) _ _)) h A
    module I = C.Initial 6 (isConnectedσ 3 {A = S₊∙ 4} (sphereConnected 4))
      (isConnectedSubtr 8 1 (isConnectedPath 9 (sphereConnected 9) _ _))
    module N = Nine.On A
    module O₄ = O.On A

    off : (n : ℕ) → isContr (N.H (4 + n)) → isContr (N.H n)
      → isContr S.∥ (U → EM A (4 + n)) ∥₂ → isEquiv (C.column (4 + n))
    off n p q = C.vanishing (4 + n) p (subst (λ Z → isContr S.∥ (V → Z) ∥₂)
      (sym (O₄.sphere 4 n)) q)

    abstract
      first : C.Below 7
      first = I.through , off 3 (N.away 0 6 0 refl) (N.away 0 2 4 refl) (O₄.five 3)

      next : isEquiv (C.column 8) → C.Below 11
      next eight = ((((first , eight) ,
        off 5 (N.away 1 0 6 refl) (N.away 0 4 2 refl) (O₄.five 4)) ,
        off 6 (N.away 1 1 5 refl) (N.away 0 5 1 refl) (Five.On.degree A 2)) ,
        off 7 (N.away 1 2 4 refl) (N.away 0 6 0 refl) (O₄.five 5))

      last : C.Below 11 → isEquiv (C.column 12) → C.Below 15
      last rest twelve = ((((rest , twelve) ,
        off 9 (N.away 1 4 2 refl) (N.away 1 0 6 refl) (O₄.five 6)) ,
        off 10 (N.away 1 5 1 refl) (N.away 1 1 5 refl) (Five.On.degree A 3)) ,
        off 11 (N.away 1 6 0 refl) (N.away 1 2 4 refl) (O₄.five 7))

  abstract
    embedding : isEquiv (C.column 8) → isEquiv (C.column 12) → isEquiv (C.column 16)
      → isEmbedding (Extend.compare A 19 h)
    embedding eight twelve sixteen = C.embedding 19 ((((last (next eight) twelve , sixteen) ,
      off 13 (N.away 2 0 6 refl) (N.away 1 4 2 refl) (O₄.five 8)) ,
      off 14 (N.away 2 1 5 refl) (N.away 1 5 1 refl) (Five.On.degree A 4)) ,
      off 15 (N.away 2 2 4 refl) (N.away 1 6 0 refl) (O₄.five 9))


source = π'Gr 17 (S₊∙ 5)
E = suspMapπ'Hom {A = S₊∙ 4} 16
private
  module A = Adj (S₊∙ 4) 16
  module B = Adj (S₊∙ 8) 16

H : (h : James) → GroupHom source (π'Gr 17 (S₊∙ 9))
H h = compGroupHom A.down (compGroupHom (π'∘∙Hom 16 h) B.up)

private
  module V = Transfer.V

  abstract
    lift-many : (x : fst source) → isInIm E (pos 256 ℤ[ source ]· x)
    lift-many x = T.rec T.squash₁ (λ { (v , t) → T.map (λ { (w , q) →
      w , sym (V.realize-bottom w)
        ∙ cong (fst V.realize) q ∙ homPresℤ· V.realize v (pos 64)
        ∙ cong (pos 64 ℤ[ source ]·_) t ∙ sym (multiply source x 64 4) }) (J.descend v) })
        (Transfer.four x)

module On (h : James) (p : Agreement h) where
  module Initial = FiveFibre.On h p
  module F = π'LES h
  module G = π'LES Initial.j
  module D = EtaAdjointBoundary.On {X = S₊∙ 9} h
  private
    open FiveFibre.On h p using (j; connected)
    X = π'Gr 16 F.fib
    W = π'Gr 15 G.fib
    d = G.B→fib 15

    abstract
      acyclic : Mod 2 G.fib 17
      acyclic Z two = fibre (fst j) (isConnectedSubtr 3 2 (FiveFibreCore.Outer.connected h)) Z 17
        (isEquiv→isEmbedding (R.restriction (fst h) refl (fst j) (λ _ → refl) Z 18
          (Through.embedding (fst h) Z (FiveColumns.On.eight h p Z two)
            (FiveColumns.On.twelve h p Z two) (JamesSixteen.On.sixteen h p Z two)))) (pt F.fib)

      triangle : (a : fst (π'Gr 16 (S₊∙ 4))) → fst E a ≡ fst A.up (fst (F.fib→A 16) (fst (G.A→B 16) a))
      triangle = S.elim (λ _ → S.isSetPathImplicit) λ u →
          cong S.∣_∣₂ (bot□ {A = S₊∙ 4} 16 u)
          ∙ cong (fst A.up) (cong S.∣_∣₂ (→∙Homogeneous≡ (isHomogeneousPath _ _) refl))

      kernel : (v : fst X) → isInKer (F.fib→A 16) v → Period 24 X v
      kernel v q = T.rec (S.squash₂ _ _) (λ { (z , r) →
        cong (pos 24 ℤ[ X ]·_) (sym r) ∙ send {n = 24} (D.δ 16) z (Proved.period z) }) (D.exact 16 v q)

    module C = LoopCancellation.For G.fib (isConnectedSubtr 4 3 connected) 14 acyclic
    project = compGroupHom (F.fib→A 16) A.up
    module Ob = BinaryObstruction.Along (G.A→B 16) d project
      (G.Ker-B→fib⊂Im-A→B 15) (G.Im-A→B⊂Ker-B→fib 15) C.cancel 3 1
      (λ v t → kernel v (isoFunInjective (fst A.adj) _ _ (t ∙ sym (pres1 (snd A.up)))))

    abstract
      recover : (v : fst X) → isInIm E (fst project v)
      recover v = T.rec T.squash₁ (λ { (a , r) → T.map (λ { (b , t) → b , triangle b ∙ t })
        (Ob.At.corrected 8 (inverse 3 256 1 85 refl) v a (sym (triangle a) ∙ r)) })
        (lift-many (fst project v))

  abstract
    desuspend : (x : fst source) → isInKer (H h) x → isInIm E x
    desuspend x q = T.rec T.squash₁ (λ { (v , t) → subst (isInIm E)
      (cong (fst A.up) t ∙ Iso.sec (fst A.adj) x) (recover v) })
      (F.Ker-A→B⊂Im-fib→A 16 (fst A.down x)
        (isoFunInjective (fst B.adj) _ _ (q ∙ sym (pres1 (snd B.up)))))

    killed : (a : fst (π'Gr 16 (S₊∙ 4))) → isInKer (H h) (fst E a)
    killed a = cong (fst (H h)) (triangle a)
      ∙ cong (fst B.up ∘ fst (F.A→B 16)) (Iso.ret (fst A.adj) _)
      ∙ cong (fst B.up) (F.Im-fib→A⊂Ker-A→B 16 _ T.∣ fst (G.A→B 16) a , refl ∣₁)
      ∙ pres1 (snd B.up)

    twice : (x : fst source) → isInIm E (pos 2 ℤ[ source ]· x)
    twice x = desuspend _ (homPresℤ· (H h) x (pos 2) ∙ NineKernel.two _)

import FiveJames
abstract
  doubled : (x : fst source) → isInIm E (pos 2 ℤ[ source ]· x)
  doubled x = T.rec T.squash₁ (λ { (h , p) → On.twice h p x }) FiveJames.extension
