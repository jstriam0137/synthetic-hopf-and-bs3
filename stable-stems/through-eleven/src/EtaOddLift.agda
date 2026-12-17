{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module EtaOddLift where

-- The factor 15 removes all odd torsion in both relevant seventh
-- coordinates. Surjectivity and detection need no choice of localization.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Functions.Embedding using (isEquiv→isEmbedding)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn using (S₊∙)
import Cubical.HITs.SetTruncation as S
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Connected using (isConnectedSubtr)
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'-comm; 1π')
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInIm; isInKer)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StemSeven.TorsionTransfer using (module Torsion)
open import StemThree.TwoPrimaryReadout using (multiply)
open import LoopDetection using (Mod)
open import FibreCohomology using (fibre)
open import FiveFibre using (James; Agreement)
open import QuaternionicImage using (B; G)
import FiveFibre
import FiveFibreCore
import FiveRestriction as R
import FiveColumns
import JamesSixteen
import LoopCancellation
import OddFourthReduction
open OddFourthReduction.Coordinates using (top; module C; module V)
import FourthFibre
import EtaAdjointBoundary
open IsGroupHom

read = compGroupHom top (Torsion.scale B (π'-comm 12 {A = S₊∙ 7}) 15)

module On (h : James) (p : Agreement h) where
  module J = FourthFibre.On h p
  module D = EtaAdjointBoundary.On {X = S₊∙ 9} h
  open FiveFibre.On h p using (j; connected)
  open J using (module F; module G)
  i = G.A→B 13
  d = D.δ 13
  K = π'Gr 13 F.fib
  private
    proj = G.fib→A 13
    test = compGroupHom proj top
    H = π'Gr 12 G.fib
    out = G.B→fib 12
    a = fst d V.generator

    abstract
      acyclic : Mod 2 G.fib 14
      acyclic A two = fibre (fst j) (isConnectedSubtr 3 2 (FiveFibreCore.Outer.connected h)) A 14
        (isEquiv→isEmbedding (R.restriction (fst h) refl (fst j) (λ _ → refl) A 15
          (FourthFibre.Range.embedding (fst h) A (FiveColumns.On.eight h p A two)
            (FiveColumns.On.twelve h p A two) (JamesSixteen.On.sixteen h p A two)))) (pt F.fib)
      eight : (x : fst J.B) → T.∥ Σ[ v ∈ fst J.B ] pos 8 ℤ[ J.B ]· v ≡ x ∥₁
      eight x = T.rec T.squash₁ (λ { (v , t) → T.rec T.squash₁ (λ { (w , q) →
        T.map (λ { (u , r) → u , multiply J.B u 2 4 ∙ cong (pos 2 ℤ[ J.B ]·_)
          (multiply J.B u 2 2 ∙ cong (pos 2 ℤ[ J.B ]·_) r ∙ q) ∙ t })
          (J.halves w) }) (J.halves v) }) (J.halves x)

      cancel : (x : fst H) → pos 2 ℤ[ H ]· x ≡ 1π' 13 → x ≡ 1π' 13
      cancel = LoopCancellation.For.cancel G.fib (isConnectedSubtr 4 3 connected) 11 acyclic

      reduce : (x : fst H) → pos 240 ℤ[ H ]· x ≡ 1π' 13 → pos 15 ℤ[ H ]· x ≡ 1π' 13
      reduce x z = cancel _ (sym (multiply H x 2 15) ∙ cancel _ (sym (multiply H x 2 30)
        ∙ cancel _ (sym (multiply H x 2 60) ∙ cancel _ (sym (multiply H x 2 120) ∙ z))))

  abstract
    lift₁₅ : isInIm i (pos 15 ℤ[ K ]· a)
    lift₁₅ = G.Ker-B→fib⊂Im-A→B 12 _ (homPresℤ· out a (pos 15) ∙ reduce (fst out a)
      (sym (homPresℤ· (compGroupHom d out) V.generator (pos 240))
        ∙ cong (fst (compGroupHom d out)) (V.period V.generator) ∙ pres1 (snd (compGroupHom d out))))

    kernel : (x : fst G) → isInKer i x → isInKer read x
    kernel x p = T.rec (S.squash₂ _ _) (λ { (v , t) → T.rec (S.squash₂ _ _) (λ { (w , r) →
      cong (fst read) (sym t ∙ cong (fst proj) (sym r))
        ∙ cong (pos 15 ℤ[ B ]·_) (homPresℤ· test w (pos 8))
        ∙ sym (multiply B (fst test w) 15 8) ∙ C.period _ }) (eight v) })
      (G.Ker-A→B⊂Im-fib→A 13 x p)
