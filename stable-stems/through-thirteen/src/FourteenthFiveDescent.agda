{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module FourteenthFiveDescent where

-- The fourth James column gives exactness at H₆ on π₂₀(S⁶).
-- Its target is the stable ninth stem. Thus every double lifts to S⁵.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Functions.Embedding using (isEquiv→isEmbedding)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Sigma using (≡-×)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Connected using (isConnectedSubtr)
open import Cubical.Homotopy.Group.Base using (π'; π'Gr)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_; ℤ/2-elim)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInIm; isInKer; GroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (GroupEquiv→GroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import ThreeByThree using (send; Period)
open import SixHopfParity using (module L)
open import FibreCohomology using (fibre)
open import SixFibreDetection using (All; detect)
import SixRestriction as R
import SixJames
import SixFourthFibre
import TenthDescent
import NineClassification as N
open IsGroupHom

A = π'Gr 19 (S₊∙ 6)
E₅ = suspMapπ'Hom {A = S₊∙ 5} 18
Y = π'Gr 19 (S₊∙ 11)
H : SixJames.James → GroupHom A Y
H h = L.H h 18

private
  module V = GroupStr (snd Y)
  F₂ = ℤGroup/ 2
  bit : (x : fst F₂) → Period 2 F₂ x
  bit = ℤ/2-elim {A = Period 2 F₂} refl refl
  abstract
    twice : (x : fst Y) → Period 2 Y x
    twice x = T.rec (V.is-set _ _) (λ e →
      let u = invEq (fst e) x in
      cong (pos 2 ℤ[ Y ]·_) (sym (secEq (fst e) x))
      ∙ send {n = 2} (GroupEquiv→GroupHom e) u
        (≡-× (bit (fst u)) (≡-× (bit (fst (snd u))) (bit (snd (snd u)))))) (N.classified 0)

module On (h : SixJames.James) (p : SixJames.Agreement h) where
  open SixFourthFibre.On h p using (module F; module D; module G; module Range)
  module Edge = TenthDescent.Edge {X = S₊∙ 5} h D.j (λ _ → refl) 17
  private
    abstract
      acyclic : All G.fib 18
      acyclic U = fibre (fst D.j) (isConnectedSubtr 3 3 D.first) U 18
        (isEquiv→isEmbedding (R.restriction (fst h) refl (fst D.j) (λ _ → refl)
          U 19 (Range.C.embedding U 20 (Range.through U)))) (pt F.fib)

      high : isContr (π' 18 G.fib)
      high = detect 17 G.fib (isConnectedSubtr 3 6 D.second) acyclic

  abstract
    exact : (x : fst A) → isInKer (H h) x → isInIm E₅ x
    exact x q = subst (isInIm E₅) (Iso.sec (fst (L.Source.adj 18)) x)
      (Edge.factor high (fst (L.Source.down 18) x)
        (sym (Iso.ret (fst (L.Target.adj 18)) _) ∙ cong (fst (L.Target.down 18)) q
          ∙ pres1 (snd (L.Target.down 18))))

abstract
  doubled : (x : fst A) → isInIm E₅ (pos 2 ℤ[ A ]· x)
  doubled x = T.rec T.squash₁ (λ { (h , p) → On.exact h p _
    (homPresℤ· (H h) x (pos 2) ∙ twice (fst (H h) x)) }) SixJames.extension
