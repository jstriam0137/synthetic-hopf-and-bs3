{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module ProbeLineEndpoint where

-- The end of the marked path is fixed before a comparison with
-- the Adams tower is chosen. It depends only on the component
-- of the lift of the quaternionic projection.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Connected using (isConnected; isConnectedSubtr)
import Cubical.HITs.PropositionalTruncation as T
open import MarkedHighNull using (B; module Mark)
open import MarkedSecondLayer using (L; O; H)
open import MarkedAdjointBoundary using (Σ₊)
open import ProbeTopMismatch using (A; up; join)
open import ProbeHighResidual using (Tail; include)
import ProbeBoundaryResidual
import MarkedHighNull

module Given {X F : Pointed₀} (q : X →∙ F) (v : Σ₊ (Σ₊ B) →∙ F)
  (z : fiber∙ q →∙ L) (o : fiber∙ z →∙ O) (c : isConnected 4 (typ (fiber∙ z))) where
  module N = MarkedHighNull.Given q v z o
  private module D = ProbeBoundaryResidual.Given z o (isConnectedSubtr 3 1 c) using (module At)

  Matching = Σ[ ν ∈ (S₊∙ 49 →∙ X) ] N.Test ν
  private
    module E (a : Matching) = N.At (fst a) (snd a)
    module Q (a : Matching) = D.At Mark.Cofiber Mark.cone-connected (E.A.extension a)

  Coherence : Matching → Type
  Coherence a = Q.Coherence a

  abstract
    possible : (a : Matching) → T.∥ Coherence a ∥₁
    possible = Q.possible

    same : (a b : Matching) → (s : Coherence a) (t : Coherence b) → T.∥ a ≡ b ∥₁ →
      T.∥ Path (Σ Matching Coherence) (a , s) (b , t) ∥₁
    same a b s t h = T.rec T.squash₁ (λ e → once b e t) h
      where
      once : (b : Matching) → a ≡ b → (t : Coherence b) →
        T.∥ Path (Σ Matching Coherence) (a , s) (b , t) ∥₁
      once b = J (λ w _ → (t : Coherence w) →
        T.∥ Path (Σ Matching Coherence) (a , s) (w , t) ∥₁)
        (λ t → T.map (cong (a ,_)) (Q.unique a c s t)) {y = b}

  β : Tail →∙ fiber∙ o
  β = (N.letter ∘∙ up) ∘∙ include

  module At {W : Pointed₀} (r : W →∙ Tail) (l : W →∙ B) where
    pipe : (B →∙ Ω H) → W →∙ fiber∙ o
    pipe u = N.letter ∘∙ join (up ∘∙ (include ∘∙ r)) (u ∘∙ l)

    abstract
      finish : (a : Matching) → Coherence a → pipe N.line ≡ β ∘∙ r
      finish a s = cong (N.letter ∘∙_)
        (cong (join (up ∘∙ (include ∘∙ r))) (cong (_∘∙ l) (sym (E.triangle a))
          ∙ ∘∙-assoc (E.Upper.upper a) Mark.quotient l))
        ∙ Q.translate a (include ∘∙ r) (Mark.quotient ∘∙ l) s
        ∙ sym (∘∙-assoc (N.letter ∘∙ up) include r)

      unique : (a b : Matching) (s : Coherence a) (t : Coherence b) →
        T.∥ a ≡ b ∥₁ → T.∥ finish a s ≡ finish b t ∥₁
      unique a b s t e = T.map (cong (λ m → finish (fst m) (snd m))) (same a b s t e)
